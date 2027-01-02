//! Applying a function, record, tuple or sequence, its domain, and which keys it has

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Name};
use warpspec_value::canon::{Node, OpError, ops};

use super::super::apply::{ChosenArm, Constructor as Lambda, Receiver};
use super::super::entries::Evaluated;
use super::super::env::{Bound, Callable, Env};
use super::super::operand::Reads;
use super::super::varying::varies;
use super::super::{
    Halt, R, Spec, St, decline, is_set, members, model_member, sorts, static_int, static_str,
    unsupported,
};
use super::branch::{field_selection, selected_item, selection};
use super::compare::{comparable, disjoint_value_class, mixed};
use super::{Demand, Made, is_always_set};
use crate::pipeline::analysis::{Application, GraphKeys, OperatorCall, application};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldSource, IterPlan, Sort, Stmt,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Most positions of a sequence whose length only the run knows that get code of their own. A loop
/// goes over more
pub(in crate::pipeline::specialize) const SEQ_ROOM: u32 = 64;

/// The room a sequence built element by element takes
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::pipeline::specialize) enum Room {
    /// At most this many elements, in a register of its own
    Most(u32),
    /// As many as the longest stored sequence of its sort, which bounds its register
    Stored,
    /// Any number, which the arena holds. A state kept there stores no sequence that could
    /// bound a register
    Whole,
}

impl<'a> Spec<'a> {
    pub(super) fn application_value(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let id = Some(e.id());
        match application(self.input, e, Entry::Value)? {
            Application::Kept(v) => self.demanded(CoreVal::Static(v.clone()).into(), d, id),
            Application::Function(f, args) => self.function_entry(f, args, env, st, d, id),
            Application::KeptDomain {
                op,
                owner,
                key,
                body,
            } => self.kept_value((op, owner), (key, body), env, st, d, id),
            Application::Operator(OperatorCall::Global(op, [])) => self.defined(op, st, d),
            Application::Operator(OperatorCall::Global(op, args)) => {
                self.call(&Callable::Global(op), args, env, st, d)
            }
            Application::Operator(OperatorCall::Local(slot, args)) => {
                self.call_local(slot, args, env, st, d)
            }
            Application::Builtin(b, args) => self.builtin_value(b, args, env, st, d, e),
            Application::Walk | Application::Predicate | Application::Value => {
                unsupported(DeclineRule::UnprovenOperation, "a call with no value entry")
            }
        }
    }

    /// Evaluates the `items` of a literal a function is selected from where nothing uses it.
    /// Returns false where the item at `at` is no function constructor
    fn dropped_function(
        &mut self,
        (items, at): (&[&'a Expr], usize),
        env: &Env<'a>,
        st: &St,
    ) -> R<bool> {
        if self.constructor(items[at], env).is_none() {
            return Ok(false);
        }
        self.with_target(Entry::Value.function_target(), |s| {
            items.iter().try_for_each(|item| s.discarded(item, env, st))
        })?;
        Ok(true)
    }

    /// `f[args]`: the one entry of a constructor TLC holds unbuilt, or the function applied
    fn function_entry(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        if d.is_evaluated()
            && let Some((items, at)) = selection(f, args)
            && self.dropped_function((&items, at), env, st)?
        {
            return self
                .op(self.tree.seq(Vec::new()), id)
                .map(|v| CoreVal::Static(v).into());
        }
        let target = Entry::Value.function_target();
        let receiver = self.with_target(target, |s| Ok(s.receiver_of(f, env)))?;
        self.received(receiver, args, env, st, d, id)
    }

    fn receiver_of(&mut self, f: &'a Expr, env: &Env<'a>) -> Receiver<'a> {
        (self.receiver(f, env)).unwrap_or_else(|| Receiver::Other(f, env.clone()))
    }

    fn received(
        &mut self,
        f: Receiver<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let target = Entry::Value.function_target();
        let constructor = match f {
            Receiver::One(c) => c,
            Receiver::Chosen(c) => return self.received_arm(c, args, env, st, d, id),
            Receiver::Other(f, outer) => {
                // an entry that is itself a function is one TLC has not built either
                if let ExprKind::App(rows, first) = &f.kind
                    && let Some(c) =
                        self.with_target(target, |s| Ok(s.constructor(rows, &outer)))?
                    && matches!(c.body.kind, ExprKind::FuncCons(..))
                {
                    let row = self.entry(c, target, first, &outer, st, Some(f.id()))?;
                    return self.entered(&row, st, |s, body, at| {
                        let receiver = s.with_target(target, |s| Ok(s.receiver_of(body, at)))?;
                        s.received(receiver, args, env, st, d, id)
                    });
                }
                match self.with_target(target, |s| s.selected_constructor(f, &outer, st))? {
                    Some(c) => c,
                    None => {
                        let applied = self.applied((f, &outer), (args, env), st, (d, id))?;
                        return self.demanded(applied.into(), d, id);
                    }
                }
            }
        };
        let entry = self.entry(constructor, target, args, env, st, id)?;
        self.entry_value(entry, st, d)
    }

    /// The function an `IF` or `CASE` chooses applied to `args`. TLC chooses it before it
    /// evaluates the key
    fn received_arm(
        &mut self,
        mut c: ChosenArm<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        if c.arms.is_empty() {
            return match c.rest {
                Some(rest) => self.received(*rest, args, env, st, d, id),
                None => self.no_case(c.at),
            };
        }
        let (test, arm) = c.arms.remove(0);
        let test = self.truth(test, &c.env, st, "a condition")?;
        self.conditional_value(
            test,
            |s| s.received(arm, args, env, st, d, id),
            |s| s.received_arm(c, args, env, st, d, id),
        )
    }

    pub(super) fn field(
        &mut self,
        record: &'a Expr,
        name: Name,
        env: &Env<'a>,
        st: &St,
        (d, id): (Demand, Option<ExprId>),
    ) -> R<CoreVal> {
        if d.is_evaluated()
            && let Some((items, at)) = field_selection(record, name)
            && self.dropped_function((&items, at), env, st)?
        {
            return self.op(self.tree.seq(Vec::new()), id).map(CoreVal::Static);
        }
        if let ExprKind::Record(fields) = &record.kind
            && let Some((_, x)) = fields.iter().find(|(field, _)| *field == name)
            && self.constructor(x, env).is_some()
            && fields.iter().all(|(_, x)| self.quiet(x, st))
        {
            for (_, x) in fields {
                self.value_by(x, env, st, Demand::Evaluated)?;
            }
            return self.value_by(x, env, st, d);
        }
        let r = self.applied_value(record, env, st, true)?;
        if never_function(&sorts::of(&r)) {
            let label = "A field of a value that is no record was read".to_owned();
            return self.fail(FaultCause::EvalError, label, id);
        }
        let k = CoreVal::Static(self.string(name)?);
        self.apply(r, k, id)
    }

    // functions

    pub(super) fn empty_function(&mut self, f: &CoreVal) -> Option<bool> {
        let shape = self.shape(f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        match self.shapes.known(keys)?.node() {
            Node::Set(xs) => Some(xs.is_empty()),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Unsorted(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        }
    }

    /// `DOMAIN f`
    pub(in crate::pipeline::specialize) fn domain(
        &mut self,
        f: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let s = match &f {
            CoreVal::Static(c) => {
                let r = ops::domain::<_, OpError>(self.tree, c);
                return self.op(r, id).map(CoreVal::Static);
            }
            CoreVal::Dynamic(_, s) => s.clone(),
        };
        let shape = self.shape(&f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        if let Some(keys) = self.shapes.known(keys) {
            return Ok(CoreVal::Static(keys.clone()));
        }
        let dom = match &s {
            // a tuple's or record's sort fixes its domain
            Sort::Tuple(xs) => {
                let Ok(n) = i32::try_from(xs.len()) else {
                    return unsupported(
                        DeclineRule::LoweringCapacityLimit,
                        "a tuple past 32-bit indices",
                    );
                };
                let keys = (1..=n).map(|i| self.tree.int(i)).collect();
                return self.op(self.tree.set(keys), id).map(CoreVal::Static);
            }
            Sort::Record(fs) => {
                let mut keys = Vec::with_capacity(fs.len());
                for n in fs.keys() {
                    let Some(name) = self.tree.names().get(n) else {
                        return unsupported(
                            DeclineRule::OperandSort,
                            "a record field with no rank startup gave it",
                        );
                    };
                    keys.push(
                        self.tree
                            .str(name)
                            .map_err(|d| Halt::from(decline(d, id)))?,
                    );
                }
                return self.op(self.tree.set(keys), id).map(CoreVal::Static);
            }
            Sort::Variants(_) => Sort::Str,
            Sort::Seq(_) => Sort::Int,
            Sort::Function { dom, .. } => (**dom).clone(),
            Sort::Dynamic | Sort::Symbol if self.has_arena() => {
                return self.on_arena(ArenaOp::Domain, [f], id);
            }
            Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model | Sort::Set(_) => {
                let label = "DOMAIN was applied to a value that is no function".to_owned();
                return self.fail(FaultCause::EvalError, label, id);
            }
            Sort::Bottom | Sort::Dynamic => {
                return unsupported(
                    DeclineRule::OperandSort,
                    "DOMAIN of a value whose sort is no function",
                );
            }
        };
        Ok(self.bind(
            CoreExpr::Unary(CoreUnOp::Domain, f),
            Sort::Set(Box::new(dom)),
        ))
    }

    /// `f[k]`, TLC's error outside `DOMAIN f`
    pub(in crate::pipeline::specialize) fn apply(
        &mut self,
        f: CoreVal,
        k: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(x)) = (&f, &k) {
            let r = ops::apply::<_, OpError>(&self.told(), g, x);
            return self.op(r, id).map(CoreVal::Static);
        }
        let fs = sorts::of(&f);
        if matches!(fs, Sort::Dynamic | Sort::Symbol) {
            return self.whole_apply(f, k, id);
        }
        if !fs.is_function() {
            return unsupported(
                DeclineRule::OperandSort,
                "an application of a value whose sort is no function",
            );
        }
        let k = match varies(&k) {
            false => k,
            true => match self.key_as(&fs, k.clone(), id) {
                Some(k) => k,
                None => return self.whole_apply(f, k, id),
            },
        };
        // a field every form of the record has needs no test
        let shape = self.shape(&f);
        if !matches!(&k, CoreVal::Static(name) if self.shapes.every_row_has(shape, name)) {
            if self.never_applies(&f, &k) {
                self.check_inside(self.bool(false), id)?;
            }
            let dom = self.domain(f.clone(), id)?;
            let member = sorts::elem(&sorts::of(&dom));
            if self.has_arena()
                && !matches!((&fs, &k, &dom), (Sort::Function {dom, ..}, CoreVal::Static(_), CoreVal::Static(_)) if **dom == Sort::Symbol)
                && !comparable(&sorts::of(&k), &member, self.types)
            {
                return self.whole_apply(f, k, id);
            }
            self.check_domain(k.clone(), dom, id)?;
        }
        let total = match &k {
            CoreVal::Static(key) => {
                self.shapes.every_row_has(shape, key)
                    || self
                        .known_domain(&f)
                        .and_then(|d| members(&d))
                        .is_some_and(|d| d.contains(key))
            }
            CoreVal::Dynamic(..) => false,
        };
        if let (true, CoreVal::Static(key)) = (total, &k) {
            match self.made_entry(&f, key) {
                Made::Value(v) => return Ok(v),
                Made::Entry(base) if base != f => return self.apply(base, k, id),
                Made::Entry(_) => {}
            }
        }
        let sort = match (&fs, &k) {
            (Sort::Variants(rows), CoreVal::Static(n)) => {
                let Some(name) = static_str(n) else {
                    return unsupported(
                        DeclineRule::OperandSort,
                        "a variant indexed by a non-string",
                    );
                };
                let sort = sorts::join_all(rows.iter().filter_map(|fs| fs.get(&name).cloned()));
                if sort == Sort::Bottom {
                    return unsupported(
                        DeclineRule::RuntimeOperand,
                        "a variant field of unknown sort",
                    );
                }
                sort
            }
            (Sort::Record(fields), CoreVal::Static(n)) => static_str(n)
                .and_then(|s| fields.get(&s).cloned())
                .unwrap_or_else(|| sorts::apply(&fs)),
            (Sort::Tuple(xs), CoreVal::Static(_)) => static_int(&k)
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|i| i.checked_sub(1))
                .and_then(|i| xs.get(i).cloned())
                .unwrap_or_else(|| sorts::apply(&fs)),
            (_, _) => sorts::apply(&fs),
        };
        if sorts::has_dynamic(&sort) && !self.has_arena() {
            return unsupported(
                DeclineRule::VaryingShape,
                "an application whose value has different shapes",
            );
        }
        let entry = CoreExpr::Binary(CoreBinOp::Apply, f, k);
        Ok(match total {
            true => self.bind_total(entry, sort),
            false => self.bind(entry, sort),
        })
    }

    /// The target control extends through constructor bounds but ends before the key
    pub(in crate::pipeline::specialize) fn with_target<T>(
        &mut self,
        target: FunctionTarget,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let outer = std::mem::replace(&mut self.target, target);
        let result = f(self);
        self.target = outer;
        result
    }

    /// An unselected constructor still evaluates its bounds in order
    pub(super) fn discarded(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<()> {
        if let Some(c) = self.constructor(e, env) {
            if self.target == FunctionTarget::KeepLazy {
                for b in c.binds.iter().filter(|b| !b.shares_set) {
                    self.value_by(&b.set, &c.env, st, Demand::Evaluated)?;
                }
            } else if !self.held_unbuilt(c.binds, &c.env, st)? {
                self.bind_sets(c.binds, &c.env, st, Demand::Value, Some(e.id()))?;
            }
        } else {
            self.value(e, env, st)?;
        }
        Ok(())
    }

    /// A literal selection can leave a constructor unbuilt. Only defer its
    /// domain to the consumer when nothing else is evaluated in between
    pub(in crate::pipeline::specialize) fn selected_constructor(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Lambda<'a>>> {
        if let ExprKind::Field(record, name) = &f.kind
            && let Some((row, inner)) = self.unwrap_set_tracked(st, record, env)
            && let ExprKind::Record(fields) = &row.kind
            && let [(field, value)] = fields.as_slice()
            && name == field
        {
            let selected = self.constructor(value, &inner);
            // a shared record can be reused by a later eager read. whether TLC
            // then forces the entries depends on which access populated its cache
            if record.id() != row.id() && selected.as_ref().is_some_and(|c| !c.recursive) {
                return Err(Halt::from(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: Some(record.id()),
                    why: "a shared record selected with a lazy function target".into(),
                }));
            }
            return Ok(selected);
        }
        // the function's domain is evaluated after the items behind it where no error tells
        if let Some((mut items, at)) = selected_item(f)
            && (at + 1 == items.len() || items.iter().all(|x| self.quiet(x, st)))
            && let Some(c) = self.constructor(items[at], env)
            && c.binds.len() == 1
        {
            items.remove(at);
            self.with_target(Entry::Value.function_target(), |s| {
                items.iter().try_for_each(|e| s.discarded(e, env, st))
            })?;
            return Ok(Some(c));
        }
        Ok(self.constructor(f, env))
    }

    /// `f[args]` for a function TLC has built
    pub(super) fn applied(
        &mut self,
        (f, outer): (&'a Expr, &Env<'a>),
        (args, env): (&'a [Expr], &Env<'a>),
        st: &St,
        (d, id): (Demand, Option<ExprId>),
    ) -> R<CoreVal> {
        if let Some((items, nth)) = selection(f, args) {
            return self.with_target(Entry::Value.function_target(), |s| {
                for e in &items[..nth] {
                    s.discarded(e, outer, st)?;
                }
                let quiet = items[nth + 1..].iter().all(|x| s.quiet(x, st));
                let selected = match quiet && d.tests_empty() {
                    true => s.value_by(items[nth], outer, st, d)?,
                    false => s.value(items[nth], outer, st)?,
                };
                for e in &items[nth + 1..] {
                    s.discarded(e, outer, st)?;
                }
                Ok(selected)
            });
        }
        let quiet = args.iter().all(|x| self.quiet(x, st));
        let fv = self.with_target(Entry::Value.function_target(), |s| {
            s.applied_value(f, outer, st, quiet)
        })?;
        let fs = sorts::of(&fv);
        if !fs.is_function() && !matches!(fs, Sort::Dynamic | Sort::Symbol) {
            if fs == Sort::Bottom {
                return self.no_value("an application", id);
            }
            // TLC fails before it evaluates the key
            let label = "A value that is no function was applied as one".to_owned();
            return self.fail(FaultCause::EvalError, label, id);
        }
        let k = self.key(args, env, st, id)?.value;
        if matches!(fs, Sort::Function { .. } | Sort::Dynamic) {
            // An unconverted multi-bound lambda can consume only a prefix.
            // When selection hid the constructor, even its arity is unknown.
            let wide = match &k {
                CoreVal::Static(v) => matches!(v.node(), Node::Seq(xs) if xs.len() > 2),
                CoreVal::Dynamic(_, Sort::Tuple(xs)) => xs.len() > 2,
                CoreVal::Dynamic(_, Sort::Seq(_) | Sort::Dynamic) => true,
                CoreVal::Dynamic(..) => false,
            };
            if wide
                && !self.with_target(Entry::Value.function_target(), |s| {
                    Ok(s.func_kind(st, f, outer).is_built()
                        || s.form_scope(st).takes_whole_key(s.input, f, outer))
                })?
            {
                return unsupported(
                    DeclineRule::LazyValue,
                    "a tuple key that may exceed the arity of a lazy function",
                );
            }
        }
        let holds = |s: &mut Self| s.apply(fv.clone(), k.clone(), id);
        let known = match &fs {
            Sort::Function { dom, .. } => comparable(&sorts::of(&k), dom, self.types),
            Sort::Dynamic => false,
            Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Symbol
            | Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Model
            | Sort::Set(_) => true,
        };
        if known {
            return holds(self);
        }
        let held = [self.held(st, f, env), self.held_key(st, args, env)];
        self.holding_all(held, holds)
    }

    /// The function `f`, which is applied next, where the arguments are `quiet`. TLC tests an
    /// argument of one it keeps unbuilt against the domain, which fails on one that is no set
    fn applied_value(&mut self, f: &'a Expr, env: &Env<'a>, st: &St, quiet: bool) -> R<CoreVal> {
        if let ExprKind::If(test, a, b) = &f.kind
            && quiet
            && !self.facts.effects.at(f.id()).any()
            && self.or_declined(|s| s.value(f, env, st))?.is_none()
        {
            let test = self.truth(test, env, st, "an IF condition")?;
            return self.cond(
                test,
                |s| s.applied_value(a, env, st, quiet),
                |s| s.applied_value(b, env, st, quiet),
            );
        }
        let asked = match self.constructor(f, env) {
            Some(c)
                if quiet
                    && let [bind] = c.binds
                    && !is_always_set(&bind.set)
                    && let Some(CoreVal::Static(v)) =
                        self.or_declined(|s| s.value(&bind.set, &c.env, st))?
                    && !is_set(&v) =>
            {
                Demand::Normalized
            }
            Some(_) | None => Demand::Value,
        };
        self.value_by(f, env, st, asked)
    }

    /// TLC's error where `key` is not in the evaluated `domain` of a function
    fn check_domain(&mut self, key: CoreVal, domain: CoreVal, id: Option<ExprId>) -> R<()> {
        let inside = self.contains(key, domain, id)?;
        self.check_inside(inside, id)
    }

    /// TLC's error where an argument is not `inside` the domain of its function
    pub(in crate::pipeline::specialize) fn check_inside(
        &mut self,
        inside: CoreVal,
        id: Option<ExprId>,
    ) -> R<()> {
        self.check(
            inside,
            FaultCause::EvalError,
            "Attempted to apply a function to an argument not in its domain".into(),
            id,
        )
    }

    /// SelectSeq returns its empty argument before checking the operator
    pub(in crate::pipeline::specialize) fn select_sequence(
        &mut self,
        seq: &'a Expr,
        test: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let value = self.value(seq, env, st)?;
        // the binding is resolved even if the method never invokes the predicate
        let c = self.callable(test, env)?;
        let (body, outer, literal) = self.method_operand(c);
        if matches!(&value, CoreVal::Static(v) if matches!(v.node(), Node::Seq([]))) {
            return Ok(value);
        }
        let len = self.sequence_len(&value, Reads::Tuple, "SelectSeq", id)?;
        if literal {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "SelectSeq with a literal instead of an operator",
            );
        }
        let room = self.room(&value);
        let limit = self.vector_limit();
        self.sequence_walk(len, room, id, |s, i, acc| {
            let within = static_int(&i).is_some_and(|i| u64::try_from(i).is_ok_and(|i| i <= limit));
            let x = s.apply(value.clone(), i, id)?;
            let inner = s.push_env(&outer, vec![Bound::value(x.clone())]);
            let keep = s.callback(|s| s.unfold(|s| s.value(body, &inner, st)))?;
            // the module checks the return type after the callback has returned
            let error = (
                FaultCause::ModuleError,
                "SelectSeq expected a Boolean result".into(),
            );
            let keep = match sorts::of(&keep) {
                Sort::Bool => keep,
                Sort::Dynamic if s.has_arena() => s.of_kind(keep, Sort::Bool, error, id),
                Sort::Dynamic | Sort::Bottom => {
                    return unsupported(
                        DeclineRule::RuntimeOperand,
                        "an unknown SelectSeq predicate result",
                    );
                }
                Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. } => return s.fail(error.0, error.1, id),
            };
            s.cond(
                keep,
                |s| {
                    let kept = s.extend(true, acc.clone(), x, id)?;
                    if !within {
                        let len = s.length(&kept, id)?;
                        s.check_vector(len, id)?;
                    }
                    Ok(kept)
                },
                |_| Ok(acc.clone()),
            )
        })
    }

    /// `Len(s)` for a value whose sort is a sequence
    pub(in crate::pipeline::specialize) fn length(
        &mut self,
        s: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let c = match s {
            CoreVal::Static(c) => c,
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Symbol) => {
                return self.on_arena(ArenaOp::Len, [s.clone()], id);
            }
            CoreVal::Dynamic(..) => {
                return Ok(self.bind(CoreExpr::Unary(CoreUnOp::Len, s.clone()), Sort::Int));
            }
        };
        let n = self.op(ops::len(self.tree, c), id)?;
        match i32::try_from(n) {
            Ok(n) => Ok(CoreVal::Static(self.tree.int(n))),
            Err(_) => unsupported(DeclineRule::LoweringCapacityLimit, "a length past 32 bits"),
        }
    }

    /// The room a sequence of some of the elements of `seq` takes
    pub(in crate::pipeline::specialize) fn room(&mut self, seq: &CoreVal) -> Room {
        let shape = self.shape(seq);
        let most = self.shapes.run(shape).1;
        self.room_for(most)
    }

    /// The room a sequence of at most `most` elements takes, none where nothing bounds it
    pub(in crate::pipeline::specialize) fn room_for(&self, most: Option<u32>) -> Room {
        match most {
            Some(most) => Room::Most(most),
            None if self.has_arena() => Room::Whole,
            None => Room::Stored,
        }
    }

    /// Runs `step`, which appends one element to the sequence, at each position up to `len` in
    /// order: unrolled where few are live, or else as a loop
    pub(in crate::pipeline::specialize) fn sequence_walk(
        &mut self,
        len: CoreVal,
        room: Room,
        id: Option<ExprId>,
        step: impl Fn(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let cap = match room {
            Room::Most(cap) if cap <= SEQ_ROOM => cap,
            Room::Most(_) | Room::Stored | Room::Whole => {
                let seed = self.make_seq(vec![], id)?;
                let sort = match room {
                    Room::Whole => Sort::Dynamic,
                    Room::Stored | Room::Most(_) => sorts::of(&seed),
                };
                let lo = self.int(1)?;
                let (bound, i) = self.bound(Domain::Interval { lo, hi: len });
                let bounds = vec![bound];
                let source = FoldSource::Members(IterPlan { bounds });
                let whole =
                    self.fold_loop_as(sort, seed, source, id, |s, acc| step(s, i.clone(), acc))?;
                if let (CoreVal::Dynamic(t, _), Room::Most(cap)) = (&whole, room) {
                    let shape = self.shape(&whole);
                    let (elem, _) = self.shapes.run(shape);
                    let bounded = self.shapes.sequence(elem, Some(cap));
                    self.holds(*t, bounded);
                }
                return Ok(whole);
            }
        };
        self.charge(cap as usize)?;
        if (self.range_of(&len).hi).is_none_or(|hi| hi > i64::from(cap)) {
            let max = CoreVal::Static(self.tree.int(cap as i32));
            let fits = self.compare(CoreBinOp::Le, len.clone(), max, id)?;
            self.trap_unless(
                fits,
                TrapReason::Capacity,
                "a sequence longer than its register",
                id,
            )?;
        }
        let mut acc = self.make_seq(vec![], id)?;
        for j in 1..=cap {
            let i = CoreVal::Static(self.tree.int(j as i32));
            let live = self.compare(CoreBinOp::Le, i.clone(), len.clone(), id)?;
            acc = self.cond(live, |s| step(s, i, acc.clone()), |_| Ok(acc.clone()))?;
        }
        Ok(acc)
    }

    /// The argument `args` give a function: the one value, or the tuple of several
    pub(in crate::pipeline::specialize) fn key(
        &mut self,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let mut vs = Vec::with_capacity(args.len());
        for a in args {
            let v = self.evaluated(a, env, st, Demand::Value)?;
            // an application compares it with keys of its own sort, or on the arena
            let sort = sorts::of(&v.value);
            if !self.settles(&sort, &sort) && self.may_be_unlisted(st, a, env, &v.value) {
                return mixed(id, "a function key TLC may compare by its parts".into());
            }
            if args.len() == 1 {
                return Ok(v);
            }
            vs.push(v.value);
        }
        self.make_seq(vs, id).map(Evaluated::from)
    }

    /// Whether a dynamic EXCEPT reaches its update
    pub(super) fn has_key(
        &mut self,
        f: &CoreVal,
        f_kind: GraphKeys,
        k: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let fs = sorts::of(f);
        let ks = sorts::of(k);
        match f_kind {
            GraphKeys::Tuple | GraphKeys::Interval => {
                if ks != Sort::Int {
                    return mixed(
                        id,
                        "an EXCEPT at a non-integer key of a tuple or interval function".into(),
                    );
                }
            }
            GraphKeys::Record if ks != Sort::Str => {
                let dom = self.domain(f.clone(), id)?;
                return self.on_arena(ArenaOp::In, [k.clone(), dom], id);
            }
            GraphKeys::Listed => {
                if ks == Sort::Model
                    && model_member(k, self.types.typed()) == Some(false)
                    && matches!(
                        &fs,
                        Sort::Seq(_) | Sort::Tuple(_) | Sort::Record(_) | Sort::Variants(_)
                    )
                {
                    return Ok(self.bool(false));
                }
                if let Sort::Function { dom, .. } = &fs
                    && ks == Sort::Model
                    && model_member(k, self.types.typed()) == Some(false)
                    && !matches!(
                        **dom,
                        Sort::Model | Sort::Symbol | Sort::Dynamic | Sort::Bottom
                    )
                {
                    return Ok(self.bool(false));
                }
            }
            GraphKeys::Mixed | GraphKeys::Record => {}
        }
        // a tuple or record fails on a key of another kind where a function with the same
        // graph compares it, and the sort does not say which form TLC holds
        let same_kind = match &fs {
            Sort::Function { dom, .. } if self.keyed_alike(k, dom) => true,
            Sort::Function { dom, .. }
                if (matches!(ks, Sort::Tuple(_))
                    || matches!(k, CoreVal::Static(c) if matches!(c.node(), Node::Seq(_))))
                    && matches!(**dom, Sort::Seq(_) | Sort::Tuple(_)) =>
            {
                // compare tuple key against each domain element by length then elements in TLC order
                let dom_set = self.domain(f.clone(), id)?;
                let (bound, elem) = self.bound(Domain::Set(dom_set));
                let body = self.looped(|s| s.block(|s| s.tuple_eq(k.clone(), elem, id)))?;
                let acc = self.b.fresh_temp(Sort::Bool);
                self.b.push(Stmt::quantifier(
                    acc,
                    false,
                    IterPlan {
                        bounds: vec![bound],
                    },
                    body,
                ));
                return Ok(CoreVal::Dynamic(acc, Sort::Bool));
            }
            Sort::Function { .. } | Sort::Dynamic
                if f_kind == GraphKeys::Listed && self.has_arena() =>
            {
                let dom = self.domain(f.clone(), id)?;
                return self.on_arena_or_trap(ArenaOp::In, [k.clone(), dom], id);
            }
            Sort::Dynamic
                if matches!(
                    f_kind,
                    GraphKeys::Tuple | GraphKeys::Interval | GraphKeys::Record
                ) && self.has_arena() =>
            {
                let dom = self.domain(f.clone(), id)?;
                return self.on_arena_or_trap(ArenaOp::In, [k.clone(), dom], id);
            }
            Sort::Dynamic if ks == Sort::Int && self.has_arena() => {
                // a history stored whole has no element sort in its register. Check
                // the handle before using the sequence domain, never a layout hint
                let len = self.on_arena_or_trap(ArenaOp::TupleLen, [f.clone()], id)?;
                let positive = self.compare(CoreBinOp::Ge, k.clone(), self.int(1)?, id)?;
                let within = self.compare(CoreBinOp::Le, k.clone(), len, id)?;
                return Ok(self.connect(true, positive, within));
            }
            Sort::Dynamic if disjoint_value_class(&ks).is_some() && self.has_arena() => {
                // a name is found among the keys of a record and of a function on strings
                // alike, a key of a third kind only in a function TLC lists, and each fails on
                // every function with other keys. Only the empty function takes it in one form
                // and fails in another
                let dom = self.domain(f.clone(), id)?;
                let empty = self.is_empty_set(&dom, id)?;
                return self.cond(
                    empty,
                    |_| {
                        mixed(
                            id,
                            "an EXCEPT key that the empty function's form decides".into(),
                        )
                    },
                    |s| s.on_arena_or_trap(ArenaOp::In, [k.clone(), dom.clone()], id),
                );
            }
            Sort::Function { .. } => false,
            Sort::Seq(_) | Sort::Tuple(_) => ks == Sort::Int,
            Sort::Record(_) | Sort::Variants(_) => ks == Sort::Str,
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Dynamic => false,
        };
        if !same_kind {
            return mixed(
                id,
                "an EXCEPT whose key's kind TLC answers by the function's form".into(),
            );
        }
        let dom = self.domain(f.clone(), id)?;
        self.contains(k.clone(), dom, id)
    }

    /// A present scalar tuple of the exact domain sort has the same component tests
    /// in a plain product and in its materialized graph.
    pub(super) fn exact_tuple_key(&mut self, f: &CoreVal, k: &CoreVal) -> bool {
        let (Sort::Function { dom, .. }, CoreVal::Static(key)) = (sorts::of(f), k) else {
            return false;
        };
        let scalar = |s: &Sort| matches!(s, Sort::Int | Sort::Str | Sort::Bool | Sort::Model);
        (matches!(&*dom, Sort::Tuple(parts) if parts.iter().all(scalar))
            || matches!(&*dom, Sort::Seq(elem) if scalar(elem)))
            && sorts::of(k) == *dom
            && self.keyed_alike(k, &dom)
            && self
                .known_domain(f)
                .is_some_and(|d| matches!(d.node(), Node::Set(xs) if xs.contains(key)))
    }
}

/// Whether no value of the sort is a function to TLC
pub(super) fn never_function(sort: &Sort) -> bool {
    match sort {
        Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Symbol | Sort::Set(_) => true,
        Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. }
        | Sort::Dynamic
        | Sort::Bottom => false,
    }
}
