//! Applying a function, record, tuple or sequence, its domain, and which keys it has

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Name};
use warpspec_value::canon::{Node, OpError, ops};

use super::super::apply::Constructor as Lambda;
use super::super::entries::Evaluated;
use super::super::env::{Bound, Callable, Env};
use super::super::order::WalkOrder;
use super::super::varying::varies;
use super::super::{
    Halt, R, Spec, St, decline, members, model_member, sorts, static_bool, static_int, static_str,
    unsupported,
};
use super::branch::selection;
use super::compare::{comparable, mixed};
use super::{Demand, Made};
use crate::pipeline::analysis::{Application, GraphKeys, OperatorCall, application};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldSource, IterPlan, Sort, Stmt,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Longest sequence a constructor known only at run time is unrolled to; a longer one stops
/// the run
pub(in crate::pipeline::specialize) const SEQ_ROOM: u32 = 64;

impl<'a> Spec<'a> {
    pub(super) fn application_value(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
    ) -> R<Evaluated> {
        let id = Some(e.id());
        match application(self.input, e, Entry::Value)? {
            Application::Kept(v) => {
                let kept = Evaluated::from(CoreVal::Static(v.clone()));
                self.demanded(kept.walked_as(WalkOrder::Sorted), d, id)
            }
            Application::Function(f, args) => self.function_entry(f, args, env, st, d, id),
            Application::KeptDomain {
                op,
                owner,
                key,
                body,
            } => self.kept_value((op, owner), (key, body), env, st, d, id),
            Application::Operator(OperatorCall::Global(op, args)) => {
                let value = self.call(&Callable::Global(op), args, env, st, d)?;
                // TLC sorted every set in a value it computed at startup
                let sorted = args.is_empty()
                    && matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
                Ok(match sorted {
                    true => value.walked_as(WalkOrder::Sorted),
                    false => value,
                })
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

    /// `f[args]`: the one entry of a constructor TLC holds unbuilt, or the function applied
    fn function_entry(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        match self.selected_constructor(f, env, st)? {
            Some(c) => {
                let entry = self.entry(c, Entry::Value.function_target(), args, env, st, id)?;
                self.entered(&entry, st, |s, body, env| s.evaluated(body, env, st, d))
            }
            None => {
                let applied = self.applied(f, args, env, st, id)?;
                self.demanded(applied.into(), d, id)
            }
        }
    }

    pub(super) fn field(
        &mut self,
        record: &'a Expr,
        name: Name,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let r = self.value(record, env, st)?;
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
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Dynamic => {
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
            let r = ops::apply::<_, OpError>(self.tree, g, x);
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
    pub(super) fn discarded(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<()> {
        if let Some(c) = self.constructor(e, env) {
            self.bind_sets(c.binds, &c.env, st, Some(e.id()))?;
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
        st: &St<'a>,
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
        if let ExprKind::App(container, args) = &f.kind
            && let Some((items, at)) = selection(container, args)
            && at + 1 == items.len()
            && let Some(c) = self.constructor(items[at], env)
            && c.binds.len() == 1
        {
            self.with_target(Entry::Value.function_target(), |s| {
                items[..at].iter().try_for_each(|e| s.discarded(e, env, st))
            })?;
            return Ok(Some(c));
        }
        Ok(self.constructor(f, env))
    }

    /// `f[args]` for a function TLC has built
    pub(super) fn applied(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some((items, at)) = selection(f, args) {
            return self.with_target(Entry::Value.function_target(), |s| {
                for e in &items[..at] {
                    s.discarded(e, env, st)?;
                }
                let selected = s.value(items[at], env, st)?;
                for e in &items[at + 1..] {
                    s.discarded(e, env, st)?;
                }
                Ok(selected)
            });
        }
        let fv = self.with_target(Entry::Value.function_target(), |s| s.value(f, env, st))?;
        let fs = sorts::of(&fv);
        if !fs.is_function() && !matches!(fs, Sort::Dynamic | Sort::Symbol) {
            return unsupported(
                DeclineRule::OperandSort,
                "an application of a value whose sort is no function",
            );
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
                    Ok(s.func_kind(st, f, env).is_built()
                        || s.form_scope(st).takes_whole_key(s.input, f, env))
                })?
            {
                return unsupported(
                    DeclineRule::LazyValue,
                    "a tuple key that may exceed the arity of a lazy function",
                );
            }
        }
        self.apply(fv, k, id)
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
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let value = self.value(seq, env, st)?;
        // the binding is resolved even if the method never invokes the predicate
        let c = self.callable(test, env)?;
        let (body, outer, literal) = self.method_operand(c);
        // it converts its operand to a tuple, which a string is not, before it asks the length
        let error = "SelectSeq expected a sequence";
        match &value {
            CoreVal::Static(v) => match v.node() {
                Node::Seq([]) => return Ok(value),
                Node::Seq(_) => {}
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Rec(_)
                | Node::Fun(_) => return self.fail(FaultCause::ModuleError, error.into(), id),
            },
            CoreVal::Dynamic(_, Sort::Symbol) => {
                return self.fail(FaultCause::ModuleError, error.into(), id);
            }
            CoreVal::Dynamic(..) => {}
        }
        if literal {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "SelectSeq with a literal instead of an operator",
            );
        }
        if !matches!(
            sorts::of(&value),
            Sort::Seq(_) | Sort::Tuple(_) | Sort::Dynamic
        ) {
            return unsupported(
                DeclineRule::OperandSort,
                "SelectSeq of a value whose sort is no sequence",
            );
        }
        let shape = self.shape(&value);
        let cap = self.shapes.run(shape).1;
        let len = match &value {
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                let site = self.site(FaultCause::ModuleError, error.into(), id);
                let tuple = CoreExpr::Arena {
                    op: ArenaOp::TupleLen,
                    args: vec![value.clone()],
                    site,
                };
                self.bind(tuple, Sort::Int)
            }
            CoreVal::Static(_) | CoreVal::Dynamic(..) => self.length(&value, id)?,
        };
        let limit = self.vector_limit();
        self.sequence_walk(len, cap, id, |s, i, acc| {
            let within = static_int(&i).is_some_and(|i| u64::try_from(i).is_ok_and(|i| i <= limit));
            let x = s.apply(value.clone(), i, id)?;
            let keep = s.sequence_test("SelectSeq", (body, &outer), vec![x.clone()], st, id)?;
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

    /// What `method` gets from its operator, the definition `body` in `outer`, on `args`
    fn sequence_test(
        &mut self,
        method: &str,
        (body, outer): (&'a Expr, &Env<'a>),
        args: Vec<CoreVal>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let inner = self.push_env(outer, args.into_iter().map(Bound::value).collect());
        let holds = self.callback(|s| s.unfold(|s| s.value(body, &inner, st)))?;
        // the module checks the return type after the callback has returned
        let error = (
            FaultCause::ModuleError,
            format!("{method} expected a Boolean result"),
        );
        match sorts::of(&holds) {
            Sort::Bool => Ok(holds),
            Sort::Dynamic if self.has_arena() => Ok(self.of_kind(holds, Sort::Bool, error, id)),
            Sort::Dynamic | Sort::Bottom => unsupported(
                DeclineRule::RuntimeOperand,
                format!("an unknown {method} predicate result"),
            ),
            Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. } => self.fail(error.0, error.1, id),
        }
    }

    /// `SortSeq(seq, before)`, TLC's insertion sort: each element moves past the sorted ones
    /// before it until it comes before none
    pub(in crate::pipeline::specialize) fn sort_sequence(
        &mut self,
        seq: &'a Expr,
        before: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let value = self.value(seq, env, st)?;
        let before = self.callable(before, env)?;
        let (body, outer, literal) = self.method_operand(before);
        if literal {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "SortSeq with a literal instead of an operator",
            );
        }
        let cap = match &value {
            CoreVal::Static(v) => match v.node() {
                Node::Seq(xs) => u32::try_from(xs.len()).ok(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Rec(_)
                | Node::Fun(_) => {
                    let error = "SortSeq expected a sequence".into();
                    return self.fail(FaultCause::ModuleError, error, id);
                }
            },
            CoreVal::Dynamic(_, Sort::Seq(_) | Sort::Tuple(_)) => {
                let shape = self.shape(&value);
                self.shapes.run(shape).1
            }
            CoreVal::Dynamic(..) => {
                return unsupported(
                    DeclineRule::OperandSort,
                    "SortSeq of a value whose sort is no sequence",
                );
            }
        };
        let Some(cap) = cap else {
            return unsupported(
                DeclineRule::LoweringCapacityLimit,
                "SortSeq of a sequence whose length no stored form bounds",
            );
        };
        let len = self.length(&value, id)?;
        self.sequence_walk(len, Some(cap), id, |s, i, sorted| {
            let Some(at) = static_int(&i).and_then(|i| usize::try_from(i).ok()) else {
                return unsupported(DeclineRule::UnprovenOperation, "SortSeq in a loop");
            };
            s.charge(at)?;
            let mut xs = (1..at)
                .map(|k| s.int(k).and_then(|k| s.apply(sorted.clone(), k, id)))
                .collect::<R<Vec<_>>>()?;
            xs.push(s.apply(value.clone(), i, id)?);
            s.sink(xs, at - 1, (body, &outer), st, id)
        })
    }

    /// The sequence `xs` once its element at `at` moves past each before it that it sorts
    /// before, the rest in order
    fn sink(
        &mut self,
        mut xs: Vec<CoreVal>,
        mut at: usize,
        before: (&'a Expr, &Env<'a>),
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        while at > 0 {
            let pair = vec![xs[at].clone(), xs[at - 1].clone()];
            let moves = self.sequence_test("SortSeq", before, pair, st, id)?;
            match static_bool(&moves) {
                Some(true) => {
                    xs.swap(at, at - 1);
                    at -= 1;
                }
                Some(false) => break,
                None => {
                    let stays = xs.clone();
                    return self.cond(
                        moves,
                        |s| {
                            xs.swap(at, at - 1);
                            s.sink(xs, at - 1, before, st, id)
                        },
                        |s| s.make_seq(stays, id),
                    );
                }
            }
        }
        self.make_seq(xs, id)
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

    /// Runs `step` at each position up to `len` in order, unrolled and stopping the run where
    /// more than `cap` are live, or as a loop where no stored form gives a `cap`
    pub(in crate::pipeline::specialize) fn sequence_walk(
        &mut self,
        len: CoreVal,
        cap: Option<u32>,
        id: Option<ExprId>,
        step: impl Fn(&mut Self, CoreVal, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let Some(cap) = cap else {
            let seed = self.make_seq(vec![], id)?;
            let lo = self.int(1)?;
            let (bound, i) = self.bound(Domain::Interval { lo, hi: len });
            let bounds = vec![bound];
            return self.fold_loop(
                seed,
                FoldSource::Members(IterPlan { bounds }),
                id,
                |s, acc| step(s, i.clone(), acc),
            );
        };
        if cap as usize > super::super::MAX_UNROLL {
            return unsupported(
                DeclineRule::LoweringCapacityLimit,
                "a sequence walk too large to unroll",
            );
        }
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
        st: &St<'a>,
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
