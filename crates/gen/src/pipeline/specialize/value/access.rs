//! Applying a function, record, tuple or sequence, its domain, and which keys it has

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Name};
use warpspec_value::canon::{Node, OpError, ops};

use super::super::apply::Constructor as Lambda;
use super::super::entries::Evaluated;
use super::super::env::{Bound, Callable, Env, lookup};
use super::super::varying::varies;
use super::super::{
    Halt, R, Spec, St, decline, members, model_member, sorts, static_int, static_str, unsupported,
};
use super::branch::selection;
use super::compare::{comparable, disjoint_value_class, mixed};
use super::updated::{Reached, Then};
use super::{Demand, Made};
use crate::pipeline::analysis::{Application, GraphKeys, OperatorCall, application};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldSource, IterPlan, Sort, Stmt,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Longest sequence a constructor known only at run time is unrolled to; a longer one stops
/// the run
pub(in crate::pipeline::specialize) const SEQ_ROOM: u32 = 64;

/// How many expressions are read to find the functions a choice can return
const CHOICES: u32 = 64;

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
            Application::Function(f, args) => self.function_entry((f, env), (args, env), st, d, id),
            Application::KeptDomain {
                op,
                owner,
                key,
                body,
            } => self.kept_value((op, owner), (key, body), env, st, d, id),
            Application::Operator(OperatorCall::Global(op, args)) => {
                self.call(&Callable::Global(op), args, env, st, d)
            }
            Application::Operator(OperatorCall::Local(slot, args)) => {
                self.call_local(slot, args, env, st, d)
            }
            Application::Builtin(b, args) => self.builtin_value(b, args, env, st, d, e),
            Application::Walk | Application::Predicate | Application::Value => {
                unsupported("a call with no value entry")
            }
        }
    }

    /// `f[args]`: the one entry of a function TLC holds unbuilt, or the function applied. `f` is
    /// written in `at` and the key in `env`
    fn function_entry(
        &mut self,
        f: (&'a Expr, &Env<'a>),
        key: (&'a [Expr], &Env<'a>),
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        self.reached(f, key, st, id, &|s, entry| match entry {
            Reached::Written(body, env) => s.evaluated(body, &env, st, d),
            Reached::Value(v) => s.demanded(v.into(), d, id),
        })
    }

    /// Runs `then` on what `f[args]` reaches, as [`Self::function_entry`] reads the two
    fn reached(
        &mut self,
        (f, at): (&'a Expr, &Env<'a>),
        (args, env): (&'a [Expr], &Env<'a>),
        st: &St,
        id: Option<ExprId>,
        then: Then<'_, 'a, Reached<'a>>,
    ) -> R<Evaluated> {
        let key = (args, env);
        // TLC asks the function of an application to stay unbuilt, and an operator, IF or CASE
        // passes that on to what it returns
        if self.with_target(Entry::Value.function_target(), |s| {
            Ok(s.chooses_unbuilt(f, at, &mut { CHOICES }))
        })? {
            if let ExprKind::Label(x) = &f.kind {
                return self.reached((x, at), key, st, id, then);
            }
            if let ExprKind::Let(g, body) = &f.kind {
                let inner = self.let_env(g, at);
                return self.reached((body, &inner), key, st, id, then);
            }
            if let ExprKind::If(test, yes, no) = &f.kind {
                let test = self.truth(test, at, st, "an IF condition")?;
                return self.conditional_value(
                    test,
                    |s| s.reached((yes, at), key, st, id, then),
                    |s| s.reached((no, at), key, st, id, then),
                );
            }
            if let ExprKind::Case(arms, other) = &f.kind {
                return self.case(arms, other.as_deref(), at, st, f, &|s, arm| {
                    s.reached((arm, at), key, st, id, then)
                });
            }
            if let Some((c, inner)) = self.plain_call(f, at) {
                return self.called(&c, inner, at, st, |s, body, at| {
                    s.reached((body, at), key, st, id, then)
                });
            }
            if let Some(updated) = self.kept_lazy(|s| Ok(s.unbuilt_updates(f, at)))? {
                return self.updated_entry(&updated, key, st, id, then);
            }
        }
        let target = Entry::Value.function_target();
        // an entry that is itself a function is one TLC has not built either
        if let ExprKind::App(outer, first) = &f.kind
            && self.with_target(target, |s| Ok(s.entries_unbuilt(outer, at)))?
        {
            let first = (first.as_slice(), at);
            return self.reached(
                (outer, at),
                first,
                st,
                Some(f.id()),
                &|s, entry| match entry {
                    Reached::Written(body, at) => s.reached((body, &at), key, st, id, then),
                    Reached::Value(f) => {
                        let v = s.apply_at(f, |_| Ok(false), key, st, id)?;
                        then(s, Reached::Value(v))
                    }
                },
            );
        }
        match self.with_target(target, |s| s.selected_constructor(f, at, st))? {
            Some(c) => {
                let entry = self.entry(c, target, args, env, st, id)?;
                self.entered(&entry, st, |s, body, env| {
                    then(s, Reached::Written(body, env.clone()))
                })
            }
            None => {
                let applied = self.applied((f, at), key, st, id)?;
                then(self, Reached::Value(applied))
            }
        }
    }

    /// Whether the entries of `f`, a function TLC holds unbuilt, are functions it holds unbuilt
    fn entries_unbuilt(&mut self, f: &'a Expr, at: &Env<'a>) -> bool {
        self.unbuilt_updates(f, at).is_some()
            || (self.constructor(f, at))
                .is_some_and(|c| matches!(c.body.kind, ExprKind::FuncCons(..)))
    }

    /// Whether `f` is an IF or CASE that can return a function TLC holds unbuilt, or updates one
    /// with EXCEPT, here or in the operators it calls, decided within `steps` expressions
    fn chooses_unbuilt(&mut self, f: &'a Expr, at: &Env<'a>, steps: &mut u32) -> bool {
        let Some(left) = steps.checked_sub(1) else {
            return false;
        };
        *steps = left;
        if let ExprKind::Label(x) = &f.kind {
            return self.chooses_unbuilt(x, at, steps);
        }
        if let ExprKind::Let(g, body) = &f.kind {
            let inner = self.let_env(g, at);
            return self.chooses_unbuilt(body, &inner, steps);
        }
        let mut arm =
            |s: &mut Self, x| s.constructor(x, at).is_some() || s.chooses_unbuilt(x, at, steps);
        if let ExprKind::If(_, yes, no) = &f.kind {
            return arm(self, yes) || arm(self, no);
        }
        if let ExprKind::Case(arms, other) = &f.kind {
            return arms.iter().any(|(_, x)| arm(self, x))
                || other.as_deref().is_some_and(|x| arm(self, x));
        }
        let Some((c, args)) = self.plain_call(f, at) else {
            return self.unbuilt_updates(f, at).is_some();
        };
        let Ok((body, inner)) = self.call_frame(&c, args, at) else {
            return false;
        };
        self.chooses_unbuilt(body, &inner, steps)
    }

    /// The operator `f` calls afresh, where it neither recurses nor has an effect. TLC evaluates
    /// a name without parameters once where startup or a LET keeps it
    pub(super) fn plain_call(
        &self,
        f: &'a Expr,
        at: &Env<'a>,
    ) -> Option<(Callable<'a>, &'a [Expr])> {
        if let ExprKind::Call(op, args) = &f.kind {
            let def = &self.input.program.ops[*op];
            let kept = args.is_empty()
                && matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
            return (!kept && !def.recursive && !def.rec_fn && !self.facts.effects.op(*op).any())
                .then(|| (Callable::Global(*op), args.as_slice()));
        }
        if let ExprKind::CallLocal(slot, args) = &f.kind
            && !args.is_empty()
            && let (Bound::Let(def), outer) = lookup(at, *slot)?
            && !def.recursive
            && !self.facts.effects.at(def.body.id()).any()
        {
            return Some((Callable::Let(def, outer), args.as_slice()));
        }
        None
    }

    pub(super) fn field(
        &mut self,
        record: &'a Expr,
        name: Name,
        env: &Env<'a>,
        st: &St,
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
                    return unsupported("a tuple past 32-bit indices");
                };
                let keys = (1..=n).map(|i| self.tree.int(i)).collect();
                return self.op(self.tree.set(keys), id).map(CoreVal::Static);
            }
            Sort::Record(fs) => {
                let mut keys = Vec::with_capacity(fs.len());
                for n in fs.keys() {
                    let Some(name) = self.tree.names().get(n) else {
                        return unsupported("a record field with no rank startup gave it");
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
            | Sort::Dynamic => return unsupported("DOMAIN of a value whose sort is no function"),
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
            return unsupported("an application of a value whose sort is no function");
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
                    return unsupported("a variant indexed by a non-string");
                };
                let sort = sorts::join_all(rows.iter().filter_map(|fs| fs.get(&name).cloned()));
                if sort == Sort::Bottom {
                    return unsupported("a variant field of unknown sort");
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
            return unsupported("an application whose value has different shapes");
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
        (f, at): (&'a Expr, &Env<'a>),
        (args, env): (&'a [Expr], &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some((items, nth)) = selection(f, args) {
            return self.with_target(Entry::Value.function_target(), |s| {
                for e in &items[..nth] {
                    s.discarded(e, at, st)?;
                }
                let selected = s.value(items[nth], at, st)?;
                for e in &items[nth + 1..] {
                    s.discarded(e, at, st)?;
                }
                Ok(selected)
            });
        }
        let fv = self.with_target(Entry::Value.function_target(), |s| s.value(f, at, st))?;
        let built = |s: &mut Self| {
            s.with_target(Entry::Value.function_target(), |s| {
                Ok(s.func_kind(st, f, at).is_built()
                    || s.form_scope(st).takes_whole_key(s.input, f, at))
            })
        };
        self.apply_at(fv, built, (args, env), st, id)
    }

    /// `f[args]` for an evaluated `f`, which takes the key whole where TLC has `built` it
    fn apply_at(
        &mut self,
        f: CoreVal,
        built: impl FnOnce(&mut Self) -> R<bool>,
        (args, env): (&'a [Expr], &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let fs = sorts::of(&f);
        if !fs.is_function() && !matches!(fs, Sort::Dynamic | Sort::Symbol) {
            return unsupported("an application of a value whose sort is no function");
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
            if wide && !built(self)? {
                return unsupported("a tuple key that may exceed the arity of a lazy function");
            }
        }
        self.apply(f, k, id)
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
            return unsupported("SelectSeq with a literal instead of an operator");
        }
        if !matches!(
            sorts::of(&value),
            Sort::Seq(_) | Sort::Tuple(_) | Sort::Dynamic
        ) {
            return unsupported("SelectSeq of a value whose sort is no sequence");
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
                    return unsupported("an unknown SelectSeq predicate result");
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
            Err(_) => unsupported("a length past 32 bits"),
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
            return unsupported("a sequence walk too large to unroll");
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
