//! Equality, order and inclusion of two values

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Name, Node, OpError, ops};

use super::super::apply::Constructor as Lambda;
use super::super::env::{Bound, Env, lookup};
use super::super::sets::TupleWidth;
use super::super::stored::Compared;
use super::super::varying::ModelTypes;
use super::super::{Halt, R, Spec, St, members, model_member, sorts, static_int, unsupported};
use super::build::all_static;
use crate::pipeline::analysis::{FuncKind, GraphKeys, ModuleSet};
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, CoreExpr, CoreVal, Sort};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// TLC's error where no member of a `CHOOSE`'s set satisfies its predicate, the empty set
/// included
/// The most keys an update of a function is compared with another at one by one
pub(super) const COMPARED_KEYS: usize = 16;

impl<'a> Spec<'a> {
    pub(super) fn part_values(
        &mut self,
        parts: &[(&'a Expr, Env<'a>)],
        st: &St,
    ) -> R<Vec<CoreVal>> {
        parts
            .iter()
            .map(|(x, env)| self.value(x, env, st))
            .collect()
    }

    /// The parts TLC compares of the tuple `x` stands for, in evaluation order: the members of
    /// each nested tuple, through the names that stand for one, and any other expression whole.
    /// It evaluates none of them
    pub(super) fn tuple_parts(
        &mut self,
        x: &'a Expr,
        env: &Env<'a>,
        out: &mut Vec<(&'a Expr, Env<'a>)>,
    ) -> R<()> {
        if let ExprKind::Label(y) = &x.kind {
            return self.tuple_parts(y, env, out);
        }
        if let ExprKind::Tuple(xs) = &x.kind {
            return xs.iter().try_for_each(|y| self.tuple_parts(y, env, out));
        }
        if let ExprKind::Call(op, args) = &x.kind
            && args.is_empty()
            && let def = &self.input.program.ops[*op]
            && !def.rec_fn
            && !matches!(self.input.startup.memos.get(op.index()), Some(Some(_)))
        {
            return self.unfold(|s| s.tuple_parts(&def.body, &None, out));
        }
        if let ExprKind::Local(slot) = &x.kind {
            match lookup(env, *slot) {
                Some((Bound::Lazy(scoped), _)) => {
                    return self.tuple_parts(scoped.expr, &scoped.env, out);
                }
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.no_let_effects(def)?;
                    return self.unfold(|s| s.tuple_parts(&def.body, &at, out));
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {}
            }
        }
        out.push((x, env.clone()));
        Ok(())
    }

    /// `[a]_v` as a value: `v` is compared only where `a` is false
    pub(in crate::pipeline::specialize) fn square(
        &mut self,
        a: &'a Expr,
        v: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let taken = self.truth(a, env, st, "an action")?;
        self.short(false, taken, |s| s.unchanged_value(v, env, st))
    }

    // equality and membership

    /// The set of a standard module `e` stands for, through the names that stand for one
    fn module_set(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> Option<ModuleSet> {
        if !may_be_module_set(e) {
            return None;
        }
        self.inspected(e, env, st).module_set()
    }

    /// Whether `e` is the set of a standard module or a literal holding one, which has no value
    pub(in crate::pipeline::specialize) fn holds_module_set(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> bool {
        match &e.kind {
            ExprKind::Label(x) => self.holds_module_set(x, env, st),
            ExprKind::Tuple(xs) => xs.iter().any(|x| self.holds_module_set(x, env, st)),
            ExprKind::Record(fs) => fs.iter().any(|(_, x)| self.holds_module_set(x, env, st)),
            ExprKind::SetEnum(xs) if let [x] = &xs[..] => self.holds_module_set(x, env, st),
            _ => self.module_set(e, env, st).is_some(),
        }
    }

    /// `e` as TLC compares it with an operand that [holds a module set](Self::holds_module_set):
    /// the parts of a literal apart
    pub(in crate::pipeline::specialize) fn comparison(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Comparison> {
        match &e.kind {
            ExprKind::Label(x) => return self.comparison(x, env, st),
            ExprKind::Tuple(xs) => {
                let parts = xs.iter().map(|x| self.comparison(x, env, st));
                return parts.collect::<R<_>>().map(Comparison::Tuple);
            }
            ExprKind::Record(fs) => {
                let mut fields = Vec::with_capacity(fs.len());
                for (name, x) in fs {
                    let name = self.ranked_name(self.input.program.names.text(*name))?;
                    fields.push((name, self.comparison(x, env, st)?));
                }
                // TLC compares two records in the order it first saw the field names
                fields.sort_by(|(a, _), (b, _)| a.rank().cmp(&b.rank()));
                return Ok(Comparison::Record(fields));
            }
            ExprKind::SetEnum(xs) if let [x] = &xs[..] => {
                let member = self.comparison(x, env, st)?;
                return Ok(Comparison::Singleton(Box::new(member)));
            }
            _ => {}
        }
        if let Some(set) = self.module_set(e, env, st) {
            let ExprKind::Builtin(BuiltinId::Seq, bases) = &e.kind else {
                let form = self.inspected(e, env, st);
                self.form_val(form, st)?;
                return Ok(Comparison::ModuleSet(set, None));
            };
            let [base] = &bases[..] else {
                return unsupported("Seq without one operand");
            };
            let base = self.comparison(base, env, st)?;
            return Ok(Comparison::ModuleSet(set, Some(Box::new(base))));
        }
        self.compared_value(e, env, st).map(Comparison::Value)
    }

    /// The value of `e` for a comparison by its members, which TLC does not make of a set it
    /// has not listed
    pub(in crate::pipeline::specialize) fn compared_value(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let value = self.value(e, env, st)?;
        if self.may_be_unlisted(st, e, env, &value) {
            return unsupported("a comparison with an unlisted set");
        }
        Ok(value)
    }

    /// Whether `a` equals `b`, which TLC asks of `a`
    pub(in crate::pipeline::specialize) fn equals(
        &mut self,
        a: &Comparison,
        b: &Comparison,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        use Comparison as C;
        match (a, b) {
            (C::Value(x), C::Value(y)) => {
                self.compared(&sorts::of(x), &sorts::of(y), id, |_| false)?;
                self.eq(x.clone(), y.clone(), id)
            }
            (C::ModuleSet(x, xs), C::ModuleSet(y, ys)) => {
                self.equal_module_sets([(*x, xs.as_deref()), (*y, ys.as_deref())], id)
            }
            (C::ModuleSet(set, _), C::Value(x)) => {
                self.equals_module_set((*set, Receiver::Set), x, id)
            }
            (C::Value(x), C::ModuleSet(set, _)) => {
                self.equals_module_set((*set, Receiver::Other), x, id)
            }
            (C::Tuple(xs), C::Tuple(ys)) if xs.len() != ys.len() => Ok(self.bool(false)),
            (C::Tuple(xs), C::Tuple(ys)) => self.equal_parts(xs.iter().zip(ys), id),
            (C::Record(xs), C::Record(ys)) if xs.len() != ys.len() => Ok(self.bool(false)),
            (C::Record(xs), C::Record(ys)) => {
                let alike = (xs.iter().zip(ys))
                    .take_while(|((m, _), (n, _))| m == n)
                    .map(|((_, x), (_, y))| (x, y))
                    .collect::<Vec<_>>();
                let differs = alike.len() < xs.len();
                let same = self.equal_parts(alike.into_iter(), id)?;
                if differs {
                    return self.short(true, same, |s| Ok(s.bool(false)));
                }
                Ok(same)
            }
            (C::Singleton(x), C::Singleton(y)) => self.equals(x, y, id),
            // a model value with no type of its own is unequal to any other value
            (C::Value(x), C::Tuple(_) | C::Record(_) | C::Singleton(_))
            | (C::Tuple(_) | C::Record(_) | C::Singleton(_), C::Value(x))
                if sorts::of(x) == Sort::Model =>
            {
                match model_member(x, self.types.typed()) {
                    Some(false) => Ok(self.bool(false)),
                    Some(true) | None => self.model_fault(x, id),
                }
            }
            (C::Tuple(xs), C::Value(y)) => match self.tuple_of(y, id)? {
                Some(ys) => self.equals(a, &ys, id),
                None => unsupported(format!(
                    "a tuple of {} holding a module set compared with a value",
                    xs.len()
                )),
            },
            (C::Value(x), C::Tuple(_)) => match self.tuple_of(x, id)? {
                Some(xs) => self.equals(&xs, b, id),
                None => unsupported("a value compared with a tuple holding a module set"),
            },
            (C::Value(_), C::Record(_) | C::Singleton(_))
            | (C::Record(_) | C::Singleton(_), C::Value(_)) => {
                unsupported("a value compared with a record or set holding a module set")
            }
            (C::ModuleSet(..) | C::Singleton(_), C::Tuple(_) | C::Record(_))
            | (C::ModuleSet(..), C::Singleton(_))
            | (C::Tuple(_) | C::Record(_), C::ModuleSet(..) | C::Singleton(_))
            | (C::Singleton(_), C::ModuleSet(..)) => self.fail(
                FaultCause::EvalError,
                "Attempted to compare a set with a value of another kind".into(),
                id,
            ),
            (C::Tuple(_), C::Record(_)) | (C::Record(_), C::Tuple(_)) => {
                unsupported("a tuple compared with a record, one holding a module set")
            }
        }
    }

    /// Whether the two of every pair are equal, up to the first that are not
    fn equal_parts<'c>(
        &mut self,
        mut pairs: impl Iterator<Item = (&'c Comparison, &'c Comparison)>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let yes = self.bool(true);
        pairs.try_fold(yes, |same, (x, y)| {
            self.short(true, same, |s| s.equals(x, y, id))
        })
    }

    /// The elements of `v` apart where it is a tuple of known length
    fn tuple_of(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<Option<Comparison>> {
        let Sort::Tuple(parts) = sorts::of(v) else {
            return Ok(None);
        };
        let mut elems = Vec::with_capacity(parts.len());
        for i in 1..=parts.len() {
            let key = self.int(i)?;
            elems.push(Comparison::Value(self.apply(v.clone(), key, id)?));
        }
        Ok(Some(Comparison::Tuple(elems)))
    }

    /// Whether the value `x` equals the set of a standard module `set`. `UserValue` compares
    /// only with a set of its own module, and a model value with no type of its own is unequal
    /// to it. `Any` finds itself unequal to a typed one too, where its `equals` is asked
    fn equals_module_set(
        &mut self,
        (set, receiver): (ModuleSet, Receiver),
        x: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let refuse = |s: &mut Self| {
            s.fail(
                FaultCause::EvalError,
                "Attempted to compare a module set with a non-overridden value".into(),
                id,
            )
        };
        match sorts::of(x) {
            Sort::Model => match model_member(x, self.types.typed()) {
                Some(false) => Ok(self.bool(false)),
                Some(true) | None if set == ModuleSet::Any && receiver == Receiver::Set => {
                    Ok(self.bool(false))
                }
                Some(true) | None => self.model_fault(x, id),
            },
            Sort::Dynamic | Sort::Symbol if self.has_arena() => {
                let x = self.whole(x.clone(), id);
                self.unless_model(&x, id, refuse)
            }
            Sort::Dynamic | Sort::Symbol => {
                unsupported("a module set compared with a value of varying kind")
            }
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. } => refuse(self),
        }
    }

    /// Whether two sets of standard modules are equal, which each module's `compareTo` answers
    /// for its own sets alone, and `Any` for none. Two `Seq` compare what they are sequences of
    fn equal_module_sets(
        &mut self,
        [a, b]: [(ModuleSet, Option<&Comparison>); 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        use ModuleSet as M;
        match (a.0, b.0) {
            (M::Nat, M::Nat) | (M::Int, M::Int) | (M::Strings, M::Strings) => Ok(self.bool(true)),
            (M::Nat, M::Int) | (M::Int, M::Nat) => Ok(self.bool(false)),
            (M::Sequences, M::Sequences) => match (a.1, b.1) {
                (Some(x), Some(y)) => self.equals(x, y, id),
                _ => unsupported("a comparison of sets of sequences through a name"),
            },
            (M::Nat | M::Int | M::Strings | M::Any | M::Sequences, _) => self.fail(
                FaultCause::ModuleError,
                "Attempted to compare a module set with one of another module".into(),
                id,
            ),
        }
    }

    pub(super) fn construction(
        &self,
        recursive: bool,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
    ) -> Constructor {
        Constructor::of(
            recursive,
            binds
                .iter()
                .map(|b| self.form(st, &b.set, env).reduces() == Some(true)),
        )
    }

    /// Whether TLC evaluates every entry of `c` under `target` before it reads the key
    pub(in crate::pipeline::specialize) fn built_before_key(
        &self,
        c: &super::super::apply::Constructor<'a>,
        target: FunctionTarget,
        st: &St,
    ) -> R<bool> {
        if c.recursive || target == FunctionTarget::KeepLazy {
            return Ok(false);
        }
        let reduces = |b: &Bind| self.form(st, &b.set, &c.env).reduces();
        if c.binds.iter().any(|b| reduces(b) == Some(false)) {
            return Ok(false);
        }
        if c.binds.iter().any(|b| reduces(b).is_none()) {
            return unsupported(
                "an initial predicate applying a function over a set TLC may not list",
            );
        }
        Ok(true)
    }

    /// `f[args]` with every entry of `f` evaluated first
    pub(in crate::pipeline::specialize) fn applied_built(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let built = self.value(f, env, st)?;
        let key = self.key(args, env, st, id)?.value;
        self.apply(built, key, id)
    }

    /// Whether the values of `a` and `b` are equal
    pub(super) fn equal(
        &mut self,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if self.holds_module_set(a, env, st) || self.holds_module_set(b, env, st) {
            let x = self.comparison(a, env, st)?;
            let y = self.comparison(b, env, st)?;
            return self.equals(&x, &y, id);
        }
        if let Some(bases) = self.power_bases([a, b], env, st) {
            return self.equal_powersets(bases, st, id);
        }
        // TLC evaluates both operands before equality forces a lazy function.
        // forcing happens outside the eager constructor's source wrapper
        let (x, y) = if let Some(c) = self.unbuilt(a, env, st) {
            self.forced_operands(&c, b, env, st, id)?
        } else {
            let x = self.value(a, env, st)?;
            if sorts::of(&x) == Sort::Model
                && model_member(&x, self.types.typed()) == Some(false)
                && let Some(c) = self.unbuilt(b, env, st)
            {
                self.bind_sets(c.binds, &c.env, st, id)?;
                return Ok(self.bool(false));
            }
            (x, self.value(b, env, st)?)
        };
        self.equal_values([a, b], [x, y], env, st, id)
    }

    /// The function constructor `e` stands for, where TLC still holds it unbuilt
    pub(super) fn unbuilt(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> Option<Lambda<'a>> {
        self.constructor(e, env).filter(|c| {
            !self
                .construction(c.recursive, c.binds, &c.env, st)
                .builds(self.target)
        })
    }

    fn equal_powersets(
        &mut self,
        [x, y]: [(&'a Expr, Env<'a>); 2],
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = self.value(x.0, &x.1, st)?;
        let y = self.value(y.0, &y.1, st)?;
        self.compared(&sorts::of(&x), &sorts::of(&y), id, |_| false)?;
        self.eq(x, y, id)
    }

    /// The function `c`, built once the other operand `b` is evaluated, and that operand
    fn forced_operands(
        &mut self,
        c: &Lambda<'a>,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<(CoreVal, CoreVal)> {
        let sets = self.bind_sets(c.binds, &c.env, st, id)?;
        let y = self.value(b, env, st)?;
        if !sorts::of(&y).is_function() {
            return unsupported("a lazy function compared to a possible non-function");
        }
        let Some(keys) = all_static(&sets) else {
            return unsupported("lazy function equality with varying domains");
        };
        let entry = (TupleWidth::AtLeast, self.raising);
        let x = self.function_entries(c.binds, c.body, &c.env, st, &keys, entry)?;
        Ok((x, y))
    }

    /// Whether `x` and `y`, the values of `a` and `b`, are equal
    fn equal_values(
        &mut self,
        [a, b]: [&'a Expr; 2],
        [x, y]: [CoreVal; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if sorts::of(&y).is_function() && self.func_kind(st, a, env) == FuncKind::Record {
            match self.func_kind(st, b, env).converts_empty_to_record() {
                Some(true) => {}
                converts => match self.empty_function(&y) {
                    Some(false) => {}
                    Some(true) if converts == Some(false) => {
                        return self.fail(
                            FaultCause::EvalError,
                            "Cannot compare a record with an interval function".into(),
                            id,
                        );
                    }
                    _ => {
                        return mixed(
                            id,
                            "record comparison with a possibly empty interval function".into(),
                        );
                    }
                },
            }
        }
        self.compared(&sorts::of(&x), &sorts::of(&y), id, |s| {
            s.may_be_unlisted(st, a, env, &x) || s.may_be_unlisted(st, b, env, &y)
        })?;
        self.eq(x, y, id)
    }

    /// What `SUBSET x` and `SUBSET y` are powersets of. TLC compares two powersets by these
    /// alone, so neither has to be a set
    fn power_bases(
        &mut self,
        sides: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
    ) -> Option<[(&'a Expr, Env<'a>); 2]> {
        let [a, b] = sides.map(|e| self.inspected(e, env, st).power_base());
        Some([a?, b?])
    }

    /// TLC's `a = b`
    pub(in crate::pipeline::specialize) fn eq(
        &mut self,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let equal = self.op(self.tree.eq(x, y), id)?;
            return Ok(self.bool(equal));
        }
        match self.compares(&a, &b) {
            Compared::Never => return Ok(self.bool(false)),
            // listing the possibilities proves equality can hold, but does not
            // make a tuple's other elements fit the literal's register sort
            Compared::Sometimes => {
                if self.has_arena()
                    && !comparable(&sorts::of(&a), &sorts::of(&b), self.types)
                    && !self.same_register(&a, &b)
                {
                    return self.on_arena(ArenaOp::Eq, [a, b], id);
                }
            }
            Compared::Unknown => {
                let (sa, sb) = (sorts::of(&a), sorts::of(&b));
                if let (Some(ca), Some(cb)) = (disjoint_value_class(&sa), disjoint_value_class(&sb))
                    && ca != cb
                {
                    return self.fail(
                        FaultCause::EvalError,
                        format!(
                            "Attempted to check equality of incompatible values ({sa:?} and {sb:?})"
                        ),
                        id,
                    );
                }
                if !comparable(&sa, &sb, self.types) {
                    if !self.has_arena() {
                        return mixed(
                            id,
                            format!(
                                "an equality of a {sa:?} with a {sb:?}, which TLC may answer by \
                             receiver"
                            ),
                        );
                    }
                    if !self.same_register(&a, &b) {
                        return self.on_arena(ArenaOp::Eq, [a, b], id);
                    }
                }
            }
        }
        if let Some(keys) = self.updated_keys(&a, &b) {
            let mut same = self.bool(true);
            for key in keys {
                let x = self.apply(a.clone(), CoreVal::Static(key.clone()), id)?;
                let y = self.apply(b.clone(), CoreVal::Static(key), id)?;
                let here = self.eq(x, y, id)?;
                same = self.connect(true, same, here);
            }
            return Ok(same);
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::Eq, a, b), Sort::Bool))
    }

    pub(super) fn known_domain(&mut self, f: &CoreVal) -> Option<CanonValue> {
        let shape = self.shape(f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        self.shapes.known(keys).cloned()
    }

    /// TLC's element-wise equality between a fixed-length tuple `a` and a tuple or sequence `b`,
    /// checking length first and short-circuiting on the first unequal element
    pub(super) fn tuple_eq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let len_a = match (&a, sorts::of(&a)) {
            (_, Sort::Tuple(xs)) => xs.len(),
            (CoreVal::Static(c), _) => match c.node() {
                Node::Seq(xs) => xs.len(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Rec(_)
                | Node::Fun(_) => return self.eq(a, b, id),
            },
            _ => return self.eq(a, b, id),
        };
        if let Sort::Tuple(ys) = sorts::of(&b)
            && ys.len() != len_a
        {
            return Ok(self.bool(false));
        }
        let same_len = match sorts::of(&b) {
            Sort::Tuple(_) => self.bool(true),
            Sort::Seq(_) => {
                let lb = self.length(&b, id)?;
                let la = self.int(len_a)?;
                self.eq(lb, la, id)?
            }
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => return self.eq(a, b, id),
        };
        self.short(true, same_len, |s| {
            let mut acc = s.bool(true);
            for i in 1..=len_a {
                acc = s.short(true, acc, |s| {
                    let idx = s.int(i)?;
                    let ea = s.apply(a.clone(), idx.clone(), id)?;
                    let eb = s.apply(b.clone(), idx, id)?;
                    s.eq(ea, eb, id)
                })?;
            }
            Ok(acc)
        })
    }

    /// `x \in set` for an evaluated set
    pub(in crate::pipeline::specialize) fn contains(
        &mut self,
        x: CoreVal,
        set: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(a), CoreVal::Static(b)) = (&x, &set) {
            let r = ops::mem::<_, OpError>(self.tree, a, b);
            let r = self.op(r, id)?;
            return Ok(self.bool(r));
        }
        if let CoreVal::Static(b) = &set
            && members(b).is_some_and(|m| m.is_empty())
        {
            return Ok(self.bool(false));
        }
        if let Some(held) = self.contains_all(&x, &set) {
            return Ok(self.bool(held));
        }
        let ss = sorts::of(&set);
        if self.has_arena()
            && (ss == Sort::Dynamic
                || matches!(&ss, Sort::Set(e) if !comparable(&sorts::of(&x), e, self.types)))
        {
            return self.on_arena(ArenaOp::In, [x, set], id);
        }
        if !matches!(ss, Sort::Set(_)) {
            return unsupported("membership in a value whose sort is no set");
        }
        if !comparable(&sorts::of(&x), &sorts::elem(&ss), self.types) {
            return mixed(
                id,
                "membership of a value of another sort than the set's members".into(),
            );
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::In, x, set), Sort::Bool))
    }

    pub(in crate::pipeline::specialize) fn subseteq(
        &mut self,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let r = ops::is_subseteq::<_, OpError>(self.tree, x, y);
            let r = self.op(r, id)?;
            return Ok(self.bool(r));
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        if !matches!(sa, Sort::Set(_) | Sort::Dynamic | Sort::Bottom) {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to evaluate an expression of form S \\subseteq T, but S was not \
                 enumerable."
                    .into(),
                id,
            );
        }
        // TLC finds each member of a set equal to itself; only skip runtime checks when both
        // sides are statically known sets
        if matches!(sa, Sort::Set(_))
            && matches!(sb, Sort::Set(_))
            && (a == b || self.within(&a, &b))
        {
            return Ok(self.bool(true));
        }
        if self.has_arena()
            && (sa == Sort::Dynamic
                || sb == Sort::Dynamic
                || !matches!(sb, Sort::Set(_))
                || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types))
        {
            return self.on_arena(ArenaOp::SubsetEq, [a, b], id);
        }
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types)
        {
            return mixed(
                id,
                "a subset test of sets whose members TLC may compare by receiver".into(),
            );
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::SubsetEq, a, b), Sort::Bool))
    }

    /// An integer comparison, with the error of TLC's module for an operand of another kind
    pub(in crate::pipeline::specialize) fn compare(
        &mut self,
        op: CoreBinOp,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let a = self.integer(a, FaultCause::ModuleError, id)?;
        let b = self.integer(b, FaultCause::ModuleError, id)?;
        if let (Some(x), Some(y)) = (static_int(&a), static_int(&b)) {
            let r = match op {
                CoreBinOp::Lt => x < y,
                CoreBinOp::Le => x <= y,
                CoreBinOp::Gt => x > y,
                CoreBinOp::Ge => x >= y,
                CoreBinOp::Eq
                | CoreBinOp::Ne
                | CoreBinOp::Add
                | CoreBinOp::Sub
                | CoreBinOp::Mul
                | CoreBinOp::Bit(_)
                | CoreBinOp::Div
                | CoreBinOp::Mod
                | CoreBinOp::Pow
                | CoreBinOp::Range
                | CoreBinOp::In
                | CoreBinOp::SubsetEq
                | CoreBinOp::Append
                | CoreBinOp::Concat
                | CoreBinOp::Apply
                | CoreBinOp::And
                | CoreBinOp::Or => return unsupported("an integer comparison of another operator"),
            };
            return Ok(self.bool(r));
        }
        Ok(self.bind(CoreExpr::Binary(op, a, b), Sort::Bool))
    }

    /// `v` as an integer, TLC's error of `cause` for a value of another kind: a method that
    /// tests its operand raises its module's own error, and one that only casts it fails in
    /// Java, which TLC reports as an error of its evaluator
    pub(in crate::pipeline::specialize) fn integer(
        &mut self,
        v: CoreVal,
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => match c.node() {
                Node::Int(_) => Ok(v),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => self.fail(
                    cause,
                    "A value that is no integer was used as an integer".into(),
                    id,
                ),
            },
            CoreVal::Dynamic(_, Sort::Int) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let label = "A value that is no integer was used as an integer".to_owned();
                Ok(self.of_kind(v, Sort::Int, (cause, label), id))
            }
            CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom) => {
                unsupported("an arithmetic operand whose shape varies across states")
            }
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. },
            ) => self.fail(
                cause,
                "A value that is no integer was used as an integer".into(),
                id,
            ),
        }
    }

    /// The key test of a function TLC may hold as a lambda or a graph, where no test of `k`
    /// against its domain can raise, so both answer alike
    pub(super) fn agreed_keys(
        &self,
        kind: FuncKind,
        f: &CoreVal,
        k: &CoreVal,
    ) -> Option<GraphKeys> {
        if kind == FuncKind::LazyListed {
            return Some(GraphKeys::Listed);
        }
        let ks = sorts::of(k);
        let Sort::Function { dom, .. } = sorts::of(f) else {
            return None;
        };
        (matches!(kind, FuncKind::Lazy | FuncKind::NonInterval)
            && matches!(ks, Sort::Set(_) | Sort::Model | Sort::Bool)
            && self.keyed_alike(k, &dom))
        .then_some(GraphKeys::Mixed)
    }

    /// Whether TLC finds the key `k` among those of sort `dom` by value alone
    pub(super) fn keyed_alike(&self, k: &CoreVal, dom: &Sort) -> bool {
        comparable(&sorts::of(k), dom, self.types)
    }
}

/// Values TLC may compare only by their Java class
pub(in crate::pipeline::specialize) fn mixed<T>(expr: Option<ExprId>, why: String) -> R<T> {
    Err(Halt::Decline(crate::pipeline::admission::Decline::path(
        TrapReason::MixedKinds,
        DeclineReason::IdentitySensitive {
            op: None,
            expr,
            why,
        },
    )))
}

/// Disjoint TLC value classes whose equality always raises `EvalError` regardless of receiver
/// order (excluding `Model`, `Dynamic`, and `Bottom`)
fn disjoint_value_class(s: &Sort) -> Option<u8> {
    match s {
        Sort::Bool => Some(0),
        Sort::Int => Some(1),
        Sort::Str => Some(2),
        Sort::Set(_) => Some(3),
        Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => Some(4),
        Sort::Bottom | Sort::Symbol | Sort::Model | Sort::Dynamic => None,
    }
}

/// Whether TLC compares values of sorts `a` and `b` by value alone, with no error a receiver
/// could raise: only where both have one shape, and model values are compared only with model
/// values and only when no two can have types of their own (`A_1` and `B_1`), which fail to compare
pub(in crate::pipeline::specialize) fn comparable(a: &Sort, b: &Sort, types: ModelTypes) -> bool {
    let j = sorts::join(a, b);
    !sorts::has_dynamic(&j) && !(types.clash() && contains_model(&j))
}

/// An operand of a comparison, apart as far as it can hold a set of a standard module, which
/// has no value
pub(in crate::pipeline::specialize) enum Comparison {
    /// The set of a module, with what a `Seq` is the sequences of
    ModuleSet(ModuleSet, Option<Box<Comparison>>),
    Value(CoreVal),
    Tuple(Vec<Comparison>),
    /// The fields in the order TLC compares them
    Record(Vec<(Name, Comparison)>),
    Singleton(Box<Comparison>),
}

/// Whose `equals` TLC asks where one operand is a set of a standard module
#[derive(Clone, Copy, PartialEq, Eq)]
enum Receiver {
    Set,
    Other,
}

/// Whether `e` has a form that can stand for a set of a standard module
fn may_be_module_set(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Label(x) => may_be_module_set(x),
        ExprKind::Builtin(b, _) => matches!(
            b,
            BuiltinId::Nat
                | BuiltinId::IntSet
                | BuiltinId::Strings
                | BuiltinId::Seq
                | BuiltinId::Any
        ),
        kind => matches!(
            kind,
            ExprKind::Local(_) | ExprKind::Call(..) | ExprKind::Let(..) | ExprKind::Var(_)
        ),
    }
}

/// Whether a sort holds model values anywhere
pub(in crate::pipeline::specialize) fn contains_model(s: &Sort) -> bool {
    match s {
        Sort::Symbol | Sort::Model | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => contains_model(e),
        Sort::Tuple(xs) => xs.iter().any(contains_model),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(contains_model)),
        Sort::Record(fs) => fs.values().any(contains_model),
        Sort::Function { dom, range } => contains_model(dom) || contains_model(range),
    }
}
