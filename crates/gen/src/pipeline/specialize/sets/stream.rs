//! The members of a set expression in the order TLC lists them, repeats kept where it keeps them

use warpspec_sema::evaluation::{Entry, Startup};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, OpId};
use warpspec_value::canon::CanonValue;

use super::super::env::{Bound, Callable, Env, lookup};
use super::super::value::Demand;
use super::super::{Halt, MAX_UNROLL, R, Spec, St, static_bool, too_large, unsupported};
use super::{SetVal, member_frames};
use crate::pipeline::analysis::{
    Application, FuncKind, LazyForm, OperatorCall, SetClass, ShapeFrames, application,
    private_union,
};
use crate::pipeline::core_ir::CoreVal;
use crate::pipeline::types::DeclineReason;

/// Most members a register has room for of a set no stored form bounds
pub(super) const UNSIZED_ROOM: u32 = 64;

/// The members `x' \in S` assigns, in TLC's order
pub(in crate::pipeline::specialize) enum Stream {
    /// Known at compile time, repeats included
    Static(Vec<CanonValue>),
    /// A set known only at run time, whose members a loop visits in TLC's order
    Dynamic(CoreVal),
    /// A lazy union enumerates its two streams without deduplicating their overlap
    Concat(Box<[Stream; 2]>),
}

/// What a lazy `\cap`, `\` or filter keeps of the members of the set it enumerates
pub(super) enum Keep<'a> {
    /// The members of this set
    In(SetVal<'a>),
    /// The members outside this set
    Out(SetVal<'a>),
    /// The members this bound's predicate holds for
    Pred(&'a Bind, &'a Expr, Env<'a>),
}

impl<'a> Spec<'a> {
    /// The members `x' \in e` assigns, in TLC's order
    pub(in crate::pipeline::specialize) fn stream(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Stream> {
        self.charge(1)?;
        if st.mode == super::super::Mode::Witness
            && let Some(v) = self.target(e, env, st)?
            && let Some(assignment) = &st.primed[v.index()]
            && let super::super::Binding::Witness(w) = &assignment.facts
            && let Some(union) = &w.union
        {
            if union.order.replace(super::super::UnionOrder::Observed)
                != super::super::UnionOrder::Fresh
            {
                return unsupported("enumerating a lazy union after another use of the witness");
            }
            let source = &union.source;
            let before = &union.before;
            // only reuse a pure source. Replaying an effect would run it twice
            if self.facts.effects.at(source.expr.id()).any() {
                return unsupported("enumerating a previously assigned union with effects");
            }
            if let Some(body) = private_union(self.input, source.expr)
                && !self.facts.effects.at(body.id()).any()
            {
                return self.stream(body, &None, before);
            }
            return self.stream(source.expr, &source.env, before);
        }
        if let Some(op) = self.shared_repeats(st, e, env, 32)? {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: Some(op),
                expr: Some(e.id()),
                why: "walking a constant definition whose set may repeat members: TLC shares \
                      the value and meets each repeat only until some operation builds it in \
                      place"
                    .into(),
            }));
        }
        let Some((e, source)) = self.unwrap_set_tracked(st, e, env) else {
            return unsupported("an assignment through deeply nested set definitions");
        };
        let env = &source;
        let id = Some(e.id());
        // evaluating the call as a canonical set would discard repeated assignments
        if let ExprKind::Call(_, args) = &e.kind
            && !args.is_empty()
            && let Application::Operator(OperatorCall::Global(op, args)) =
                application(self.input, e, Entry::Value)?
        {
            return self.called(&Callable::Global(op), args, env, st, |s, body, env| {
                s.stream(body, env, st)
            });
        }
        let class = self.form(st, e, env);
        // TLC keeps UNION lazily over some sets, listing the overlaps of their members
        if let ExprKind::Builtin(BuiltinId::BigUnion, args) = &e.kind
            && class.reduces() != Some(true)
        {
            if let [inner] = args.as_slice()
                && let Some(stream) = self.separated_big_union(inner, env, st, id)?
            {
                return Ok(stream);
            }
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "an assignment from a UNION whose order the syntax does not tell".into(),
            }));
        }
        if let ExprKind::Builtin(BuiltinId::Union, args) = &e.kind
            && let [a, b] = args.as_slice()
        {
            return self.union_stream(e, [a, b], class, env, st);
        }
        if let ExprKind::Builtin(op @ (BuiltinId::Intersect | BuiltinId::SetMinus), args) = &e.kind
            && let [a, b] = args.as_slice()
        {
            if !self.narrows_lazily(st, e, a, class, env)? {
                return self.whole_stream(e, env, st);
            }
            let base = self.stream(a, env, st)?;
            let s = self.set_val(b, env, st)?;
            let keep = if *op == BuiltinId::SetMinus {
                Keep::Out(s)
            } else {
                Keep::In(s)
            };
            return self.kept_stream(base, &keep, st, id);
        }
        if let ExprKind::SetFilter(b, p) = &e.kind {
            if st.mode == super::super::Mode::Init
                && !self.facts.effects.at(e.id()).any()
                && let Some(rows) = self.product_filter(b, p, env, st)?
            {
                return Ok(Stream::Static(rows));
            }
            if !self.narrows_lazily(st, e, &b.set, class, env)? {
                return self.whole_stream(e, env, st);
            }
            let base = self.stream(&b.set, env, st)?;
            if !matches!(&base, Stream::Static(xs) if xs.is_empty())
                && self.facts.effects.at(p.id()).any()
            {
                return unsupported("a filter with effects TLC runs as it enumerates a lazy set");
            }
            self.binds_tuples(st, std::slice::from_ref(b), env)?;
            return self.kept_stream(base, &Keep::Pred(b, p, env.clone()), st, id);
        }
        self.whole_stream(e, env, st)
    }

    /// A conditional can select different kinds of set on each iteration. Distinct
    /// enumeration is sufficient in both arms, even when their classes disagree.
    fn distinct_component(&self, st: &St, e: &'a Expr, env: &Env<'a>, fuel: u8) -> bool {
        let Some(next) = fuel.checked_sub(1) else {
            return false;
        };
        if self.enumerates_distinct(st, e, env) {
            return true;
        }
        if let ExprKind::If(_, yes, no) = &e.kind {
            return [yes, no]
                .into_iter()
                .all(|arm| self.distinct_component(st, arm, env, next));
        }
        if let ExprKind::Call(op, args) = &e.kind {
            let def = &self.input.program.ops[*op];
            if !def.recursive
                && !def.rec_fn
                && def.rec_dom_owner.is_none()
                && def.params.len() == args.len()
                && def.params.iter().all(|&n| n == 0)
            {
                let inner = None.arguments(args, env);
                return self.distinct_component(st, &def.body, &inner, next);
            }
        }
        false
    }

    /// A static `UNION inner` whose outer set lists canonically, whose component sets each
    /// enumerate distinct members without repeats, and whose non-empty components are strictly
    /// separated in TLC's order: lazy enumeration then matches canonical order with zero repeats
    fn separated_big_union(
        &mut self,
        inner: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Option<Stream>> {
        if !self.form(st, inner, env).lists_canonically() || self.facts.effects.at(inner.id()).any()
        {
            return Ok(None);
        }
        let Some((src, src_env)) = self.unwrap_set_tracked(st, inner, env) else {
            return Ok(None);
        };
        let distinct_parts = if let ExprKind::SetMap(body, binds) = &src.kind {
            let inner_env = member_frames(binds, &src_env);
            self.distinct_component(st, body, &inner_env, 32)
        } else if let ExprKind::SetEnum(xs) = &src.kind {
            xs.iter()
                .all(|x| self.distinct_component(st, x, &src_env, 32))
        } else {
            false
        };
        if !distinct_parts {
            return Ok(None);
        }
        self.open();
        let evaluated = self.value(inner, env, st);
        let stmts = self.close();
        let outer = match evaluated {
            Ok(CoreVal::Static(outer)) => outer,
            Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(None),
            Err(halt @ Halt::Halted(_)) => return Err(halt),
        };
        if !stmts.is_empty() {
            return Ok(None);
        }
        let parts = self.set_members(&outer, id)?.to_vec();
        let mut out = Vec::new();
        let mut prev_last: Option<CanonValue> = None;
        for part in &parts {
            let ms = self.set_members(part, id)?;
            if let (Some(prev), Some(first)) = (&prev_last, ms.first())
                && self.tree.cmp(prev, first) != Ok(std::cmp::Ordering::Less)
            {
                return Ok(None);
            }
            if let Some(last) = ms.last() {
                prev_last = Some(last.clone());
            }
            out.extend_from_slice(ms);
        }
        self.lists(Some(out.len() as u64), id)?;
        Ok(Some(Stream::Static(out)))
    }

    /// `a \cup b`: TLC evaluates the left operand before the right, then asks the first side
    /// that reduces to take the other: two that reduce make one normalized set; one that
    /// reduces goes first in a lazy union (duplicates included); neither keeps written order
    fn union_stream(
        &mut self,
        e: &'a Expr,
        [a, b]: [&'a Expr; 2],
        class: SetClass,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Stream> {
        let id = Some(e.id());
        let identity = |why: &str| {
            Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: why.into(),
            }))
        };
        match class.reduces() {
            Some(true) => return self.whole_stream(e, env, st),
            Some(false) => {}
            None => {
                return identity(
                    "an assignment from a union TLC may or may not keep lazily, which decides \
                     whether it enumerates repeats",
                );
            }
        }
        let swapped = match (
            self.form(st, a, env).reduces(),
            self.form(st, b, env).reduces(),
        ) {
            (Some(true) | Some(false), Some(false)) => false,
            (Some(false), Some(true)) => {
                if self.facts.effects.at(a.id()).any() {
                    return identity(
                        "an assignment from a union whose lazy left operand has effects that \
                         may interleave with enumerating the right operand",
                    );
                }
                true
            }
            (None, Some(true) | Some(false) | None)
            | (Some(true) | Some(false), None)
            | (Some(true), Some(true)) => {
                return identity(
                    "an assignment from a union whose side TLC may or may not hold reduced, \
                     which decides the order it enumerates",
                );
            }
        };
        let x = self.stream(a, env, st)?;
        let y = self.stream(b, env, st)?;
        match if swapped { (y, x) } else { (x, y) } {
            (Stream::Static(mut p), Stream::Static(q)) => {
                p.extend(q);
                if p.len() > MAX_UNROLL {
                    return too_large("a union", Some(p.len()), id);
                }
                Ok(Stream::Static(p))
            }
            (first, second) => Ok(Stream::Concat(Box::new([first, second]))),
        }
    }

    /// Whether `e`, a `\cap`, `\` or filter of the enumerated operand `base`, must enumerate
    /// `base`'s own stream: TLC keeps it lazily and `base` may repeat members. Where `base`
    /// enumerates distinct members, or TLC computes `e`, it enumerates normalized either way
    fn narrows_lazily(
        &mut self,
        st: &St<'a>,
        e: &'a Expr,
        base: &'a Expr,
        class: SetClass,
        env: &Env<'a>,
    ) -> R<bool> {
        if class.reduces() == Some(true) || self.enumerates_distinct(st, base, env) {
            return Ok(false);
        }
        match class.reduces() {
            Some(false) => Ok(true),
            // `base`'s own stream is then the order the built set has too
            Some(true) | None if self.meets_once(st, base, env, 32)? => Ok(true),
            Some(true) | None => Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(e.id()),
                why: "an assignment from a set TLC may or may not keep lazily over a set that \
                      repeats members, which decides whether it enumerates the repeats"
                    .into(),
            })),
        }
    }

    /// The members of `base` that `keep` admits, in `base`'s order, repeats included. Each
    /// test runs as TLC runs it while it enumerates the lazy set, so only a test this pass
    /// decides with no statement left to run is admitted
    fn kept_stream(
        &mut self,
        base: Stream,
        keep: &Keep<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Stream> {
        let Stream::Static(ms) = base else {
            return unsupported("a lazy set narrowed as it enumerates members known at run time");
        };
        let mut out = Vec::with_capacity(ms.len());
        for m in ms {
            self.open();
            let r = self.keeps(&m, keep, st, id);
            let stmts = self.close();
            match r {
                Ok(v) => match static_bool(&v) {
                    Some(kept) if stmts.is_empty() => {
                        if kept {
                            out.push(m);
                        }
                    }
                    Some(_) | None => {
                        return unsupported(
                            "a lazy set whose member test runs as it enumerates, known only at \
                             run time",
                        );
                    }
                },
                Err(Halt::Fails(_)) => {
                    return unsupported("a lazy set whose member test fails as it enumerates");
                }
                Err(h @ (Halt::Decline(_) | Halt::Halted(_))) => return Err(h),
            }
        }
        Ok(Stream::Static(out))
    }

    fn keeps(
        &mut self,
        m: &CanonValue,
        keep: &Keep<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = CoreVal::Static(m.clone());
        match keep {
            Keep::In(s) => self.member(x, s, FuncKind::Unknown, st, id),
            Keep::Out(s) => {
                let v = self.member(x, s, FuncKind::Unknown, st, id)?;
                Ok(self.not(v))
            }
            Keep::Pred(b, p, env) => {
                let benv =
                    self.bind_context(std::slice::from_ref(*b), std::slice::from_ref(m), env, id)?;
                self.raising(self.raising.caught(), |s| {
                    s.truth(p, &benv, st, "a set filter's predicate")
                })
            }
        }
    }

    /// The members of the set `e` evaluates to, in the order TLC enumerates a normalized set
    fn whole_stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        let id = Some(e.id());
        // a set taken out of another value, such as a field or a chosen member, is walked as
        // its operation left it, a lazy union's repeats included
        if self.form(st, e, env) != SetClass::Lazy(LazyForm::Infinite)
            && !self.enumerates_distinct(st, e, env)
        {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "an assignment from a set TLC may hold unbuilt, which it enumerates with \
                      repeats"
                    .into(),
            }));
        }
        let v = self.value_by(e, env, st, Demand::Assignment)?;
        match self.enumerable(v, id)? {
            CoreVal::Static(c) => {
                let ms = self.set_members(&c, id)?;
                Ok(Stream::Static(ms.to_vec()))
            }
            v @ CoreVal::Dynamic(..) => Ok(Stream::Dynamic(v)),
        }
    }

    /// Whether a walk of `e` meets each member once and in the order the built set lists them,
    /// so that it makes no difference whether a use has built it: a set that enumerates
    /// distinct members, a union of parts that never overlap, or a filter of either
    fn meets_once(&mut self, st: &St<'a>, e: &'a Expr, env: &Env<'a>, depth: usize) -> R<bool> {
        let Some(next) = depth.checked_sub(1) else {
            return Ok(false);
        };
        self.charge(1)?;
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(false);
        };
        if self.enumerates_distinct(st, e, &env) {
            return Ok(true);
        }
        match &e.kind {
            ExprKind::SetFilter(b, _) => self.meets_once(st, &b.set, &env, next),
            ExprKind::Builtin(BuiltinId::BigUnion, args) => match args.as_slice() {
                [inner] => {
                    let parts = self.separated_big_union(inner, &env, st, Some(e.id()))?;
                    Ok(parts.is_some())
                }
                _ => Ok(false),
            },
            ExprKind::Call(_, args) if !args.is_empty() => {
                match application(self.input, e, Entry::Value)? {
                    Application::Operator(OperatorCall::Global(op, args)) => {
                        self.called(&Callable::Global(op), args, &env, st, |s, body, env| {
                            s.meets_once(st, body, env, next)
                        })
                    }
                    Application::Operator(OperatorCall::Local(..))
                    | Application::Kept(_)
                    | Application::KeptDomain { .. }
                    | Application::Function(..)
                    | Application::Builtin(..)
                    | Application::Walk
                    | Application::Predicate
                    | Application::Value => Ok(false),
                }
            }
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
            | ExprKind::Label(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => Ok(false),
        }
    }

    /// The constant definition a walk of `e` reaches through the wrappers
    /// [`unwrap_set`](crate::pipeline::analysis::unwrap_set) follows, where its value may enumerate repeats. TLC computes such a definition once and
    /// shares its value, and any use that converts it in place (`Cardinality`, an equality, a
    /// fingerprint, a listing elsewhere in the spec) makes every later walk meet each member
    /// once, which the compiled walk cannot follow; a LET definition is computed again at each
    /// use, so no use builds another's value
    fn shared_repeats(
        &mut self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> R<Option<OpId>> {
        let Some(next) = depth.checked_sub(1) else {
            return Ok(None);
        };
        self.charge(1)?;
        if let ExprKind::Label(x) = &e.kind {
            return self.shared_repeats(st, x, env, next);
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let inner = self.let_env(g, env);
            return self.shared_repeats(st, body, &inner, next);
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match lookup(env, *slot) {
                Some((Bound::Lazy(scoped), _)) => {
                    self.shared_repeats(st, scoped.expr, &scoped.env, next)
                }
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.shared_repeats(st, &def.body, &at, next)
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => Ok(None),
            };
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
        {
            let def = &self.input.program.ops[*op];
            if def.startup == Startup::Value && !self.enumerates_distinct(st, e, env) {
                let once = self.meets_once(st, &def.body, &None, next)?;
                return Ok((!once).then_some(*op));
            }
            if def.params.is_empty() && !def.rec_fn {
                return self.shared_repeats(st, &def.body, &None, next);
            }
        }
        Ok(None)
    }
}
