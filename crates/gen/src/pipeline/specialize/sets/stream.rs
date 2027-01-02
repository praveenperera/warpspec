//! The members of a set expression in the order TLC lists them, repeats kept where it keeps them

use std::fmt;
use std::rc::Rc;

use warpspec_sema::evaluation::{Entry, Startup};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, OpId};
use warpspec_value::canon::CanonValue;

use super::super::env::{Bound, Callable, Env, lookup};
use super::super::value::Demand;
use super::super::{Halt, MAX_UNROLL, R, Spec, St, static_bool, too_large, unsupported};
use super::{SetVal, member_frames};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{
    Application, FuncKind, LazyForm, OperatorCall, SetClass, ShapeFrames, application,
    private_union,
};
use crate::pipeline::core_ir::CoreVal;
use crate::pipeline::types::DeclineReason;

/// Most members a register has room for of a set no stored form bounds
pub(super) const UNSIZED_ROOM: u32 = 64;

/// The members `x' \in S` assigns, in TLC's order
#[derive(Clone)]
pub(in crate::pipeline::specialize) enum Stream<'a> {
    Walked(Members<'a>),
    /// A lazy `\cap`, `\` or filter tests each member as the walk reaches it, in this order,
    /// after the step has gone on from the member before it
    Tested(Members<'a>, Vec<Test<'a>>),
    /// A lazy union enumerates its two streams without deduplicating their overlap
    Concat(Box<[Stream<'a>; 2]>),
}

/// A member test the walk of a lazy set runs, at the set's expression
#[derive(Clone)]
pub(in crate::pipeline::specialize) struct Test<'a> {
    keep: Rc<Keep<'a>>,
    site: ExprId,
    /// Whether the test may print, write a register or do IO
    effects: bool,
}

/// The members a walk visits, in TLC's order
#[derive(Clone)]
pub(in crate::pipeline::specialize) enum Members<'a> {
    /// Known at compile time, repeats included
    Static(Vec<CanonValue>),
    /// A set known only at run time, whose members a loop visits
    Dynamic(CoreVal),
    /// A set too large to list, whose members nested loops visit
    Apart(SetVal<'a>),
}

/// Why the members `x' \in S` assigns are not known for a lazy S
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LazyDecline {
    /// A test with effects, where TLC lists the whole set first
    Effects,
    /// Only the run knows what some test gives, where TLC lists the whole set first
    RuntimeTest,
    /// The syntax does not tell whether TLC holds the set unbuilt, which repeats members
    MayRepeat,
    /// The same for a `\cap`, `\` or filter of a set that repeats members
    MayRepeatNarrowed,
}

impl fmt::Display for LazyDecline {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Effects => "listing a lazy set whose member test has effects",
            Self::RuntimeTest => "listing a lazy set whose member test only the run decides",
            Self::MayRepeat => {
                "an assignment from a set TLC may hold unbuilt, which it enumerates with repeats"
            }
            Self::MayRepeatNarrowed => {
                "an assignment from a set TLC may or may not keep lazily over a set that repeats \
                 members, which decides whether it enumerates the repeats"
            }
        })
    }
}

impl LazyDecline {
    fn at(self, id: ExprId) -> Halt {
        let why = self.to_string();
        Halt::from(match self {
            Self::Effects => DeclineRule::EffectPlacement.with_detail(why),
            Self::RuntimeTest => DeclineRule::LazyValue.with_detail(why),
            Self::MayRepeat | Self::MayRepeatNarrowed => DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(id),
                why: why.into(),
            },
        })
    }
}

impl<'a> Stream<'a> {
    pub(super) fn listed(ms: Vec<CanonValue>) -> Self {
        Self::Walked(Members::Static(ms))
    }

    /// These members and then `next`'s, without deduplicating their overlap
    pub(super) fn then(self, next: Self, id: Option<ExprId>) -> R<Self> {
        match (self, next) {
            (Self::Walked(Members::Static(mut p)), Self::Walked(Members::Static(q))) => {
                p.extend(q);
                if p.len() > MAX_UNROLL {
                    return too_large("a union", Some(p.len()), id);
                }
                Ok(Self::listed(p))
            }
            (first, second) => Ok(Self::Concat(Box::new([first, second]))),
        }
    }

    /// The members `test` admits too, each after the tests it already has
    fn tested(self, test: &Test<'a>) -> Self {
        match self {
            Self::Walked(ms) => Self::Tested(ms, vec![test.clone()]),
            Self::Tested(ms, mut tests) => {
                tests.push(test.clone());
                Self::Tested(ms, tests)
            }
            Self::Concat(parts) => Self::Concat(Box::new(parts.map(|s| s.tested(test)))),
        }
    }
}

/// What a lazy `\cap`, `\` or filter keeps of the members of the set it enumerates
enum Keep<'a> {
    /// The members of this set
    In(Operand<'a>),
    /// The members outside this set
    Out(Operand<'a>),
    /// The members this bound's predicate holds for
    Pred(&'a Bind, &'a Expr, Env<'a>),
}

/// The set a `\cap` or `\` tests each member against
struct Operand<'a> {
    set: SetVal<'a>,
    /// Whether the syntax tells the order TLC compares a member's own parts in, which decides
    /// the error of a test that fails
    ordered: bool,
}

impl<'a> Spec<'a> {
    /// The members `x' \in e` assigns, in TLC's order
    pub(in crate::pipeline::specialize) fn stream(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Stream<'a>> {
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
                return unsupported(
                    DeclineRule::LazyValue,
                    "enumerating a lazy union after another use of the witness",
                );
            }
            let source = &union.source;
            let before = &union.before;
            // only reuse a pure source. Replaying an effect would run it twice
            if self.effects_of(source.expr, &source.env).any() {
                return unsupported(
                    DeclineRule::EffectPlacement,
                    "enumerating a previously assigned union with effects",
                );
            }
            if let Some(body) = private_union(self.input, source.expr)
                && !self.effects_of(body, &None).any()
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
            return unsupported(
                DeclineRule::LoweringCapacityLimit,
                "an assignment through deeply nested set definitions",
            );
        };
        let env = &source;
        let id = Some(e.id());
        if self.effects_of(e, env).any()
            && let Some(body) = self.evaluated_at_each_use(e)
        {
            return self.unfold(|s| s.stream(body, &None, st));
        }
        // evaluating the call as a canonical set would discard repeated assignments
        if let ExprKind::Call(_, args) = &e.kind
            && !args.is_empty()
            && let Application::Operator(OperatorCall::Global(op, args)) =
                application(self.input, &self.facts.effects, e, Entry::Value)?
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
            let interleaves = class.reduces() == Some(false) && self.effects_of(e, env).any();
            // TLC lists the right operand where the left has no members to list
            if interleaves
                && *op == BuiltinId::Intersect
                && self.form(st, a, env) == SetClass::Lazy(LazyForm::Infinite)
            {
                return unsupported(
                    DeclineRule::EffectPlacement,
                    "a lazy intersection with effects that lists its right operand",
                );
            }
            let keep = if *op == BuiltinId::SetMinus {
                Keep::Out
            } else {
                Keep::In
            };
            let lazily = interleaves || self.narrows_lazily(st, e, a, class, env)?;
            return self.narrowed_stream(e, (class, lazily), env, st, |s| {
                let base = s.stream(a, env, st)?;
                let effects = s.effects_of(b, env).any();
                let form = s.inspected(b, env, st, true);
                let ordered = !form.tests_subsets() || s.computed(st, a, env);
                let set = s.form_val(form, st)?;
                let test = Test {
                    keep: Rc::new(keep(Operand { set, ordered })),
                    site: e.id(),
                    effects,
                };
                Ok((base, test))
            });
        }
        if let ExprKind::SetFilter(b, p) = &e.kind {
            if st.mode == super::super::Mode::Init
                && !self.runs_init(st)
                && !self.effects_of(e, env).any()
                && let Some(rows) = self.product_filter(b, p, env, st)?
            {
                return Ok(Stream::listed(rows));
            }
            let lazily = class.reduces() == Some(false) && self.effects_of(e, env).any()
                || self.narrows_lazily(st, e, &b.set, class, env)?;
            return self.narrowed_stream(e, (class, lazily), env, st, |s| {
                let base = s.stream(&b.set, env, st)?;
                s.binds_tuples(st, std::slice::from_ref(b), env)?;
                let test = Test {
                    keep: Rc::new(Keep::Pred(b, p, env.clone())),
                    site: e.id(),
                    effects: s.effects_under(p, 1, env).any(),
                };
                Ok((base, test))
            });
        }
        if let ExprKind::If(c, yes, no) = &e.kind
            && !self.enumerates_distinct(st, e, env)
        {
            let c = self.truth(c, env, st, "an IF condition")?;
            return match static_bool(&c) {
                Some(taken) => self.stream(if taken { yes } else { no }, env, st),
                None => Err(LazyDecline::MayRepeat.at(e.id())),
            };
        }
        self.whole_stream(e, env, st)
    }

    /// The stream of `e`, a `\cap`, `\` or filter of the class `class` that `parts` splits
    /// into the set it enumerates and its test. Where it narrows `lazily`, or TLC keeps it
    /// unbuilt and some member's test does not give a value, each member is tested in turn
    fn narrowed_stream(
        &mut self,
        e: &'a Expr,
        (class, lazily): (SetClass, bool),
        env: &Env<'a>,
        st: &St<'a>,
        parts: impl FnOnce(&mut Self) -> R<(Stream<'a>, Test<'a>)>,
    ) -> R<Stream<'a>> {
        if lazily {
            let (base, test) = parts(self)?;
            return self.kept_stream(base, test, st);
        }
        if class.reduces() != Some(false) {
            return self.whole_stream(e, env, st);
        }
        match self.attempt(|s| s.whole_stream(e, env, st)) {
            Err(Halt::Decline(whole)) => match self.attempt(parts) {
                Ok((base, test)) => Ok(base.tested(&test)),
                Err(Halt::Decline(_)) => Err(Halt::Decline(whole)),
                Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
            },
            stream => stream,
        }
    }

    /// Runs `f` and keeps nothing of it where it declines, so another way can be tried
    pub(in crate::pipeline::specialize) fn attempt<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let mark = self.mark();
        let (names, levels, entries) = (self.names.len(), self.levels.len(), self.entries);
        let work = (self.budget, self.unrolled);
        self.open();
        let r = f(self);
        match &r {
            Ok(_) | Err(Halt::Fails(_)) => {
                self.keep(mark);
                self.merge_scope();
            }
            Err(Halt::Decline(_) | Halt::Halted(_)) => {
                self.forget(mark);
                self.names.truncate(names);
                self.levels.truncate(levels);
                self.entries = entries;
                (self.budget, self.unrolled) = work;
            }
        }
        r
    }

    /// A conditional can select different kinds of set on each iteration. Distinct
    /// enumeration is sufficient in both arms, even when their classes disagree.
    fn distinct_component(&self, st: &St<'a>, e: &'a Expr, env: &Env<'a>, fuel: u8) -> bool {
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
    ) -> R<Option<Stream<'a>>> {
        if !self.form(st, inner, env).lists_canonically() || self.effects_of(inner, env).any() {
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
        Ok(Some(Stream::listed(out)))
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
    ) -> R<Stream<'a>> {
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
            (Some(false), Some(true)) => true,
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
        let (first, second) = if swapped { (y, x) } else { (x, y) };
        first.then(second, id)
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
            Some(true) | None => Err(LazyDecline::MayRepeatNarrowed.at(e.id())),
        }
    }

    /// The members of `base` that pass `test`, in `base`'s order, repeats included. They are
    /// listed here only where every test has its answer now, with nothing left to run
    fn kept_stream(&mut self, base: Stream<'a>, test: Test<'a>, st: &St<'a>) -> R<Stream<'a>> {
        if let Stream::Walked(Members::Static(ms)) = &base
            && !test.effects
        {
            let kept = self.try_fold(|s| {
                let mut kept = Vec::with_capacity(ms.len());
                for m in ms {
                    match static_bool(&s.keeps(CoreVal::Static(m.clone()), &test, st)?) {
                        Some(true) => kept.push(m.clone()),
                        Some(false) => {}
                        None => return Ok(None),
                    }
                }
                Ok(s.b.top_stmts().is_empty().then_some(kept))
            });
            match kept {
                Ok(Some(kept)) => return Ok(Stream::listed(kept)),
                Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
                Err(h @ Halt::Halted(_)) => return Err(h),
            }
        }
        Ok(base.tested(&test))
    }

    /// Whether `test` keeps the member `x`, its error raised as TLC raises it while it
    /// enumerates the set rather than as it reports a membership test
    pub(in crate::pipeline::specialize) fn keeps(
        &mut self,
        x: CoreVal,
        test: &Test<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let id = Some(test.site);
        let mut inside = |operand: &Operand<'a>| {
            self.order_free(operand.ordered, id, |s| {
                s.member(x.clone(), &operand.set, FuncKind::Unknown, st, id)
            })
        };
        match &*test.keep {
            Keep::In(operand) => inside(operand),
            Keep::Out(operand) => {
                let v = inside(operand)?;
                Ok(self.not(v))
            }
            Keep::Pred(b, p, env) => {
                let benv = self.bind_members(std::slice::from_ref(*b), vec![x], env, id)?;
                self.truth(p, &benv, st, "a set filter's predicate")
            }
        }
    }

    /// Runs the tests TLC runs to list `stream` whole, up to the first that fails. Declines
    /// where the run alone knows what a test gives
    pub(super) fn exhaust(&mut self, stream: &Stream<'a>, st: &St<'a>, at: ExprId) -> R<()> {
        match stream {
            Stream::Walked(Members::Static(_) | Members::Apart(_)) => Ok(()),
            Stream::Concat(parts) => parts.iter().try_for_each(|s| self.exhaust(s, st, at)),
            Stream::Tested(_, tests) if tests.iter().any(|test| test.effects) => {
                Err(LazyDecline::Effects.at(at))
            }
            Stream::Tested(Members::Static(ms), tests) => {
                for m in ms {
                    for test in tests {
                        let kept = self.keeps(CoreVal::Static(m.clone()), test, st)?;
                        match static_bool(&kept) {
                            Some(true) => {}
                            Some(false) => break,
                            None => return Err(LazyDecline::RuntimeTest.at(at)),
                        }
                    }
                }
                Ok(())
            }
            Stream::Walked(Members::Dynamic(_))
            | Stream::Tested(Members::Dynamic(_) | Members::Apart(_), _) => {
                Err(LazyDecline::RuntimeTest.at(at))
            }
        }
    }

    /// The members of the set `e` evaluates to, in the order TLC enumerates a normalized set
    fn whole_stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Stream<'a>> {
        let id = Some(e.id());
        // a set taken out of another value, such as a field or a chosen member, is walked as
        // its operation left it, a lazy union's repeats included
        if self.form(st, e, env) != SetClass::Lazy(LazyForm::Infinite)
            && !self.enumerates_distinct(st, e, env)
        {
            return Err(LazyDecline::MayRepeat.at(e.id()));
        }
        let list = |s: &mut Self| {
            let v = s.value_by(e, env, st, Demand::Assignment)?;
            match s.enumerable(v, id)? {
                CoreVal::Static(c) => {
                    let ms = s.set_members(&c, id)?;
                    Ok(Stream::listed(ms.to_vec()))
                }
                v @ CoreVal::Dynamic(..) => Ok(Stream::Walked(Members::Dynamic(v))),
            }
        };
        self.listed_or_walked(st, e, env, list, |set| Stream::Walked(Members::Apart(set)))
    }

    /// The constant definition a walk of `e` reaches through the wrappers
    /// [`unwrap_set`](crate::pipeline::analysis::unwrap_set) follows, where its value may
    /// enumerate repeats and some use may build it. TLC computes such a definition once and
    /// shares its value, so a use that builds it in place makes every later walk meet each
    /// member once, which the compiled walk cannot follow. A LET definition is computed again
    /// at each use, so no use builds another's value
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
                Some((Bound::Held(_) | Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    Ok(None)
                }
            };
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
        {
            let def = &self.input.program.ops[*op];
            if def.startup == Startup::Value
                && !self.facts.shared.only_enumerated(*op)
                && !self.enumerates_distinct(st, e, env)
            {
                return Ok(Some(*op));
            }
            if def.params.is_empty() && !def.rec_fn {
                return self.shared_repeats(st, &def.body, &None, next);
            }
        }
        Ok(None)
    }
}
