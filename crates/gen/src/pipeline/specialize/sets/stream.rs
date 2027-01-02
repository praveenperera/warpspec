//! The members of a set expression in the order TLC lists them, repeats kept where it keeps them

use std::fmt;

use warpspec_sema::evaluation::{Entry, Startup};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, OpId};
use warpspec_value::canon::{CanonValue, ops};

use super::super::env::{Bound, Callable, Env, lookup};
use super::super::undo::Trial;
use super::super::value::Demand;
use super::super::{
    AssignedFrom, Halt, MAX_UNROLL, Mode, R, Repeating, Spec, St, static_bool, too_large,
    unsupported,
};
use super::binds::TupleWidth;
use super::each::{Product, RowBody, Rows};
use super::{SetVal, member_frames};
use crate::pipeline::DeclineRule;
use crate::pipeline::admission::Decline;
use crate::pipeline::analysis::{
    Application, FuncKind, LazyForm, OperatorCall, SetClass, ShapeFrames, application,
    private_union,
};
use crate::pipeline::core_ir::{Collect, CoreVal, Domain, FaultSite, SiteCause};
use crate::pipeline::types::{DeclineReason, Sort, TrapReason};

/// Most members a register has room for of a set no stored form bounds
pub(super) const UNSIZED_ROOM: u32 = 64;

/// The members `x' \in S` assigns, in TLC's order
pub(in crate::pipeline::specialize) enum Stream<'a> {
    /// Known at compile time, repeats included
    Static(Vec<CanonValue>),
    /// A set or range known only at run time, whose members a loop visits in TLC's order
    Walked(Domain),
    /// A product too large to list, each member built as it is reached
    Product(Product),
    /// A lazy union enumerates its two streams without deduplicating their overlap
    Concat(Box<[Stream<'a>; 2]>),
    /// The members of a lazy set that pass its test. TLC tests each member as it reaches it,
    /// once the members before it are states, so the test runs in the member's own path
    Tested(Box<Stream<'a>>, MemberTest<'a>),
}

/// The test a lazy `\cap`, `\` or filter at `at` puts to each member it enumerates
pub(in crate::pipeline::specialize) struct MemberTest<'a> {
    keep: Keep<'a>,
    at: ExprId,
}

/// Why the members `x' \in S` assigns are not known for a lazy S
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LazyDecline {
    /// A test with effects, which TLC runs again for each enumeration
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
            Self::Effects => "a filter with effects TLC runs as it enumerates a lazy set",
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
                why,
            },
        })
    }
}

/// A set to walk, with the state its expression reads
#[derive(Clone)]
pub(in crate::pipeline::specialize) struct Walked<'a> {
    pub expr: &'a Expr,
    pub env: Env<'a>,
    pub st: St<'a>,
}

impl<'a> Walked<'a> {
    pub fn new(expr: &'a Expr, env: &Env<'a>, st: &St<'a>) -> Self {
        Walked {
            expr,
            env: env.clone(),
            st: st.clone(),
        }
    }

    /// The part `expr` of this set's expression
    pub fn part(&self, expr: &'a Expr) -> Self {
        Self::new(expr, &self.env, &self.st)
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

/// What holds the one set TLC computed for all its uses
#[derive(Clone, Copy)]
enum Shared {
    Definition(OpId),
    Argument(ExprId),
}

impl Shared {
    /// Why a walk `at` the set may or may not meet its repeats
    fn declined(self, at: ExprId) -> DeclineReason {
        match self {
            Self::Definition(op) => DeclineReason::IdentitySensitive {
                op: Some(op),
                expr: Some(at),
                why: "walking a constant definition whose set may repeat members: TLC shares \
                      the value and meets each repeat only until some operation builds it in \
                      place"
                    .into(),
            },
            Self::Argument(argument) => DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(argument),
                why: "walking an argument whose set may repeat members after another use of it, \
                      which may have built the one value TLC shares"
                    .into(),
            },
        }
    }
}

/// The set a `\cap` or `\` tests each member against
struct Operand<'a> {
    set: SetVal<'a>,
    /// Whether the syntax tells the order TLC compares a member's own parts in, which decides
    /// the error of a test that fails
    ordered: bool,
}

/// The tests a member has to pass, those of the innermost set first
pub(in crate::pipeline::specialize) struct Tests<'t, 'a> {
    pub test: &'t MemberTest<'a>,
    pub then: Option<&'t Tests<'t, 'a>>,
}

impl<'a> Spec<'a> {
    /// The members `x' \in e` assigns, in TLC's order
    pub(in crate::pipeline::specialize) fn stream(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Stream<'a>> {
        let set = self.walked_set(&Walked::new(e, env, st))?;
        let (e, env, st) = (set.expr, &set.env, &set.st);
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
        // an arm's repeats can be listed only where the condition is known
        if let ExprKind::If(c, a, b) = &e.kind
            && !self.enumerates_distinct(st, e, env)
        {
            let c = self.truth(c, env, st, "an IF condition")?;
            if let Some(holds) = static_bool(&c) {
                return self.stream(if holds { a } else { b }, env, st);
            }
        }
        if let ExprKind::Product(factors) = &e.kind
            && !self.enumerates_distinct(st, e, env)
            && let Some(rows) = self.repeated_rows(factors, env, st, id)?
        {
            return Ok(Stream::Static(rows));
        }
        let class = self.walk_class(st, e, env);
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
            let keep = if *op == BuiltinId::SetMinus {
                Keep::Out
            } else {
                Keep::In
            };
            let lazily = self.narrows_lazily(st, e, a, class, env)?;
            return self.narrowed_stream(e, (class, lazily), env, st, |s| {
                let base = s.stream(a, env, st)?;
                let form = s.inspected(b, env, st);
                let ordered = !form.tests_subsets() || s.computed(st, a, env);
                let set = s.form_val(form, st)?;
                Ok((
                    base,
                    s.member_test(keep(Operand { set, ordered }), b, e.id())?,
                ))
            });
        }
        if let ExprKind::SetFilter(b, p) = &e.kind {
            if st.mode == Mode::Init
                && !self.facts.effects.at(e.id()).any()
                && let Some(rows) = self.product_filter(b, p, env, st)?
            {
                return Ok(Stream::Static(rows));
            }
            // TLC lists the subsets of a set in their order, and a filter keeps it
            if let Some(subsets) = self.narrowed_power((b, p), env, st)? {
                return Ok(Stream::Static(self.set_members(&subsets, id)?.to_vec()));
            }
            let lazily = self.narrows_lazily(st, e, &b.set, class, env)?;
            return self.narrowed_stream(e, (class, lazily), env, st, |s| {
                let base = s.stream(&b.set, env, st)?;
                s.binds_tuples(st, std::slice::from_ref(b), env)?;
                Ok((
                    base,
                    s.member_test(Keep::Pred(b, p, env.clone()), p, e.id())?,
                ))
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
        parts: impl FnOnce(&mut Self) -> R<(Stream<'a>, MemberTest<'a>)>,
    ) -> R<Stream<'a>> {
        if lazily {
            let (base, test) = parts(self)?;
            return self.kept_stream(base, test, st);
        }
        if class.reduces() != Some(false) {
            let whole = self.attempt(|s| s.whole_stream(e, env, st));
            let (Err(Halt::Decline(whole)), Some(true)) = (&whole, class.reduces()) else {
                return whole;
            };
            // TLC tests every member before it uses one
            return match self.attempt(|s| {
                let stream = tested(parts(s)?);
                let listed = s.count_kept(&stream, st, Some(e.id()))?;
                Ok(listed.map(|_| stream))
            }) {
                Ok(Some(stream)) => Ok(stream),
                Ok(None) | Err(Halt::Decline(_)) => Err(Halt::Decline(whole.clone())),
                Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
            };
        }
        let first = self.b.sites().len();
        let mut listed = false;
        let whole = self.attempt(|s| {
            let stream = s.whole_stream(e, env, st)?;
            // a test that may fail does so only once the walk reaches its member, and a set held in
            // the arena would be built again for each successor
            if s.b.sites()[first..].iter().any(stops_for_order) || held_whole(&stream) {
                listed = true;
                return Err(LazyDecline::RuntimeTest.at(e.id()));
            }
            Ok(stream)
        });
        match whole {
            // Init knows what each test gives, so only one that fails leaves its members unlisted
            Err(Halt::Decline(whole))
                if !listed && st.mode == super::super::Mode::Init && !loses_order(&whole) =>
            {
                Err(Halt::Decline(whole))
            }
            Err(Halt::Decline(whole)) => match self.attempt(|s| parts(s).map(tested)) {
                Ok(stream) => Ok(stream),
                // a set listed whole still answers where no test fails
                Err(Halt::Decline(_)) if listed => self.whole_stream(e, env, st),
                Err(Halt::Decline(_)) => Err(Halt::Decline(whole)),
                Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
            },
            stream => stream,
        }
    }

    /// The test `keep` at `at` puts to each member, by running `tested`. TLC runs a test with
    /// effects again for each enumeration
    fn member_test(&self, keep: Keep<'a>, tested: &Expr, at: ExprId) -> R<MemberTest<'a>> {
        if self.facts.effects.at(tested.id()).any() {
            return Err(LazyDecline::Effects.at(at));
        }
        Ok(MemberTest { keep, at })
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

    /// The set TLC walks for `set`: the one a definition, an argument or a variable the path
    /// assigned stands for. Declines where TLC may have built it in place, which ends its
    /// repeats
    pub(in crate::pipeline::specialize) fn walked_set(
        &mut self,
        set: &Walked<'a>,
    ) -> R<Walked<'a>> {
        let mut set = set.clone();
        loop {
            self.charge(1)?;
            let Walked { expr, env, st } = &set;
            if let Some(v) = self.target(expr, env, st)?
                && let Some(Some(x)) = st.primed.get(v.index())
                && let Some(from) = x.facts.repeats.clone()
            {
                set = self.assigned_set(&from, st.mode, expr.id())?;
                continue;
            }
            if let Some(shared) = self.shared_repeats(st, expr, env, 32)? {
                return Err(Halt::from(shared.declined(expr.id())));
            }
            let Some((expr, env)) = self.unwrap_set_tracked(st, expr, env) else {
                return unsupported(
                    DeclineRule::LoweringCapacityLimit,
                    "an assignment through deeply nested set definitions",
                );
            };
            return Ok(Walked::new(expr, &env, st));
        }
    }

    /// The set a path assigned, as it was written
    fn assigned_set(&self, from: &Repeating<'a>, mode: Mode, id: ExprId) -> R<Walked<'a>> {
        if from.built.get() || self.loops > from.loops {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(id),
                why: "walking an assigned set that may repeat members after another use of it, \
                      which may have built it in place"
                    .into(),
            }));
        }
        let AssignedFrom {
            value: source,
            before,
        } = &from.source;
        // only reuse a pure source. Replaying an effect would run it twice
        if self.facts.effects.at(source.expr.id()).any() {
            return unsupported(
                DeclineRule::EffectPlacement,
                "enumerating a previously assigned union with effects",
            );
        }
        // a successor that holds the definition's value has it built, a witness does not
        if mode == Mode::Witness
            && let Some(body) = private_union(self.input, source.expr)
            && !self.facts.effects.at(body.id()).any()
        {
            return Ok(Walked::new(body, &None, before));
        }
        Ok(Walked::new(source.expr, &source.env, before))
    }

    /// The tuples of a product with a factor that repeats members, repeats included, where
    /// every factor's members are known. TLC walks each factor as it lists itself
    fn repeated_rows(
        &mut self,
        factors: &'a [Expr],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Option<Vec<CanonValue>>> {
        if factors.iter().any(|x| self.facts.effects.at(x.id()).any()) {
            return Ok(None);
        }
        let lists = self.probe(|s| {
            let mut lists = Vec::with_capacity(factors.len());
            for x in factors {
                match s.stream(x, env, st) {
                    Ok(Stream::Static(members)) => lists.push(members),
                    Ok(
                        Stream::Walked(_)
                        | Stream::Product(_)
                        | Stream::Concat(_)
                        | Stream::Tested(..),
                    )
                    | Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(Trial::Proof(None)),
                    Err(h @ Halt::Halted(_)) => return Err(h),
                }
            }
            Ok(Trial::Kept(Some(lists)))
        })?;
        let Some(lists) = lists else {
            return Ok(None);
        };
        let factors = lists.iter().map(Vec::as_slice).collect();
        let Ok(rows) = ops::product_rows(factors, MAX_UNROLL, "a product of sets") else {
            return too_large("a product of sets", None, id);
        };
        let rows = rows.map(|row| self.tree.seq(row));
        Ok(rows.collect::<Result<_, _>>().ok())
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
    ) -> R<Option<Stream<'a>>> {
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
            self.walk_class(st, a, env).reduces(),
            self.walk_class(st, b, env).reduces(),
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
                if p.len() > self.max_listed() {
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
            Some(true) | None => Err(LazyDecline::MayRepeatNarrowed.at(e.id())),
        }
    }

    /// The members of `base` that pass `test`, in `base`'s order, repeats included. They are
    /// listed here only where every test has its answer now, with nothing left to run
    fn kept_stream(
        &mut self,
        base: Stream<'a>,
        test: MemberTest<'a>,
        st: &St<'a>,
    ) -> R<Stream<'a>> {
        if let Stream::Static(ms) = &base
            && ms.len() > MAX_UNROLL
        {
            let keeps = |s: &mut Self, row: Vec<CoreVal>| {
                let [x] = <[CoreVal; 1]>::try_from(row).or_else(|_| {
                    unsupported(DeclineRule::OperandSort, "a member of several parts")
                })?;
                s.keeps(x, &test, st)
            };
            let of = RowBody {
                kind: Collect::Filter,
                value: &keeps,
            };
            // TLC tests each member as it reaches it, so where one fails the walk has to
            if let Rows::Known {
                kept,
                failing: None,
            } = self.listed_rows(&of, ms)?
            {
                return Ok(Stream::Static(kept));
            }
        } else if let Stream::Static(ms) = &base {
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
                Ok(Some(kept)) => return Ok(Stream::Static(kept)),
                Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
                Err(h @ Halt::Halted(_)) => return Err(h),
            }
        }
        Ok(tested((base, test)))
    }

    /// Whether `test` keeps the member `x`, its error raised as TLC raises it while it
    /// enumerates the set rather than as it reports a membership test
    pub(in crate::pipeline::specialize) fn keeps(
        &mut self,
        x: CoreVal,
        test: &MemberTest<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let id = Some(test.at);
        let mut inside = |operand: &Operand<'a>| {
            self.order_free(operand.ordered, id, |s| {
                s.member(x.clone(), &operand.set, FuncKind::Unknown, st, id)
            })
        };
        match &test.keep {
            Keep::In(operand) => inside(operand),
            Keep::Out(operand) => {
                let v = inside(operand)?;
                Ok(self.not(v))
            }
            Keep::Pred(b, p, env) => {
                let benv = self.bind_loop(
                    std::slice::from_ref(*b),
                    vec![x],
                    TupleWidth::Exact,
                    env,
                    id,
                )?;
                self.truth(p, &benv, st, "a set filter's predicate")
            }
        }
    }

    /// Runs the tests TLC runs to list `stream` whole, up to the first that fails. Declines
    /// where the run alone knows what a test gives
    pub(super) fn exhaust(
        &mut self,
        stream: &Stream<'a>,
        tests: Option<&Tests<'_, 'a>>,
        st: &St<'a>,
        at: ExprId,
    ) -> R<()> {
        match stream {
            Stream::Tested(base, test) => {
                self.exhaust(base, Some(&Tests { test, then: tests }), st, at)
            }
            Stream::Concat(parts) => parts
                .iter()
                .try_for_each(|s| self.exhaust(s, tests, st, at)),
            Stream::Static(ms) => {
                for m in ms {
                    let mut left = tests;
                    while let Some(Tests { test, then }) = left {
                        let kept = self.keeps(CoreVal::Static(m.clone()), test, st)?;
                        left = match static_bool(&kept) {
                            Some(true) => *then,
                            Some(false) => None,
                            None => return Err(LazyDecline::RuntimeTest.at(at)),
                        };
                    }
                }
                Ok(())
            }
            Stream::Walked(_) | Stream::Product(_) => Err(LazyDecline::RuntimeTest.at(at)),
        }
    }

    /// The members of the set `e` evaluates to, in the order TLC enumerates a normalized set
    fn whole_stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream<'a>> {
        let id = Some(e.id());
        // a set taken out of another value, such as a field or a chosen member, is walked as
        // its operation left it, a lazy union's repeats included
        if self.form(st, e, env) != SetClass::Lazy(LazyForm::Infinite)
            && !self.enumerates_distinct(st, e, env)
        {
            return Err(LazyDecline::MayRepeat.at(e.id()));
        }
        if let Some(product) = self.known_product(e, env, st)? {
            return Ok(Stream::Product(product));
        }
        if let ExprKind::Builtin(BuiltinId::Range, args) = &e.kind
            && let [lo, hi] = args.as_slice()
            && !matches!((&lo.kind, &hi.kind), (ExprKind::Lit(_), ExprKind::Lit(_)))
        {
            let (lo, hi) = (self.value(lo, env, st)?, self.value(hi, env, st)?);
            let domain = self.walked_interval(lo, hi, id)?;
            return match domain {
                Domain::Set(CoreVal::Static(c)) => {
                    Ok(Stream::Static(self.set_members(&c, id)?.to_vec()))
                }
                domain @ (Domain::Set(_) | Domain::Interval { .. }) => Ok(Stream::Walked(domain)),
            };
        }
        let v = self.value_by(e, env, st, Demand::Assignment)?;
        match self.enumerable(v, id)? {
            CoreVal::Static(c) => {
                let ms = self.set_members(&c, id)?;
                Ok(Stream::Static(ms.to_vec()))
            }
            v @ CoreVal::Dynamic(..) => Ok(Stream::Walked(Domain::Set(v))),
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

    /// The constant definition or used argument a walk of `e` reaches through the wrappers
    /// [`unwrap_set`](crate::pipeline::analysis::unwrap_set) follows, where its value may
    /// enumerate repeats. TLC computes such a value once and shares it, and any use that
    /// converts it in place (`Cardinality`, an equality, a fingerprint, a listing elsewhere in
    /// the spec) makes every later walk meet each member once, which the compiled walk cannot
    /// follow; a LET definition is computed again at each use, so no use builds another's value
    fn shared_repeats(
        &mut self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> R<Option<Shared>> {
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
                Some((Bound::Lazy(arg), _)) => {
                    let inner = self.shared_repeats(st, arg.expr, &arg.env, next)?;
                    if inner.is_some() || !arg.used_before(self.loops) {
                        return Ok(inner);
                    }
                    let once = self.meets_once(st, arg.expr, &arg.env, next)?;
                    Ok((!once).then(|| Shared::Argument(arg.expr.id())))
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
                return Ok((!once).then_some(Shared::Definition(*op)));
            }
            if def.params.is_empty() && !def.rec_fn {
                return self.shared_repeats(st, &def.body, &None, next);
            }
        }
        Ok(None)
    }
}

/// The members of `base` that pass `test`, tested as each is reached
fn tested<'a>((base, test): (Stream<'a>, MemberTest<'a>)) -> Stream<'a> {
    Stream::Tested(Box::new(base), test)
}

/// Whether `stream` walks a set the run first builds in the arena
fn held_whole(stream: &Stream<'_>) -> bool {
    matches!(
        stream,
        Stream::Walked(Domain::Set(CoreVal::Dynamic(_, Sort::Dynamic)))
    )
}

/// Whether `site` stops the run because TLC may meet another member first
fn stops_for_order(site: &FaultSite) -> bool {
    matches!(site.cause, SiteCause::Trap { reason, .. } if reason == TrapReason::SetOrder)
}

/// Whether `whole` declines because TLC may raise another member's error first
fn loses_order(whole: &Decline) -> bool {
    matches!(
        whole.clone().into_reason(),
        DeclineReason::IdentitySensitive { .. }
    )
}
