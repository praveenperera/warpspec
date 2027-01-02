//! Sets where TLC does not simply list them: the domains of bounds and the iteration over
//! them, the stream `x' \in S` assigns from, and membership in a set TLC tests by its
//! definition
//!
//! - Every bound's domain is evaluated once, in source order (a bound that shares the set
//!   before it reuses it), and checked to be enumerable before the next is evaluated, as TLC's
//!   `ContextEnumerator` does; its contexts run with the first bound varying fastest, and a
//!   tuple bound is destructured only when its context is reached.
//! - `x' \in S` assigns the members of S in the order TLC's `elements()` gives them, as the
//!   syntax says TLC holds S ([`SetClass`]): a set TLC reduces enumerates normalized; a lazy
//!   union puts its reducible side first (repeats included) or keeps written order; a lazy
//!   `\cap`, `\` or filter enumerates the set it narrows, repeats included, keeping the members
//!   its test admits; a quantifier ranges over the normalized set
//! - TLC tests a member of a lazy set as it reaches it, once the members before it are states.
//!   Where some test fails or needs the run, the stream carries the test
//!   ([`Stream::Tested`]) and each member's own path runs it
//! - Membership in `Nat`, `Int`, an interval, `SUBSET`, a function set, a record set or a
//!   filter evaluates the set's parts once, eagerly, and then tests the member against them,
//!   so a range or a field set with effects runs once. A record set walks the candidate's
//!   fields beside its own in their names' rank order ([`RankedFields::lockstep`]), and a lazy
//!   union tests its operands in written order; a filter over a set TLC reduces is computed
//!   whole first, one over any other set tests the member alone

#![deny(clippy::wildcard_enum_match_arm)]

mod arms;
mod binds;
mod chosen;
mod filter;
mod masks;
mod members;
mod stream;
mod structure;
mod walk;

use crate::pipeline::DeclineRule;
use filter::union;
use stream::UNSIZED_ROOM;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, LetGroup, LocalSlot};
use warpspec_value::canon::{CanonValue, Node, RankedFields, Reader, ops};

use super::builtin::holds_set;
use super::env::{
    Bound, Callable, Env, LazyArgument, Scoped, Source, let_frame_untracked, lookup,
    push_untracked, push_untracked_from, track_env,
};
use super::value::{comparable, contains_model};
use super::varying::varies;
use super::{Halt, MAX_UNROLL, R, Raising, Spec, St, sorts, static_bool, too_large, unsupported};
use crate::pipeline::analysis::{
    ExceptUpdate, FuncKind, Held, Origin, SetClass, SetForm, Shape, ShapeFrames, ShapeId, computed,
    enumerates_distinct, func_kind, func_kind_at, inspect_set, member_func_kind, set_form,
    unwrap_set,
};
use crate::pipeline::core_ir::{
    Collect, CoreExpr, CoreVal, Domain, End, SetExpr, SetSource, Sort, stmts_need_runtime,
};
use crate::pipeline::types::DeclineReason;

pub(super) use binds::TupleWidth;
pub(super) use stream::{Members, Stream, Test};
pub(super) use structure::ranked_fields;

/// The frames a membership shape's sets are specialized in: a LET definition of no arguments
/// and an argument passed unevaluated are aliases the shape follows; a value is not
impl<'a> ShapeFrames<'a> for Env<'a> {
    fn global() -> Self {
        None
    }

    fn let_group(&self, g: &'a LetGroup) -> Self {
        let_frame_untracked(g, self)
    }

    fn arguments(&self, args: &'a [Expr], caller: &Self) -> Self {
        let args = args
            .iter()
            .map(|a| Bound::Lazy(LazyArgument::new(a, caller, 0)));
        push_untracked(self, args.collect())
    }

    // a name past the slots of its frame stands for nothing known but where it is from
    fn members(&self, b: &'a Bind, at: &Self) -> Self {
        push_untracked_from(
            self,
            Vec::new(),
            Source::MemberOf(Scoped {
                expr: &b.set,
                env: at.clone(),
            }),
        )
    }

    fn values(&self) -> Self {
        push_untracked(self, Vec::new())
    }

    fn updated(&self, update: ExceptUpdate<'a>) -> Self {
        push_untracked_from(self, Vec::new(), Source::PartOf(update, self.clone()))
    }

    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)> {
        match lookup(self, slot)? {
            (Bound::Lazy(scoped), _) => Some((scoped.expr, scoped.env)),
            (Bound::Let(def), at) => {
                (def.params.is_empty() && !def.recursive).then_some((&def.body, at))
            }
            (Bound::Op(_) | Bound::Val(_), _) => None,
        }
    }

    fn evaluates_per_use(&self, slot: LocalSlot) -> bool {
        matches!(lookup(self, slot), Some((Bound::Let(_), Some(frame))) if frame.evaluates_per_use())
    }

    fn local(&self, slot: LocalSlot) -> warpspec_sema::alias::Local<'a, Self> {
        use warpspec_sema::alias::Local;
        match lookup(self, slot) {
            Some((Bound::Lazy(scoped), _)) => Local::Alias(scoped.expr, scoped.env),
            Some((Bound::Let(def), at)) => Local::Let(def, at),
            Some((Bound::Op(Callable::Global(op)), _)) => Local::Global(op),
            Some((Bound::Op(Callable::Let(def, at)), _)) => Local::Let(def, at),
            Some((Bound::Op(Callable::Lambda(..)) | Bound::Val(_), _)) | None => Local::Value,
        }
    }

    fn func_kind(&self, slot: LocalSlot) -> Option<FuncKind> {
        match lookup(self, slot)? {
            (Bound::Val(v), _) => (v.func != FuncKind::Unknown).then_some(v.func),
            (Bound::Lazy(_) | Bound::Let(_) | Bound::Op(_), _) => None,
        }
    }

    fn graph_origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        if let Some((Bound::Val(v), _)) = lookup(self, slot)
            && functionless(&sorts::of(&v.value))
        {
            return Origin::Functionless;
        }
        self.origin(slot)
    }
    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        let mut at = self;
        for _ in 0..slot.depth {
            let Some(f) = at else { return Origin::Unknown };
            at = &f.next;
        }
        let Some(frame) = at else {
            return Origin::Unknown;
        };
        let held = match frame.slots.get(slot.idx as usize) {
            Some(Bound::Val(v)) => Some(sorts::of(&v.value)),
            Some(Bound::Lazy(_) | Bound::Op(_) | Bound::Let(_)) | None => None,
        };
        match (&frame.from, held) {
            // even a set-free value selected by EXCEPT can have a form-sensitive domain
            (Source::PartOf(update, outer), _) => Origin::PartOf(*update, outer.clone()),
            (_, Some(s)) if !holds_set(&s) => match functionless(&s) {
                true => Origin::Functionless,
                false => Origin::Settled,
            },
            (Source::Startup, _) => Origin::Settled,
            (Source::MemberOf(scoped), _) => Origin::MemberOf(scoped.expr, scoped.env.clone()),
            (Source::Unknown, _) => Origin::Unknown,
        }
    }
}

fn functionless(s: &Sort) -> bool {
    match s {
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => true,
        Sort::Set(e) => functionless(e),
        Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. }
        | Sort::Dynamic => false,
    }
}

/// The frames the names of `binds` open around `env`, with no values in them
pub(super) fn member_frames<'a>(binds: &'a [Bind], env: &Env<'a>) -> Env<'a> {
    (binds.iter()).fold(env.clone(), |inner, b| inner.members(b, env))
}

/// A set as membership tests it, its parts evaluated
#[derive(Clone)]
pub(super) enum SetVal<'a> {
    Value(CoreVal),
    /// A set TLC may hold lazily without a syntactic structure this pass decomposes: testing
    /// any member against it declines or traps instead of guessing canonical membership
    Opaque,
    /// A set TLC may test in another order, or compute where this tests it by its parts
    Doubtful(Box<SetVal<'a>>),
    /// A set an earlier operation may have listed, where an error in its test stops the run
    Unsettled(Box<SetVal<'a>>),
    Listed(Vec<CoreVal>),
    Nat,
    Int,
    Strings,
    Interval(CoreVal, CoreVal),
    Sequences(Box<SetVal<'a>>),
    Subset(Box<SetVal<'a>>),
    FuncSet(Box<SetVal<'a>>, Box<SetVal<'a>>),
    /// `[a : S, b : T, ...]`, its field sets in their names' rank order
    RecordSet(SetVals<'a>),
    /// A union TLC keeps lazily, which tests its operands in written order
    Union(Vec<SetVal<'a>>),
    /// A lazy intersection, testing operands left to right
    Intersect(Box<SetVal<'a>>, Box<SetVal<'a>>),
    /// A lazy difference, testing left then rejecting right
    Difference(Box<SetVal<'a>>, Box<SetVal<'a>>),
    Product(Vec<SetVal<'a>>),
    /// `{x \in base : pred}` over a proven lazy base, tested one member at a time
    Filter {
        base: Box<SetVal<'a>>,
        pred: &'a Expr,
        env: Env<'a>,
    },
    /// A fresh composite set whose inner module and assert errors wrap as core evaluation errors
    Sourced(Box<SetVal<'a>>),
}

/// The field sets of a record set in their names' rank order
type SetVals<'a> = RankedFields<SetVal<'a>>;

impl<'a> Spec<'a> {
    /// `v` as a domain TLC can enumerate, its error for one it cannot
    pub(super) fn enumerable(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => {
                self.set_members(c, id)?;
                Ok(v)
            }
            CoreVal::Dynamic(_, Sort::Set(_)) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) => unsupported(
                DeclineRule::VaryingShape,
                "a bound whose domain's shape varies across states",
            ),
            CoreVal::Dynamic(
                _,
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Record(_)
                | Sort::Function { .. },
            ) => self.fail(
                FaultCause::EvalError,
                "TLC encountered a non-enumerable quantifier bound".into(),
                id,
            ),
        }
    }

    pub(super) fn set_members<'v>(
        &mut self,
        set: &'v CanonValue,
        id: Option<ExprId>,
    ) -> R<&'v [CanonValue]> {
        self.op(ops::set_members(&Reader, set, "enumeration"), id)
    }

    // how TLC holds a set

    /// How TLC holds the set `e` evaluates to
    pub(super) fn form(&self, st: &St<'a>, e: &'a Expr, env: &Env<'a>) -> SetClass {
        set_form(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// Whether TLC lists the set `e` evaluates to, and every set inside it, canonically
    pub(super) fn computed(&self, st: &St<'a>, e: &'a Expr, env: &Env<'a>) -> bool {
        computed(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// How TLC represents the function `e` evaluates to
    pub(super) fn func_kind(&self, st: &St<'a>, e: &'a Expr, env: &Env<'a>) -> FuncKind {
        func_kind(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// How TLC represents the function reached at `depth` before this update
    pub(super) fn func_kind_at(
        &self,
        st: &St<'a>,
        update: ExceptUpdate<'a>,
        env: &Env<'a>,
        depth: usize,
    ) -> FuncKind {
        func_kind_at(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            update,
            env,
            depth,
        )
    }

    /// How TLC represents every function member of the set `e`
    pub(super) fn member_func_kind(&self, st: &St<'a>, e: &'a Expr, env: &Env<'a>) -> FuncKind {
        member_func_kind(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// Whether enumerating `e` yields each member once without repeats
    pub(super) fn enumerates_distinct(&self, st: &St<'a>, e: &'a Expr, env: &Env<'a>) -> bool {
        enumerates_distinct(
            self.input,
            self.form_scope(st),
            &self.facts.effects,
            self.active_frozen(),
            e,
            env,
        )
    }

    /// Unwraps transparent definitions around `e` for streaming enumeration, registering any
    /// untracked frames created along the way
    pub(super) fn unwrap_set_tracked(
        &mut self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
    ) -> Option<(&'a Expr, Env<'a>)> {
        let (expr, env) = unwrap_set(self.input, self.form_scope(st), &self.facts.effects, e, env)?;
        track_env(&mut self.frames, &env);
        Some((expr, env))
    }

    /// Whether TLC lists the evaluated value `v` of `e`, and every set inside it, canonically.
    /// A static empty set whose expression is proven TLC-reducible (`SetEnumValue` or
    /// `IntervalValue`) has zero members, so it is listed and contains no unlisted inner sets
    pub(super) fn computed_val(
        &self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        v: &CoreVal,
    ) -> bool {
        self.computed(st, e, env)
            || (matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()))
                && self.form(st, e, env).reduces() == Some(true))
    }

    /// Runs `f`, which walks a set in canonical order. Where TLC is not `known` to walk it in
    /// that order, an error in the walk stops the run: TLC may meet another first, or none
    pub(super) fn order_free<T>(
        &mut self,
        known: bool,
        id: Option<ExprId>,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        if known {
            return f(self);
        }
        self.open();
        let r = self.raising(Raising::Unordered, f);
        let stmts = self.close();
        let v = r?;
        if stmts_need_runtime(&stmts) {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a runtime call in a walk of a set whose order the syntax does not tell"
                    .into(),
            }));
        }
        stmts.into_iter().for_each(|s| self.b.push(s));
        Ok(v)
    }

    /// Runs `f`, a test TLC makes only of a function it has not built, where the syntax does not
    /// tell whether it has. An error in the test stops the run
    pub(super) fn unsettled<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.open();
        let r = self.raising(Raising::Unsettled, f);
        let stmts = self.close();
        let v = r?;
        if stmts_need_runtime(&stmts) {
            return unsupported(
                DeclineRule::LazyValue,
                "a runtime test of the key of a possibly unconverted lazy function",
            );
        }
        stmts.into_iter().for_each(|s| self.b.push(s));
        Ok(v)
    }

    /// Bind a bounded producer independently of any state variable that uses it
    pub(super) fn produce(
        &mut self,
        source: SetSource,
        sort: Sort,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let capacity = match &source {
            SetSource::Listed(xs) => u32::try_from(xs.len()).ok(),
            SetSource::Power(_)
            | SetSource::Combine(..)
            | SetSource::Flatten(_)
            | SetSource::Image { .. }
            | SetSource::Comprehension { .. } => {
                let shape = self.set_shape(&source);
                self.capacity(shape)
            }
        };
        let capacity = match capacity {
            Some(capacity) => capacity,
            // the arena lists as many as there are
            None if sort == Sort::Dynamic => 0,
            None if self.has_arena() => UNSIZED_ROOM,
            None => return too_large("a set no stored form bounds", None, id),
        };
        if capacity as usize > MAX_UNROLL {
            return too_large("a set temporary", Some(capacity as usize), id);
        }
        Ok(self.bind(CoreExpr::Set(Box::new(SetExpr { capacity, source })), sort))
    }

    /// Evaluate the comprehension in a fresh scope for each live context
    pub(super) fn collect_set(
        &mut self,
        (kind, width): (Collect, TupleWidth),
        domains: (&'a [Bind], Vec<CoreVal>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (binds, sets) = domains;
        if let ([bind], [base], None) = (binds, sets.as_slice(), &self.regs) {
            let folded = match kind {
                Collect::Filter => {
                    self.try_static_filter_mask(base, (bind, width, body), env, st, id)?
                }
                Collect::Map => self.static_image(base, bind, body, env, st, id)?,
            };
            if let Some(folded) = folded {
                return Ok(folded);
            }
        }
        let filtered = sets.first().cloned();
        let (plan, members) = self.plan(sets.into_iter().map(Domain::Set).collect());
        let body_in = |s: &mut Self, members: Vec<CoreVal>| {
            let inner = s.bind_loop(binds, members, width, env, id)?;
            match kind {
                Collect::Filter => s.truth(body, &inner, st, "a set filter's predicate"),
                Collect::Map => {
                    let v = s.value(body, &inner, st)?;
                    Ok(match s.needs_arena(&[&v]) {
                        true => s.whole(v, id),
                        false => v,
                    })
                }
            }
        };
        let body = self.looped(|s| s.block(|s| body_in(s, members)))?;
        let elem = match kind {
            Collect::Filter => plan.bounds[0].sort.clone(),
            Collect::Map => match &body.end {
                End::Yield(v) if varies(v) => Sort::Dynamic,
                End::Yield(v) => self.member_sort(std::slice::from_ref(v), id)?,
                End::If { .. } | End::Raise(_) => {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "a set map without a returning body",
                    );
                }
            },
        };
        let set = self.produce(
            SetSource::Comprehension { kind, plan, body },
            sorts::set(elem.clone()),
            id,
        )?;
        if let (Collect::Filter, Some(base), CoreVal::Dynamic(t, _)) = (kind, filtered, &set) {
            let base = self.shape(&base);
            let member = self.shapes.elem(base);
            let kept = self.narrowed(member, &elem, |s, x| body_in(s, vec![x]))?;
            if kept != member {
                let most = self.capacity(base);
                let shape = self.shapes.set(kept, most);
                self.holds(*t, shape);
            }
        }
        Ok(set)
    }

    /// The members of `elem` that `test` may hold for: a form of record no member of which
    /// passes is left out
    fn narrowed(
        &mut self,
        elem: ShapeId,
        sort: &Sort,
        test: impl Fn(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<ShapeId> {
        let open = self.shapes.open(elem);
        let Shape::Records(rows) = self.shapes.get(open).clone() else {
            return Ok(elem);
        };
        if rows.len() < 2 {
            return Ok(elem);
        }
        let mut kept = Vec::with_capacity(rows.len());
        for row in rows.iter() {
            let one = self.shapes.add(Shape::Records([row.clone()].into()));
            let r = self.trial(|s| {
                let t = s.temp(sort.clone(), one);
                s.conditional(|s| test(s, CoreVal::Dynamic(t, sort.clone())))
                    .map(|v| static_bool(&v))
            });
            match r {
                Ok(Some(false)) => {}
                Ok(Some(true) | None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                    kept.push(row.clone());
                }
                Err(h @ Halt::Halted(_)) => return Err(h),
            }
        }
        Ok(match kept.len() == rows.len() {
            true => elem,
            false => self.shapes.add(Shape::Records(kept.into())),
        })
    }

    /// The set `e` denotes as membership tests it, decomposed by the single `SetForm` owner
    pub(super) fn set_val(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<SetVal<'a>> {
        let form = self.inspected(e, env, st, true);
        self.form_val(form, st)
    }

    /// [`Self::set_val`] of the set a `\cap`, `\` or `\subseteq` tests members against. TLC
    /// compares each with the members of a written set in their order, so it need not sort them
    pub(super) fn tested_set(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<SetVal<'a>> {
        if let ExprKind::SetEnum(members) = &e.kind
            && self.never_sorts(e, env, st)?
        {
            return Ok(SetVal::Listed(self.each_value(members, env, st)?));
        }
        self.set_val(e, env, st)
    }

    /// Whether `e` writes out members no order of TLC's compares, such as a number and a string
    pub(super) fn never_sorts(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<bool> {
        let ExprKind::SetEnum(members) = &e.kind else {
            return Ok(false);
        };
        if members.len() < 2 {
            return Ok(false);
        }
        let values = match self.trial(|s| s.each_value(members, env, st)) {
            Ok(values) => values,
            Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(false),
            Err(halted @ Halt::Halted(_)) => return Err(halted),
        };
        if (members.iter().zip(&values)).any(|(x, v)| self.may_be_unlisted(st, x, env, v)) {
            return Ok(false);
        }
        let sorts: Vec<_> = values.iter().map(sorts::of).collect();
        let told = |sort: &Sort| !sorts::has_dynamic(sort) && !contains_model(sort);
        Ok((sorts.iter().enumerate()).any(|(i, a)| {
            (sorts[..i].iter()).any(|b| told(a) && told(b) && !comparable(a, b, self.types))
        }))
    }

    /// How TLC represents the set `e` denotes, evaluated `fresh` or read from a value it kept
    pub(super) fn inspected(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        fresh: bool,
    ) -> SetForm<'a, Env<'a>> {
        let form = inspect_set(
            self.input,
            self.form_scope(st),
            &self.facts.effects,
            self.active_frozen(),
            (e, env),
            fresh,
        );
        form.for_each_frame(&mut |f| track_env(&mut self.frames, f));
        form
    }

    fn form_val(&mut self, form: SetForm<'a, Env<'a>>, st: &St<'a>) -> R<SetVal<'a>> {
        self.charge(1)?;
        match form {
            SetForm::SharedDomain => unsupported(
                DeclineRule::LazyValue,
                "membership in the domain of a shared lazy function",
            ),
            SetForm::KeptDomain {
                op,
                expr,
                frames,
                source,
            } => match self.facts.held_functions.at(op, Some(expr.id())) {
                Held::Built => Ok(SetVal::Value(self.value(expr, &frames, st)?)),
                Held::Unbuilt => self.form_val(*source, st),
                Held::Either => Ok(SetVal::Unsettled(Box::new(self.form_val(*source, st)?))),
            },
            SetForm::Nat => Ok(SetVal::Nat),
            SetForm::Int => Ok(SetVal::Int),
            SetForm::Strings => Ok(SetVal::Strings),
            SetForm::Interval(lo, hi, env) => {
                let lo_val = self.value(lo, &env, st)?;
                let lo_val = self.integer(lo_val, FaultCause::EvalError, Some(lo.id()))?;
                let hi_val = self.value(hi, &env, st)?;
                let hi_val = self.integer(hi_val, FaultCause::EvalError, Some(hi.id()))?;
                Ok(SetVal::Interval(lo_val, hi_val))
            }
            SetForm::Sequences(base) => Ok(SetVal::Sequences(Box::new(self.form_val(*base, st)?))),
            SetForm::Subset(base) => Ok(SetVal::Subset(Box::new(self.form_val(*base, st)?))),
            SetForm::FuncSet(d, r) => {
                let d = self.form_val(*d, st)?;
                // evaluate a listed range once, without packing a temporary set whose
                // members need not occur in any stored set's universe
                let r = if let SetForm::Value {
                    expr,
                    frames: env,
                    class,
                } = *r
                {
                    if let ExprKind::SetEnum(xs) = &expr.kind {
                        let values = xs
                            .iter()
                            .map(|x| self.value(x, &env, st))
                            .collect::<R<Vec<_>>>()?;
                        if values.iter().all(|v| matches!(v, CoreVal::Static(_))) {
                            let val = self.make_set(values, Some(expr.id()))?;
                            let known = class.reduces() == Some(true)
                                && self.computed_val(st, expr, &env, &val);
                            let set = SetVal::Value(val);
                            match known {
                                true => set,
                                false => SetVal::Doubtful(Box::new(set)),
                            }
                        } else {
                            if !self.needs_arena(&values.iter().collect::<Vec<_>>()) {
                                self.member_sort(&values, Some(expr.id()))?;
                            }
                            SetVal::Listed(values)
                        }
                    } else {
                        self.form_val(
                            SetForm::Value {
                                expr,
                                frames: env,
                                class,
                            },
                            st,
                        )?
                    }
                } else {
                    self.form_val(*r, st)?
                };
                Ok(SetVal::FuncSet(Box::new(d), Box::new(r)))
            }
            SetForm::RecordSet(fields) => {
                // TLC evaluates the field sets as written, then ranks them by name
                let mut out = Vec::with_capacity(fields.len());
                for (n, s) in fields {
                    let name = self.ranked_name(self.input.program.names.text(n))?;
                    out.push((name, self.form_val(s, st)?));
                }
                ranked_fields(out).map(SetVal::RecordSet)
            }
            SetForm::Product(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.form_val(p, st)?);
                }
                Ok(SetVal::Product(out))
            }
            SetForm::Union { order, parts } => {
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.form_val(p, st)?);
                }
                Ok(union(order, out))
            }
            SetForm::Intersect(a, b) => {
                let a = self.form_val(*a, st)?;
                let b = self.form_val(*b, st)?;
                Ok(SetVal::Intersect(Box::new(a), Box::new(b)))
            }
            SetForm::Difference(a, b) => {
                let a = self.form_val(*a, st)?;
                let b = self.form_val(*b, st)?;
                Ok(SetVal::Difference(Box::new(a), Box::new(b)))
            }
            SetForm::Filter {
                base,
                pred,
                frames: env,
            } => {
                let base = self.form_val(*base, st)?;
                Ok(SetVal::Filter {
                    base: Box::new(base),
                    pred,
                    env,
                })
            }
            SetForm::Sourced(inner) => Ok(SetVal::Sourced(Box::new(self.form_val(*inner, st)?))),
            SetForm::BigUnionProduct { expr, frames: env } => {
                let val = self.order_free(false, Some(expr.id()), |s| s.value(expr, &env, st))?;
                Ok(SetVal::Doubtful(Box::new(SetVal::Value(val))))
            }
            SetForm::Value {
                expr,
                frames: env,
                class,
            } => {
                let val = self.value(expr, &env, st)?;
                if class.reduces() != Some(true) {
                    // a proven non-set cannot be a lazy TLC set, so let membership raise
                    // TLC's exact non-set evaluation error
                    if !matches!(sorts::of(&val), Sort::Set(_) | Sort::Dynamic | Sort::Bottom) {
                        return Ok(SetVal::Value(val));
                    }
                    return Ok(SetVal::Opaque);
                }
                let known = self.computed_val(st, expr, &env, &val);
                let set = SetVal::Value(val);
                // a set TLC keeps tests a member by its parts, in an order its value loses
                Ok(match known {
                    true => set,
                    false => SetVal::Doubtful(Box::new(set)),
                })
            }
        }
    }
}
