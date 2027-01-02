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
//! - Membership in `Nat`, `Int`, an interval, `SUBSET`, a function set, a record set or a
//!   filter evaluates the set's parts once, eagerly, and then tests the member against them,
//!   so a range or a field set with effects runs once. A record set walks the candidate's
//!   fields beside its own in their names' rank order ([`RankedFields::lockstep`]), and a lazy
//!   union tests its operands in written order; a filter over a set TLC reduces is computed
//!   whole first, one over any other set tests the member alone

#![deny(clippy::wildcard_enum_match_arm)]

mod binds;
mod filter;
mod masks;
mod members;
mod stream;
mod structure;

use filter::union;
use stream::UNSIZED_ROOM;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, LetGroup, LocalSlot};
use warpspec_value::canon::{CanonValue, Held, Node, OpError, RankedFields, Reader, ops};

use super::builtin::holds_set;
use super::env::{
    Bound, Callable, Env, LazyArgument, Scoped, Source, let_frame_untracked, lookup,
    push_untracked, push_untracked_from, track_env,
};
use super::value::comparable;
use super::varying::{ModelTypes, varies};
use super::{Halt, MAX_UNROLL, R, Raising, Spec, St, sorts, static_bool, too_large, unsupported};
use crate::pipeline::analysis::{
    ExceptUpdate, FuncKind, Origin, SetClass, SetForm, Shape, ShapeFrames, ShapeId, computed,
    enumerates_distinct, func_kind, func_kind_at, inspect_set, member_func_kind, set_form,
    unwrap_set,
};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreExpr, CoreVal, Domain, End, SetExpr, SetSource, Sort, stmts_need_runtime,
};
use crate::pipeline::types::DeclineReason;

pub(super) use binds::TupleWidth;
pub(super) use stream::Stream;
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

    fn functionless(&self, slot: LocalSlot) -> bool {
        matches!(lookup(self, slot), Some((Bound::Val(v), _)) if functionless(&sorts::of(&v.value)))
    }

    fn source(&self, slot: LocalSlot) -> Origin<'a, Self> {
        let mut at = self;
        for _ in 0..slot.depth {
            let Some(f) = at else { return Origin::Unknown };
            at = &f.next;
        }
        match at.as_ref().map(|frame| &frame.from) {
            Some(Source::PartOf(update, outer)) => Origin::PartOf(*update, outer.clone()),
            Some(Source::MemberOf(scoped)) => Origin::MemberOf(scoped.expr, scoped.env.clone()),
            Some(Source::Startup) => Origin::Settled,
            Some(Source::Unknown) | None => Origin::Unknown,
        }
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
        match &frame.from {
            // even a set-free value selected by EXCEPT can have a form-sensitive domain
            Source::PartOf(update, outer) => Origin::PartOf(*update, outer.clone()),
            _ if matches!(frame.slots.get(slot.idx as usize), Some(Bound::Val(v)) if !holds_set(&sorts::of(&v.value))) => {
                Origin::Settled
            }
            Source::Startup => Origin::Settled,
            Source::MemberOf(scoped) => Origin::MemberOf(scoped.expr, scoped.env.clone()),
            Source::Unknown => Origin::Unknown,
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
pub(super) enum SetVal<'a> {
    Value(CoreVal),
    /// A set TLC may hold lazily without a syntactic structure this pass decomposes: testing
    /// any member against it declines or traps instead of guessing canonical membership
    Opaque,
    /// A set TLC may test in another order, or compute where this tests it by its parts
    Doubtful(Box<SetVal<'a>>),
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

impl SetVal<'_> {
    /// Whether the sorts show that TLC compares a value of `sort` with each member by value
    /// alone, however it holds them
    fn compares_all(&self, sort: &Sort, types: ModelTypes) -> bool {
        match self {
            SetVal::Value(set) => {
                matches!(sorts::of(set), Sort::Set(elem) if comparable(sort, &elem, types))
            }
            SetVal::Listed(xs) => xs.iter().all(|x| comparable(sort, &sorts::of(x), types)),
            SetVal::Nat | SetVal::Int | SetVal::Strings | SetVal::Interval(..) => true,
            SetVal::Sequences(set) => {
                matches!(sort, Sort::Seq(elem) if set.compares_all(elem, types))
            }
            SetVal::Subset(set) => {
                matches!(sort, Sort::Set(elem) if set.compares_all(elem, types))
            }
            SetVal::Product(sets) => {
                matches!(sort, Sort::Tuple(xs) if sets.len() == xs.len()
                    && sets.iter().zip(xs).all(|(s, x)| s.compares_all(x, types)))
            }
            SetVal::FuncSet(domain, range) => {
                matches!(sort, Sort::Function { dom, range: to }
                    if domain.compares_all(dom, types) && range.compares_all(to, types))
            }
            SetVal::RecordSet(sets) => {
                let Sort::Record(fields) = sort else {
                    return false;
                };
                sets.iter().all(|(name, set)| {
                    (fields.iter())
                        .any(|(n, x)| n.as_str() == name.as_str() && set.compares_all(x, types))
                })
            }
            SetVal::Union(sets) => sets.iter().all(|s| s.compares_all(sort, types)),
            SetVal::Intersect(a, b) | SetVal::Difference(a, b) => {
                a.compares_all(sort, types) && b.compares_all(sort, types)
            }
            SetVal::Filter { base, .. } => base.compares_all(sort, types),
            SetVal::Doubtful(set) | SetVal::Sourced(set) => set.compares_all(sort, types),
            SetVal::Opaque => false,
        }
    }
}

/// The field sets of a record set in their names' rank order
type SetVals<'a> = RankedFields<SetVal<'a>>;

/// What lists a set
type Listing<'a, 'b> = Box<dyn FnOnce(&mut Spec<'a>) -> R<CoreVal> + 'b>;

impl<'a> Spec<'a> {
    /// `v` as a domain TLC can enumerate, its error for one it cannot
    pub(super) fn enumerable(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => {
                self.set_members(c, id)?;
                Ok(v)
            }
            CoreVal::Dynamic(_, Sort::Set(elem)) if comparable(elem, elem, self.types) => Ok(v),
            // TLC sorts the set to list it, which raises its error where two members do not
            // compare
            CoreVal::Dynamic(_, Sort::Set(_) | Sort::Dynamic) if self.has_arena() => {
                self.on_arena(ArenaOp::SetSize, [v.clone()], id)?;
                Ok(v)
            }
            CoreVal::Dynamic(_, Sort::Set(_)) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                unsupported("a bound whose domain's shape varies across states")
            }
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

    /// Whether one of `sets` has no member, asked left to right as TLC's `isEmpty` is: it fails
    /// on a value that is no set, and sorts none of them
    pub(super) fn any_empty(&mut self, sets: &[CoreVal], id: Option<ExprId>) -> R<CoreVal> {
        let mut found = self.bool(false);
        for set in sets {
            found = self.short(false, found, |s| s.tells_empty(set, id))?;
        }
        Ok(found)
    }

    fn tells_empty(&mut self, set: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(c) = set
            && let Node::Set(xs) | Node::Unsorted(xs) = c.node()
        {
            return Ok(self.bool(xs.is_empty()));
        }
        if let CoreVal::Static(c) = set
            && let Node::Unlisted(_) = c.node()
        {
            return Ok(self.bool(false));
        }
        if self.always_sorted(set) {
            // it is listed without an error exactly where it is a set
            let set = self.enumerable(set.clone(), id)?;
            return self.is_empty_set(&set, id);
        }
        if !self.always_a_set(set) || !self.has_arena() {
            return unsupported("whether a value that may be no set TLC can sort is empty");
        }
        let none = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        self.on_arena(ArenaOp::IsEmptySet, [set.clone(), none], id)
    }

    /// The set TLC lists as a product of `sets`, which `build` gives from them: it is empty
    /// where one of them is, and TLC sorts them only where none is
    pub(super) fn product_of(
        &mut self,
        sets: Vec<CoreVal>,
        id: Option<ExprId>,
        build: impl FnOnce(&mut Self, Vec<CoreVal>) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let none = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        if sets.iter().all(|set| self.always_sorted(set)) {
            for set in &sets {
                self.enumerable(set.clone(), id)?;
                if matches!(set, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()))
                {
                    return Ok(none);
                }
            }
            return build(self, sets);
        }
        self.raising(self.described_raising(), |s| {
            let empty = s.any_empty(&sets, id)?;
            s.cond(
                empty,
                |_| Ok(none),
                |s| {
                    let parts = sets.clone();
                    s.as_written(parts, id, |s| {
                        for set in &sets {
                            s.enumerable(set.clone(), id)?;
                        }
                        build(s, sets)
                    })
                },
            )
        })
    }

    /// What `build` lists of a set of functions, records, tuples or subsets that is not empty and
    /// made of `parts`. Where TLC keeps that set as written and fails to sort one of them, the
    /// set is the value it holds instead, which fails once something lists it
    pub(super) fn as_written(
        &mut self,
        parts: Vec<CoreVal>,
        id: Option<ExprId>,
        build: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let mut held = Vec::new();
        if !self.listing {
            for part in parts {
                if let CoreVal::Static(c) = &part {
                    if let Node::Unsorted(_) | Node::Unlisted(_) = c.node()
                        && held.is_empty()
                        && let Some(set) = self.op(ops::unlisted::<_, OpError>(self.tree, c), id)?
                    {
                        return Ok(CoreVal::Static(set));
                    }
                } else if self.has_arena() && !self.always_sorted(&part) && self.always_a_set(&part)
                {
                    held.push(part);
                }
            }
        }
        self.first_unlisted(held.into(), id, Box::new(build))
    }

    fn first_unlisted(
        &mut self,
        mut parts: std::collections::VecDeque<CoreVal>,
        id: Option<ExprId>,
        build: Listing<'a, '_>,
    ) -> R<CoreVal> {
        let Some(part) = parts.pop_front() else {
            return build(self);
        };
        let set = self.on_arena(ArenaOp::Unlisted, [part], id)?;
        let none = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        let sorts = self.on_arena(ArenaOp::IsEmptySet, [set.clone(), none], id)?;
        self.cond(sorts, |s| s.first_unlisted(parts, id, build), |_| Ok(set))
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
    pub(super) fn form(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> SetClass {
        set_form(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// Whether TLC lists the set `e` evaluates to, and every set inside it, canonically
    pub(super) fn computed(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> bool {
        computed(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// `f` on values of the expressions `es`, which alone it compares. One expression gives
    /// every value compared, and TLC compares two sets by their parts only where it has listed
    /// neither
    pub(super) fn holding<T>(
        &mut self,
        es: impl IntoIterator<Item = &'a Expr>,
        env: &Env<'a>,
        st: &St,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let each: Vec<Held> = es.into_iter().map(|e| self.held(st, e, env)).collect();
        self.holding_all(each, f)
    }

    /// How TLC may hold the value of `e`
    pub(super) fn held(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> Held {
        self.form_scope(st).held(self.input, e, env)
    }

    /// `f` on values held as `each` says, as [`Self::holding`]
    pub(super) fn holding_all<T>(
        &mut self,
        each: impl IntoIterator<Item = Held>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let each: Vec<Held> = each.into_iter().collect();
        let unlisted = each.iter().filter(|held| held.unlisted).count() >= each.len().min(2);
        let held = each.into_iter().fold(Held::NONE, Held::join);
        self.told_of(Held { unlisted, ..held }, f)
    }

    /// How TLC may hold the key `args` of an application or an update stand for
    pub(super) fn held_key(&self, st: &St, args: &'a [Expr], env: &Env<'a>) -> Held {
        let parts = args.iter().map(|arg| self.held(st, arg, env));
        let key = parts.fold(Held::NONE, Held::join);
        let tuples = key.tuples || args.len() > 1;
        Held { tuples, ..key }
    }

    /// `f` on values of other expressions than those compared now
    pub(super) fn holding_any<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.told_of(Held::ANY, f)
    }

    fn told_of<T>(&mut self, held: Held, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.functions, held);
        let r = f(self);
        self.functions = outer;
        r
    }

    /// How TLC represents the function `e` evaluates to
    pub(super) fn func_kind(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> FuncKind {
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
        st: &St,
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
    pub(super) fn member_func_kind(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> FuncKind {
        member_func_kind(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// Whether enumerating `e` yields each member once without repeats
    pub(super) fn enumerates_distinct(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> bool {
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
        st: &St,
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
    pub(super) fn computed_val(&self, st: &St, e: &'a Expr, env: &Env<'a>, v: &CoreVal) -> bool {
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
        let unlisted = self.raising == Raising::Unlisted;
        let r = self
            .raising(Raising::Unordered, f)
            .map_err(|halt| match halt {
                Halt::Decline(d) if unlisted => Halt::Decline(d.in_unlisted()),
                halt => halt,
            });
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
        Ok(self.bind(
            CoreExpr::Set(Box::new(SetExpr {
                capacity,
                source,
                held: self.functions,
            })),
            sort,
        ))
    }

    /// Evaluate the comprehension in a fresh scope for each live context
    pub(super) fn collect_set(
        &mut self,
        (kind, width): (Collect, TupleWidth),
        domains: (&'a [Bind], Vec<CoreVal>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (binds, sets) = domains;
        let result = body;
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
                    let v = s.stored_value(body, &inner, st)?;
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
                // no member, or an error in the first
                End::Raise(_) => Sort::Bottom,
                End::If { .. } => {
                    return unsupported("a set map without a returning body");
                }
            },
        };
        let source = SetSource::Comprehension { kind, plan, body };
        let sort = sorts::set(elem.clone());
        let set = match kind {
            Collect::Map if elem == Sort::Dynamic => {
                let inner = member_frames(binds, env);
                self.holding([result], &inner, st, |s| s.produce(source, sort, id))?
            }
            Collect::Map | Collect::Filter => self.produce(source, sort, id)?,
        };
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
    pub(super) fn set_val(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<SetVal<'a>> {
        let form = self.inspected(e, env, st);
        self.form_val(form, st)
    }

    /// How TLC represents the set `e` denotes
    pub(super) fn inspected(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> SetForm<'a, Env<'a>> {
        let form = inspect_set(
            self.input,
            self.form_scope(st),
            &self.facts.effects,
            self.active_frozen(),
            e,
            env,
        );
        form.for_each_frame(&mut |f| track_env(&mut self.frames, f));
        form
    }

    fn form_val(&mut self, form: SetForm<'a, Env<'a>>, st: &St) -> R<SetVal<'a>> {
        self.charge(1)?;
        match form {
            SetForm::SharedDomain => {
                unsupported("membership in the domain of a shared lazy function")
            }
            SetForm::Nat => Ok(SetVal::Nat),
            SetForm::Int => Ok(SetVal::Int),
            SetForm::Strings => Ok(SetVal::Strings),
            SetForm::Interval {
                lo,
                hi,
                frames: env,
                ..
            } => {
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
