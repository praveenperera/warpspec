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

mod binds;
mod choice;
mod count;
mod each;
mod filter;
mod finite;
mod masks;
mod members;
mod stream;
mod structure;
mod walk;

use std::cmp::Ordering;
use std::rc::Rc;

use crate::pipeline::DeclineRule;
use filter::union;
use stream::UNSIZED_ROOM;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, LetGroup, LocalSlot};
use warpspec_value::canon::{
    self, CanonValue, CheckError, Held, Node, OpError, RankedFields, Reader, ops,
};

use super::builtin::holds_set;
use super::entries::empty_set;
use super::env::{
    Bound, Callable, Env, LazyArgument, Scoped, Source, let_frame_untracked, lookup,
    push_untracked, push_untracked_from, track_env,
};
use super::undo::Trial;
use super::value::{all_static, comparable};
use super::varying::{ModelTypes, varies};
use super::{Halt, MAX_UNROLL, R, Raising, Spec, St, sorts, static_bool, too_large, unsupported};
use crate::pipeline::analysis::{
    ExceptUpdate, FuncKind, IfSets, LazySet, Origin, SetClass, SetForm, Shape, ShapeFrames,
    ShapeId, UnionOrder, ValueClass, computed, enumerates_distinct, func_kind, func_kind_at,
    inspect_set, member_func_kind, unwrap_set, value_class,
};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreExpr, CoreVal, Domain, End, SetExpr, SetOp, SetSource, Sort,
    stmts_need_runtime,
};
use crate::pipeline::types::DeclineReason;

pub(super) use binds::{BoundMember, BoundWalk, Join, TupleWidth};
pub(super) use choice::{Arm, Choice};
pub(super) use each::{RowBody, Rows, run};
pub(super) use filter::stmts_pure;
pub(super) use masks::Masked;
pub(super) use stream::{Stream, Walked};
pub(super) use structure::ranked_fields;
pub(super) use walk::Asked;

/// The frames a membership shape's sets are specialized in: a LET definition of no arguments
/// and an argument passed unevaluated are aliases the shape follows; a value is not
impl<'a> ShapeFrames<'a> for Env<'a> {
    fn address(&self) -> usize {
        self.as_ref().map_or(0, |f| Rc::as_ptr(f).addr())
    }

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

    fn sort(&self, slot: LocalSlot) -> Option<Sort> {
        match lookup(self, slot)? {
            (Bound::Val(v), _) => Some(sorts::of(&v.value)),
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
            Some(Source::ValueOf(scoped)) => Origin::ValueOf(scoped.expr, scoped.env.clone()),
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
            Source::ValueOf(scoped) => Origin::ValueOf(scoped.expr, scoped.env.clone()),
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
#[derive(Clone)]
pub(super) enum SetVal<'a> {
    Value(CoreVal),
    /// A set the syntax does not tell the form of: TLC tests a member against the members it
    /// listed or against the parts it built the set from. [`Spec::either_form`] compiles the
    /// tests both answer alike
    Untold {
        set: CoreVal,
        /// Whether an empty function in the member tested meets no error that the equal member
        /// does not. An equality with a record fails on one over an interval alone, but without
        /// a predicate no test meets a record
        empties_alike: bool,
    },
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
    /// A set TLC holds in one of two forms, as a Boolean of the run tells
    Either {
        test: CoreVal,
        yes: Box<SetVal<'a>>,
        no: Box<SetVal<'a>>,
    },
    /// `{x \in base : pred}` over a proven lazy base, tested one member at a time
    Filter {
        base: Box<SetVal<'a>>,
        pred: &'a Expr,
        env: Env<'a>,
        /// Where the member its name stands for comes from
        from: Source<'a>,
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
            SetVal::Either { yes, no, .. } => {
                yes.compares_all(sort, types) && no.compares_all(sort, types)
            }
            SetVal::Filter { base, .. } => base.compares_all(sort, types),
            SetVal::Doubtful(set) | SetVal::Sourced(set) => set.compares_all(sort, types),
            SetVal::Untold { .. } => false,
        }
    }
}

/// The field sets of a record set in their names' rank order
type SetVals<'a> = RankedFields<SetVal<'a>>;

impl<'a> SetVal<'a> {
    /// Whether how TLC holds this set is not known, in one of the states at least
    fn holds_untold(&self) -> bool {
        match self {
            SetVal::Untold { .. } => true,
            SetVal::Doubtful(inner) | SetVal::Sourced(inner) => inner.holds_untold(),
            SetVal::Either { yes, no, .. } => yes.holds_untold() || no.holds_untold(),
            SetVal::Value(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Interval(..)
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Product(_)
            | SetVal::Filter { .. } => false,
        }
    }

    fn either(
        test: CoreVal,
        yes: impl FnOnce() -> SetVal<'a>,
        no: impl FnOnce() -> SetVal<'a>,
    ) -> Self {
        match static_bool(&test) {
            Some(true) => yes(),
            Some(false) => no(),
            None => SetVal::Either {
                test,
                yes: Box::new(yes()),
                no: Box::new(no()),
            },
        }
    }

    /// The set as it tests members known to be `tested`
    fn testing(self, tested: &Tested<'a>) -> Self {
        let whole = |s: Box<Self>| Box::new(s.testing(tested));
        // what holds of every part of the member holds of the parts tested against a part
        let part = Tested {
            from: Source::Unknown,
            ..*tested
        };
        let inner = |s: Box<Self>| Box::new(s.testing(&part));
        match self {
            Self::Filter {
                base, pred, env, ..
            } => Self::Filter {
                base: whole(base),
                pred,
                env,
                from: tested.from.clone(),
            },
            Self::Untold { set, empties_alike } => Self::Untold {
                set,
                empties_alike: empties_alike || tested.empties_convert,
            },
            Self::Either { test, yes, no } => Self::Either {
                test,
                yes: whole(yes),
                no: whole(no),
            },
            Self::Doubtful(s) => Self::Doubtful(whole(s)),
            Self::Sourced(s) => Self::Sourced(whole(s)),
            Self::Intersect(a, b) => Self::Intersect(whole(a), whole(b)),
            Self::Difference(a, b) => Self::Difference(whole(a), whole(b)),
            Self::Union(parts) => {
                Self::Union(parts.into_iter().map(|p| p.testing(tested)).collect())
            }
            Self::Sequences(s) => Self::Sequences(inner(s)),
            Self::Subset(s) => Self::Subset(inner(s)),
            Self::FuncSet(d, r) => Self::FuncSet(inner(d), inner(r)),
            Self::RecordSet(fields) => Self::RecordSet(fields.map(|s| s.testing(&part))),
            Self::Product(parts) => {
                Self::Product(parts.into_iter().map(|p| p.testing(&part)).collect())
            }
            Self::Value(_)
            | Self::Listed(_)
            | Self::Nat
            | Self::Int
            | Self::Strings
            | Self::Interval(..) => self,
        }
    }
}

/// What the syntax tells of a member tested against a set
struct Tested<'a> {
    /// Where it comes from, which the name of a filter keeps
    from: Source<'a>,
    /// Whether TLC converts each empty function in it to the empty record
    empties_convert: bool,
}

impl<'a> Spec<'a> {
    /// TLC's error where `v`, which it is about to list, is no set
    fn enumerated_kind(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<()> {
        let is_set = self.is_set(v, id)?;
        let why = "Attempted to enumerate a value that is no set".into();
        self.check(is_set, FaultCause::EvalError, why, id)
    }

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
            CoreVal::Dynamic(_, sort @ (Sort::Set(_) | Sort::Dynamic)) if self.has_arena() => {
                if *sort == Sort::Dynamic {
                    self.enumerated_kind(&v, id)?;
                }
                self.on_arena(ArenaOp::SetSize, [v.clone()], id)?;
                Ok(v)
            }
            CoreVal::Dynamic(_, Sort::Set(_)) => Ok(v),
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

    /// Whether one of `sets` has no member, asked left to right as TLC's `isEmpty` is: it fails
    /// on a value that is no set, and sorts none of them
    pub(super) fn any_empty(&mut self, sets: &[CoreVal], id: Option<ExprId>) -> R<CoreVal> {
        let mut found = self.bool(false);
        for set in sets {
            found = self.short(false, found, |s| s.tells_empty(set, id))?;
        }
        Ok(found)
    }

    pub(super) fn tells_empty(&mut self, set: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(c) = set
            && let Node::Set(xs) | Node::Unsorted(xs) = c.node()
        {
            return Ok(self.bool(xs.is_empty()));
        }
        if self.always_sorted(set) {
            // it is listed without an error exactly where it is a set
            let set = self.enumerable(set.clone(), id)?;
            return self.is_empty_set(&set, id);
        }
        if !self.has_arena() {
            return unsupported(
                DeclineRule::IncomparableOperands,
                "whether a value that may be no set TLC can sort is empty",
            );
        }
        if !self.always_a_set(set) {
            self.enumerated_kind(set, id)?;
        }
        let none = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        self.on_arena(ArenaOp::IsEmptySet, [set.clone(), none], id)
    }

    pub(super) fn set_members<'v>(
        &mut self,
        set: &'v CanonValue,
        id: Option<ExprId>,
    ) -> R<&'v [CanonValue]> {
        self.op(ops::set_members(&Reader, set, "enumeration"), id)
    }

    // how TLC holds a set

    /// How TLC holds the value of `e` where it is a set
    pub(super) fn form(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> SetClass {
        self.value_class(st, e, env).class
    }

    /// How TLC holds the value of `e`, and whether that rests on its being a set
    pub(super) fn value_class(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> ValueClass {
        value_class(
            self.input,
            self.form_scope(st),
            self.active_frozen(),
            e,
            env,
        )
    }

    /// [`Self::form`] of a set TLC walks, which knows the sets the path assigned
    pub(super) fn walk_class(&self, st: &St, e: &'a Expr, env: &Env<'a>) -> SetClass {
        let scope = self.walk_scope(st);
        value_class(self.input, scope, self.active_frozen(), e, env).class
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

    /// Bind a bounded producer independently of any state variable that uses it
    pub(super) fn produce(
        &mut self,
        source: SetSource,
        sort: Sort,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // members of unlike sorts make a set held whole
        let source = match source {
            SetSource::Combine(op, x, y) if sorts::has_dynamic(&sort) => {
                return self.on_arena(ArenaOp::Combine(op), [x, y], id);
            }
            SetSource::Flatten(sets) if sorts::has_dynamic(&sort) => {
                return self.on_arena(ArenaOp::Flatten, [sets], id);
            }
            source @ (SetSource::Listed(_)
            | SetSource::Combine(..)
            | SetSource::Flatten(_)
            | SetSource::Power(_)
            | SetSource::Image { .. }
            | SetSource::Comprehension { .. }) => source,
        };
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
        if capacity as usize > MAX_UNROLL && self.has_arena() {
            // a search thread's stack has no room for it, and the arena does
            return match source {
                SetSource::Combine(op, x, y) => self.on_arena(ArenaOp::Combine(op), [x, y], id),
                SetSource::Flatten(sets) => self.on_arena(ArenaOp::Flatten, [sets], id),
                SetSource::Power(_) => too_large("a set temporary", Some(capacity as usize), id),
                SetSource::Listed(_)
                | SetSource::Image { .. }
                | SetSource::Comprehension { .. } => {
                    let set = SetExpr {
                        capacity: 0,
                        source,
                        held: self.functions,
                    };
                    Ok(self.bind(CoreExpr::Set(Box::new(set)), Sort::Dynamic))
                }
            };
        }
        if capacity as usize > self.max_listed() {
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
        let (binds, mut sets) = domains;
        let result = body;
        if let ([bind], [base], None) = (binds, sets.as_slice(), &self.regs) {
            match kind {
                Collect::Filter => {
                    match self.filter_by_masks(base, (bind, width, body), env, st, id)? {
                        Some(Masked { set, decided: true }) => return Ok(set),
                        Some(Masked {
                            set,
                            decided: false,
                        }) => sets = vec![set],
                        None => {}
                    }
                }
                Collect::Map => {
                    if let Some(image) = self.static_image(base, bind, body, env, st, id)? {
                        return Ok(image);
                    }
                }
            }
        }
        self.collected(
            &RowBody {
                kind,
                value: &|s, members| {
                    let inner = s.bind_loop(binds, members, width, env, id)?;
                    match kind {
                        Collect::Filter => s.truth(body, &inner, st, "a set filter's predicate"),
                        Collect::Map => s.value(body, &inner, st),
                    }
                },
            },
            sets,
            id,
            |s, source, sort| {
                let inner = member_frames(binds, env);
                s.holding([result], &inner, st, |s| s.produce(source, sort, id))
            },
        )
    }

    /// The set a run collects from the rows `of` the members of `sets`, by a loop
    pub(super) fn collect_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        sets: Vec<CoreVal>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.collected(of, sets, id, |s, source, sort| s.produce(source, sort, id))
    }

    /// [`Self::collect_rows`], a map's set of values held whole made by `hold`
    fn collected(
        &mut self,
        of: &RowBody<'_, 'a>,
        sets: Vec<CoreVal>,
        id: Option<ExprId>,
        hold: impl FnOnce(&mut Self, SetSource, Sort) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let kind = of.kind;
        let filtered = sets.first().cloned();
        let (plan, members) = self.plan(sets.into_iter().map(Domain::Set).collect());
        let body_in = |s: &mut Self, members: Vec<CoreVal>| {
            let v = (of.value)(s, members)?;
            Ok(match kind == Collect::Map && s.needs_arena(&[&v]) {
                true => s.whole(v, id),
                false => v,
            })
        };
        let body = self.looped(|s| s.block(|s| body_in(s, members)))?;
        let elem = match kind {
            Collect::Filter => plan.bounds[0].sort.clone(),
            Collect::Map => match &body.end {
                End::Yield(v) if varies(v) => Sort::Dynamic,
                End::Yield(v) => self.member_sort(std::slice::from_ref(v), id)?,
                // no member gets past the body, so the set is empty wherever the loop ends
                End::Raise(_) => Sort::Bottom,
                End::If { .. } => {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "a set map without a returning body",
                    );
                }
            },
        };
        let source = SetSource::Comprehension { kind, plan, body };
        let sort = sorts::set(elem.clone());
        let set = match kind {
            Collect::Map if elem == Sort::Dynamic => hold(self, source, sort)?,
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
        if let Some(source) = self.reads_unbuilt(e, st) {
            return self.set_val(source.value.expr, &source.value.env, &source.before);
        }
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
            SetForm::SharedDomain => unsupported(
                DeclineRule::LazyValue,
                "membership in the domain of a shared lazy function",
            ),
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
                    out.push((name, self.kept_part(s, st)?));
                }
                ranked_fields(out).map(SetVal::RecordSet)
            }
            SetForm::Product(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.kept_part(p, st)?);
                }
                Ok(SetVal::Product(out))
            }
            SetForm::Union { order, parts } => {
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.kept_part(p, st)?);
                }
                Ok(union(order, out))
            }
            SetForm::BigUnion {
                sets,
                parts,
                frames: env,
            } => self.union_parts(sets, parts, &env, st),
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
                    from: Source::Unknown,
                })
            }
            SetForm::IfSets(form) => self.if_sets(*form, st),
            SetForm::Sourced(inner) => Ok(SetVal::Sourced(Box::new(self.form_val(*inner, st)?))),
            SetForm::Converted { expr, frames: env } => {
                self.value(expr, &env, st).map(SetVal::Value)
            }
            SetForm::BigUnionProduct { expr, frames: env } => {
                let val = self.order_free(false, Some(expr.id()), |s| s.value(expr, &env, st))?;
                Ok(SetVal::Doubtful(Box::new(SetVal::Value(val))))
            }
            SetForm::Value {
                expr,
                frames: env,
                class,
            } => {
                if let Some(source) = self.reads_unbuilt(expr, st) {
                    return self.set_val(source.value.expr, &source.value.env, &source.before);
                }
                let split = class.reduces() != Some(true)
                    || self.unsettled_choice(expr, &env, st)?.is_some();
                if split && let Some(chosen) = self.chosen_form(expr, &env, st)? {
                    return Ok(chosen);
                }
                if class.reduces() != Some(true) {
                    // TLC may list no member here, and a stop is the answer to one that fails
                    let val =
                        self.order_free(false, Some(expr.id()), |s| s.value(expr, &env, st))?;
                    // a proven non-set cannot be a lazy TLC set, so let membership raise
                    // TLC's exact non-set evaluation error
                    if !matches!(sorts::of(&val), Sort::Set(_) | Sort::Dynamic | Sort::Bottom) {
                        return Ok(SetVal::Value(val));
                    }
                    self.one_kind(&val, Some(expr.id()))?;
                    return Ok(SetVal::Untold {
                        set: val,
                        empties_alike: self.form_scope(st).unfiltered(self.input, expr, &env),
                    });
                }
                let val = self.value(expr, &env, st)?;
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

    /// A part of a set TLC keeps, which an earlier one may keep it from testing. Making an
    /// enumeration compares no two of its members, so those no one value holds are tested one by
    /// one. They are in written order where TLC cannot have sorted them
    fn kept_part(&mut self, part: SetForm<'a, Env<'a>>, st: &St) -> R<SetVal<'a>> {
        if let SetForm::Value { expr, frames, .. } = &part
            && let ExprKind::SetEnum(xs) = &expr.kind
            && !self.facts.effects.at(expr.id()).any()
            && self.or_declined(|s| s.value(expr, frames, st))?.is_none()
        {
            let members = xs.iter().map(|x| self.value(x, frames, st));
            let members = members.collect::<R<Vec<_>>>()?;
            let told = members.iter().map(|x| match x {
                CoreVal::Static(x) => Some(x.clone()),
                CoreVal::Dynamic(..) => None,
            });
            let unsorted = match told.collect::<Option<Vec<_>>>() {
                Some(told) => self.each_raises(1, |s, _| {
                    s.sorted_together(&told, None)?;
                    Ok(s.bool(true))
                })?,
                None => false,
            };
            let listed = SetVal::Listed(members);
            return Ok(match unsorted {
                true => listed,
                false => SetVal::Doubtful(Box::new(listed)),
            });
        }
        self.form_val(part, st)
    }

    /// The set an `IF` chooses, each branch in its own form, none where a branch has to run to
    /// tell it
    fn chosen_form(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<SetVal<'a>>> {
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(None);
        };
        let ExprKind::If(test, yes, no) = &e.kind else {
            return Ok(None);
        };
        let env = &env;
        if self.facts.effects.at(e.id()).any() {
            return Ok(None);
        }
        let forms = self.probe(|s| {
            let sites = s.b.sites().len();
            let mut forms = Vec::with_capacity(2);
            for set in [yes, no] {
                match s.set_val(set, env, st) {
                    Ok(form) => forms.push(form),
                    Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(Trial::Proof(None)),
                    Err(h @ Halt::Halted(_)) => return Err(h),
                }
            }
            let quiet = s.b.top_stmts().is_empty() && s.b.sites().len() == sites;
            Ok(Trial::Proof(quiet.then_some(forms)))
        })?;
        let Some([yes, no]) = forms.and_then(|forms| <[_; 2]>::try_from(forms).ok()) else {
            return Ok(None);
        };
        let test = self.truth(test, env, st, "an IF condition")?;
        Ok(Some(SetVal::either(test, || yes, || no)))
    }

    /// The sets of a union TLC keeps lazily, `parts` their forms, in the order it tests them in
    /// where their values tell it
    fn union_parts(
        &mut self,
        sets: &'a [Expr],
        parts: Vec<SetForm<'a, Env<'a>>>,
        env: &Env<'a>,
        st: &St,
    ) -> R<SetVal<'a>> {
        let id = sets.first().map(Expr::id);
        let values = self.listed_sets(sets, env, st)?;
        let order = match all_static(&values) {
            Some(values) => self.set_order(&values, id)?,
            None => None,
        };
        let mut tested = Vec::with_capacity(parts.len());
        for (form, value) in parts.into_iter().zip(&values) {
            // comparing the sets lists and normalizes each, and a listed filter tests the
            // members it kept
            let listed = match &form {
                SetForm::Filter { .. } | SetForm::Converted { .. } => Some(true),
                SetForm::Value { class, .. } => Some(class.reduces() == Some(true)),
                SetForm::SharedDomain
                | SetForm::Nat
                | SetForm::Int
                | SetForm::Strings
                | SetForm::Interval { .. }
                | SetForm::Sequences(_)
                | SetForm::Subset(_)
                | SetForm::FuncSet(..)
                | SetForm::RecordSet(_)
                | SetForm::Product(_)
                | SetForm::Union { .. }
                | SetForm::BigUnion { .. }
                | SetForm::BigUnionProduct { .. }
                | SetForm::Intersect(..)
                | SetForm::Difference(..)
                | SetForm::IfSets(_)
                | SetForm::Sourced(_) => None,
            };
            tested.push(match listed {
                Some(true) if empty_set(value) => SetVal::Listed(Vec::new()),
                Some(_) => SetVal::Value(value.clone()),
                None => self.form_val(form, st)?,
            });
        }
        let Some(order) = order else {
            self.set_of_sets(sets, values, env, st, id)?;
            return Ok(union(None, tested));
        };
        let ordered = order.iter().map(|same| match same[..] {
            [one] => tested[one].clone(),
            // TLC keeps one of several equal sets, which may be of different forms
            _ => union(None, same.iter().map(|&i| tested[i].clone()).collect()),
        });
        Ok(SetVal::Union(ordered.collect()))
    }

    /// The order TLC sorts `values` into, equal ones together, or none where the model does not
    /// tell it. Sets of different sizes compare by size, whatever their members
    pub(in crate::pipeline::specialize) fn set_order(
        &mut self,
        values: &[CanonValue],
        id: Option<ExprId>,
    ) -> R<Option<Vec<Vec<usize>>>> {
        let size = |v: &CanonValue| super::members(v).map(|xs| xs.len());
        let mut order: Vec<Vec<usize>> = Vec::with_capacity(values.len());
        for (i, value) in values.iter().enumerate() {
            let mut at = 0;
            while let Some(same) = order.get(at) {
                let other = &values[same[0]];
                let sizes = size(other).zip(size(value));
                let compared = match sizes.map(|(a, b)| a.cmp(&b)) {
                    Some(by_size @ (Ordering::Less | Ordering::Greater)) => by_size,
                    Some(Ordering::Equal) | None => match canon::cmp(self.tree, other, value) {
                        Ok(compared) => compared,
                        // the only comparison there is fails
                        Err(CheckError::Tlc(fault)) if values.len() == 2 => {
                            return self.op(Err(OpError::Tlc(fault)), id);
                        }
                        Err(CheckError::Tlc(_) | CheckError::Decline(_)) => return Ok(None),
                    },
                };
                match compared {
                    Ordering::Less => at += 1,
                    Ordering::Equal => break,
                    Ordering::Greater => {
                        order.insert(at, Vec::new());
                        break;
                    }
                }
            }
            match order.get_mut(at) {
                Some(same) => same.push(i),
                None => order.push(vec![i]),
            }
        }
        Ok(Some(order))
    }

    /// Whether TLC computes `op` at once, given which operands implement Reducible
    pub(super) fn at_once(&mut self, op: SetOp, [a, b]: [CoreVal; 2]) -> R<CoreVal> {
        match op {
            SetOp::Union => self.short(true, a, |_| Ok(b)),
            SetOp::Intersect => self.short(false, a, |_| Ok(b)),
            SetOp::Difference => Ok(a),
        }
    }

    /// Whether TLC computes with the set `s` at once, as its `Reducible` tests find it. The
    /// syntax settles how TLC holds every part of `s` that is a set
    pub(super) fn reducible(&mut self, s: &SetVal<'a>, id: Option<ExprId>) -> R<CoreVal> {
        match s {
            SetVal::Value(v) => self.is_set(v, id),
            SetVal::Doubtful(inner) | SetVal::Sourced(inner) => self.reducible(inner, id),
            SetVal::Either { test, yes, no } => self.cond(
                test.clone(),
                |s| s.reducible(yes, id),
                |s| s.reducible(no, id),
            ),
            SetVal::Listed(_) | SetVal::Interval(..) => Ok(self.bool(true)),
            // the walk of a choice stops here and the value of its expression stands for it
            SetVal::Untold { .. } => unsupported(
                DeclineRule::LazyValue,
                "an operation on a set whose TLC form is unknown",
            ),
            SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Product(_)
            | SetVal::Filter { .. } => Ok(self.bool(false)),
        }
    }

    /// Whether `s` implements TLC's `Enumerable`, which decides which operand
    /// `SetCapValue$Enumerator` opens first
    pub(super) fn is_enumerable(&mut self, s: &SetVal<'a>, id: Option<ExprId>) -> R<CoreVal> {
        match s {
            SetVal::Value(v) => self.is_set(v, id),
            SetVal::Doubtful(inner) | SetVal::Sourced(inner) => self.is_enumerable(inner, id),
            SetVal::Either { test, yes, no } => self.cond(
                test.clone(),
                |s| s.is_enumerable(yes, id),
                |s| s.is_enumerable(no, id),
            ),
            SetVal::Listed(_)
            | SetVal::Interval(..)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Product(_)
            | SetVal::Filter { .. } => Ok(self.bool(true)),
            SetVal::Nat | SetVal::Int | SetVal::Strings | SetVal::Sequences(_) => {
                Ok(self.bool(false))
            }
            SetVal::Untold { .. } => unsupported(
                DeclineRule::LazyValue,
                "enumerating a set whose TLC form is unknown",
            ),
        }
    }

    /// Whether `e` is a set TLC may keep lazily because an operand may be no set. The operands
    /// are specialized to find out, and what that emits is dropped
    pub(super) fn may_stay_lazy(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if let Some((chosen, at)) = self.unwrap_set_tracked(st, e, env)
            && let Some(choice) = Choice::of(chosen, at)
        {
            for set in choice.sets() {
                if self.may_stay_lazy(set, &choice.env, st)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        let SetForm::IfSets(form) = self.inspected(e, env, st) else {
            return Ok(false);
        };
        match self.trial(|s| s.if_sets(*form, st)) {
            Ok(SetVal::Value(_)) => Ok(false),
            Ok(SetVal::Doubtful(set)) => Ok(!matches!(*set, SetVal::Value(_))),
            Ok(_) => Ok(true),
            Err(h @ Halt::Halted(_)) => Err(h),
            // the evaluation that follows fails or declines as this one did
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(false),
        }
    }

    /// Whether `e` is a set TLC keeps lazily in every state
    pub(super) fn stays_lazy(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        let class = self.value_class(st, e, env);
        if class.class.reduces() == Some(false) {
            return Ok(true);
        }
        if class.always_reduces() || self.facts.effects.at(e.id()).any() {
            return Ok(false);
        }
        if let Some((chosen, at)) = self.unwrap_set_tracked(st, e, env)
            && let Some(choice) = Choice::of(chosen, at)
        {
            for set in choice.sets() {
                if !self.stays_lazy(set, &choice.env, st)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let SetForm::IfSets(form) = self.inspected(e, env, st) else {
            return Ok(false);
        };
        let lazy = self.probe(|s| {
            let set = s.if_sets(*form, st)?;
            let at_once = s.reducible(&set, Some(e.id()))?;
            Ok(Trial::Proof(static_bool(&at_once) == Some(false)))
        });
        match lazy {
            Ok(lazy) => Ok(lazy),
            Err(h @ Halt::Halted(_)) => Err(h),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(false),
        }
    }

    /// Whether no state makes `e` a set TLC computes with at once: it keeps it lazily, or `e` is
    /// no set. What is built of it is then kept lazily too
    pub(super) fn never_at_once(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if let Some((chosen, at)) = self.unwrap_set_tracked(st, e, env)
            && let Some(choice) = Choice::of(chosen, at)
        {
            for set in choice.sets() {
                if !self.never_at_once(set, &choice.env, st)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if self.stays_lazy(e, env, st)? {
            return Ok(true);
        }
        if self.value_class(st, e, env).always_reduces() || self.facts.effects.at(e.id()).any() {
            return Ok(false);
        }
        let set = self.probe(|s| {
            let v = s.value(e, env, st)?;
            let set = s.is_set(&v, Some(e.id()))?;
            Ok(Trial::Proof(static_bool(&set)))
        });
        match set {
            Ok(set) => Ok(set == Some(false)),
            Err(h @ Halt::Halted(_)) => Err(h),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(false),
        }
    }

    /// The set TLC makes of `lazy` where it keeps it lazily, and whether it computes it at once
    fn lazy_val(
        &mut self,
        lazy: LazySet<'a, Env<'a>>,
        id: Option<ExprId>,
        st: &St,
    ) -> R<(SetVal<'a>, CoreVal)> {
        let (op, a, b) = match lazy {
            LazySet::Filter { base, pred, frames } => {
                let base = self.form_val(base, st)?;
                let at_once = self.reducible(&base, id)?;
                let set = SetVal::Filter {
                    base: Box::new(base),
                    pred,
                    env: frames,
                    from: Source::Unknown,
                };
                return Ok((set, at_once));
            }
            LazySet::BigUnion {
                sets,
                parts,
                frames,
            } => return self.lazy_big_union(sets, parts, &frames, id, st),
            LazySet::Operation(op, [a, b]) => (op, self.operand_val(a, st)?, b),
        };
        let left = self.reducible(&a, id)?;
        let b = match op {
            SetOp::Union if static_bool(&left) == Some(false) => self.kept_part(b, st)?,
            SetOp::Union | SetOp::Intersect | SetOp::Difference => self.operand_val(b, st)?,
        };
        let right = self.reducible(&b, id)?;
        let at_once = self.at_once(op, [left.clone(), right.clone()])?;
        let set = match op {
            SetOp::Union => {
                let not_left = self.not(left);
                let swapped = self.short(true, not_left, |_| Ok(right))?;
                let parts = vec![a, b];
                SetVal::either(
                    swapped,
                    || SetVal::Union(UnionOrder::Swapped.arrange(parts.clone())),
                    || SetVal::Union(UnionOrder::Written.arrange(parts.clone())),
                )
            }
            SetOp::Intersect => SetVal::Intersect(Box::new(a), Box::new(b)),
            SetOp::Difference => SetVal::Difference(Box::new(a), Box::new(b)),
        };
        Ok((set, at_once))
    }

    /// The set of an operand whose `Reducible` test decides what TLC makes of the operation
    fn operand_val(&mut self, form: SetForm<'a, Env<'a>>, st: &St) -> R<SetVal<'a>> {
        let untold = matches!(&form, SetForm::Value { class, .. } if class.reduces().is_none());
        let set = self.form_val(form, st)?;
        if untold && set.holds_untold() {
            return unsupported(
                DeclineRule::LazyValue,
                "an operand of a set operation whose lazy TLC form the syntax does not tell",
            );
        }
        Ok(set)
    }

    /// [`Self::lazy_val`] of `UNION sets`, which TLC keeps lazily where one of them is no set
    fn lazy_big_union(
        &mut self,
        sets: &'a [Expr],
        parts: Vec<SetForm<'a, Env<'a>>>,
        env: &Env<'a>,
        id: Option<ExprId>,
        st: &St,
    ) -> R<(SetVal<'a>, CoreVal)> {
        let mut held = Vec::with_capacity(sets.len());
        let mut at_once = self.bool(true);
        for set in sets {
            let form = self.inspected(set, env, st);
            let set = self.form_val(form, st)?;
            let reducible = self.reducible(&set, id)?;
            at_once = self.connect(true, at_once, reducible);
            held.push(set);
        }
        let set = match static_bool(&at_once) {
            Some(false) => self.union_parts(sets, parts, env, st)?,
            Some(true) | None => union(None, held),
        };
        Ok((set, at_once))
    }

    /// Evaluates the operands once and finds which form TLC holds the operation in. Where they
    /// are known to be sets it is the value of its expression, as for any set TLC computes
    fn if_sets(&mut self, form: IfSets<'a, Env<'a>>, st: &St) -> R<SetVal<'a>> {
        let IfSets {
            lazy,
            expr,
            frames: env,
            class,
            fresh,
        } = form;
        let id = Some(expr.id());
        let tested = self.probe(|s| {
            let (lazy, at_once) = s.lazy_val(lazy, id, st)?;
            Ok(match static_bool(&at_once) {
                Some(true) => Trial::Proof(None),
                Some(false) | None => Trial::Kept(Some((lazy, at_once))),
            })
        });
        let (lazy, at_once) = match tested {
            Ok(Some(tested)) => tested,
            Ok(None) if class.reduces().is_none() => {
                let set = self.value(expr, &env, st)?;
                return Ok(self.computed_set(expr, &env, set, st));
            }
            Err(h @ Halt::Halted(_)) => return Err(h),
            Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                let whole = SetForm::Value {
                    expr,
                    frames: env,
                    class,
                };
                return self.form_val(whole, st);
            }
        };
        let lazy = match fresh {
            true => SetVal::Sourced(Box::new(lazy)),
            false => lazy,
        };
        if class.reduces() == Some(false) || static_bool(&at_once) == Some(false) {
            return Ok(lazy);
        }
        let set = self.cond(
            at_once.clone(),
            |s| s.value(expr, &env, st),
            |s| s.op(s.tree.set(Vec::new()), id).map(CoreVal::Static),
        )?;
        let set = self.computed_set(expr, &env, set, st);
        Ok(SetVal::either(at_once, || set, || lazy))
    }

    /// The set `value` of `expr`, which TLC computes at once
    fn computed_set(
        &mut self,
        expr: &'a Expr,
        env: &Env<'a>,
        value: CoreVal,
        st: &St,
    ) -> SetVal<'a> {
        match self.computed_val(st, expr, env, &value) {
            true => SetVal::Value(value),
            false => SetVal::Doubtful(Box::new(SetVal::Value(value))),
        }
    }
}
