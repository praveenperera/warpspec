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

use std::collections::HashSet;

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, Startup};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, LetGroup, LocalSlot, OpId};
use warpspec_value::canon::{
    CanonValue, Lockstep, Name, Node, OpError, RankedFields, Reader, WalkEnd, ops,
};

use super::builtin::holds_set;
use super::env::{
    Bound, Callable, Env, Scoped, Source, let_frame_untracked, lookup, push_untracked,
    push_untracked_from, track_env,
};
use super::value::Demand;
use super::varying::varies;
use super::{
    Halt, MAX_UNROLL, R, Raising, Spec, St, members, model_member, sorts, static_bool, static_int,
    too_large, unsupported,
};
use crate::pipeline::analysis::{
    Application, LazyForm, MAX_SET_BITS, MemberShape, OperatorCall, Origin, SetClass, Shape,
    ShapeFrames, ShapeId, UnionOrder, application, computed, lists_tuples, member_shape, set_form,
};
use crate::pipeline::core_ir::{
    ArenaOp, Bound as PlanBound, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End,
    FoldPlan, FoldSource, IterPlan, SetExpr, SetOp, SetSource, Sort, Stmt, stmts_need_runtime,
};
use crate::pipeline::lower::rep::{layout_has_bitset, layout_lists_integers};
use crate::pipeline::types::DeclineReason;
use warpspec_lir::budget::{NODE_LIMIT, NodeBudget};

/// Most members a register has room for of a set no stored form bounds
const UNSIZED_ROOM: u32 = 64;

/// Largest finite element universe probed to precompute a constant bitmask for a filter or
/// subset test
const MASK_UNIVERSE_LIMIT: usize = 512;

/// Isolated node budget for one speculative constant-mask probe so a complex or failing
/// predicate never burns the enclosing compilation's `NODE_LIMIT`
const FOLD_TRIAL_LIMIT: u64 = 8_192;

/// Cumulative node cap across all speculative constant-mask probes in one specialization run
const FOLD_TOTAL_LIMIT: u64 = 65_536;

/// The members `x' \in S` assigns, in TLC's order
pub(super) enum Stream {
    /// Known at compile time, repeats included
    Static(Vec<CanonValue>),
    /// A set known only at run time, whose members a loop visits in TLC's order
    Dynamic(CoreVal),
    /// A lazy union enumerates its two streams without deduplicating their overlap
    Concat(Box<[Stream; 2]>),
}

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
        let args = args.iter().map(|a| {
            Bound::Lazy(Scoped {
                expr: a,
                env: caller.clone(),
            })
        });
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

    fn updated(&self, e: &'a Expr, at: &Self) -> Self {
        push_untracked_from(
            self,
            Vec::new(),
            Source::PartOf(Scoped {
                expr: e,
                env: at.clone(),
            }),
        )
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

    fn origin(&self, slot: LocalSlot) -> Origin<'a, Self> {
        if let Some((Bound::Val(v), _)) = lookup(self, slot)
            && !holds_set(&sorts::of(&v))
        {
            return Origin::Settled;
        }
        let mut at = self;
        for _ in 0..slot.depth {
            let Some(f) = at else { return Origin::Unknown };
            at = &f.next;
        }
        match at.as_ref().map(|f| &f.from) {
            Some(Source::Startup) => Origin::Settled,
            Some(Source::MemberOf(scoped)) => Origin::MemberOf(scoped.expr, scoped.env.clone()),
            Some(Source::PartOf(scoped)) => Origin::PartOf(scoped.expr, scoped.env.clone()),
            Some(Source::Unknown) | None => Origin::Unknown,
        }
    }
}

/// The frames the names of `binds` open around `env`, with no values in them
pub(super) fn member_frames<'a>(binds: &'a [Bind], env: &Env<'a>) -> Env<'a> {
    (binds.iter()).fold(env.clone(), |inner, b| inner.members(b, env))
}

/// A set as membership tests it, its parts evaluated
pub(super) enum SetVal<'a> {
    Value(CoreVal),
    /// A set TLC may test in another order, or compute where this tests it by its parts
    Doubtful(Box<SetVal<'a>>),
    Listed(Vec<CoreVal>),
    Nat,
    Int,
    Interval(CoreVal, CoreVal),
    Sequences(Box<SetVal<'a>>),
    Subset(Box<SetVal<'a>>),
    FuncSet(Box<SetVal<'a>>, Box<SetVal<'a>>),
    /// `[a : S, b : T, ...]`, its field sets in their names' rank order
    RecordSet(SetVals<'a>),
    /// A union TLC keeps lazily, which tests its operands in written order
    Union(Vec<SetVal<'a>>),
    Product(Vec<SetVal<'a>>),
    /// `{x \in base : pred}` over a proven lazy base, tested one member at a time
    Filter {
        base: Box<SetVal<'a>>,
        pred: &'a Expr,
        env: Env<'a>,
    },
}

/// The field sets of a record set in their names' rank order
type SetVals<'a> = RankedFields<SetVal<'a>>;

/// The field names a record candidate may have
enum RecordNames {
    /// Always these
    One(RankedFields<()>),
    /// One of these, which its domain tells at run time
    Any(Vec<RankedFields<()>>),
    /// The value has no record form known here
    Unknown,
}

/// What a lazy `\cap`, `\` or filter keeps of the members of the set it enumerates
enum Keep<'a> {
    /// The members of this set
    In(SetVal<'a>),
    /// The members outside this set
    Out(SetVal<'a>),
    /// The members this bound's predicate holds for
    Pred(&'a Bind, &'a Expr, Env<'a>),
}

impl<'a> Spec<'a> {
    /// Each bound's domain, evaluated once in source order, each checked enumerable before
    /// the next is evaluated
    pub(super) fn bind_sets(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<CoreVal>> {
        self.binds_tuples(binds, env)?;
        let mut sets: Vec<CoreVal> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match sets.last() {
                Some(prev) if b.shares_set => prev.clone(),
                Some(_) | None => {
                    let v = match self.kept_domains.get(&b.set.id()) {
                        Some(kept) => CoreVal::Static(kept.clone()),
                        None => self.value(&b.set, env, st)?,
                    };
                    self.enumerable(v, id)?
                }
            };
            sets.push(s);
        }
        Ok(sets)
    }

    /// A decline of a tuple of names bound to a member TLC may hold as a function on `1..n`,
    /// which it refuses to take apart. Only CHOOSE and a function's application convert it
    fn binds_tuples(&self, binds: &'a [Bind], env: &Env<'a>) -> R<()> {
        let mut bounds = binds.iter().filter(|b| b.tuple);
        let refused = bounds.find(|b| !lists_tuples(self.input, &self.facts.forms, &b.set, env));
        match refused {
            Some(b) => Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(b.set.id()),
                why: "a tuple of names bound to what TLC may hold as a function".into(),
            })),
            None => Ok(()),
        }
    }

    /// The domains a quantifier's bounds range over, evaluated as [`Self::bind_sets`] does.
    /// An interval written as `lo..hi` whose bounds are known only at run time, or which is
    /// too long to unroll, is walked without ever being a set, as TLC walks it
    pub(super) fn bind_domains(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<Domain>> {
        self.binds_tuples(binds, env)?;
        let mut domains: Vec<Domain> = Vec::with_capacity(binds.len());
        for b in binds {
            let domain = match (domains.last(), &b.set.kind) {
                (Some(prev), _) if b.shares_set => prev.clone(),
                (_, ExprKind::Builtin(BuiltinId::Range, args)) if args.len() == 2 => {
                    self.charge(1)?;
                    let at = Some(b.set.id());
                    let lo = self.value(&args[0], env, st)?;
                    let hi = self.value(&args[1], env, st)?;
                    self.walked_interval(lo, hi, at)?
                }
                _ => {
                    let v = self.value(&b.set, env, st)?;
                    Domain::Set(self.enumerable(v, id)?)
                }
            };
            domains.push(domain);
        }
        Ok(domains)
    }

    /// `lo..hi`, a set where both bounds are known and few enough members lie between them
    fn walked_interval(&mut self, lo: CoreVal, hi: CoreVal, id: Option<ExprId>) -> R<Domain> {
        let lo = self.integer(lo, FaultCause::EvalError, id)?;
        let hi = self.integer(hi, FaultCause::EvalError, id)?;
        let (Some(l), Some(h)) = (static_int(&lo), static_int(&hi)) else {
            return Ok(Domain::Interval { lo, hi });
        };
        // an empty interval has no members
        let len = (i64::from(h) - i64::from(l) + 1).max(0);
        if usize::try_from(len).map_or(true, |n| n > MAX_UNROLL) {
            return Ok(Domain::Interval { lo, hi });
        }
        let xs = (l..=h).map(|i| self.tree.int(i)).collect();
        self.op(self.tree.set(xs), id)
            .map(|set| Domain::Set(CoreVal::Static(set)))
    }

    /// `v` as a domain TLC can enumerate, its error for one it cannot
    pub(super) fn enumerable(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => {
                self.set_members(c, id)?;
                Ok(v)
            }
            CoreVal::Dynamic(_, Sort::Set(_)) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                unsupported("a bound whose domain's shape varies across states")
            }
            CoreVal::Dynamic(
                _,
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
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

    /// The contexts of bounds over the static `sets`, in TLC's `ContextEnumerator` order (the
    /// first bound varies fastest), each the member of each set
    pub(super) fn contexts(&mut self, sets: &[CanonValue]) -> R<Vec<Vec<CanonValue>>> {
        let dims = sets
            .iter()
            .map(|s| self.set_members(s, None))
            .collect::<R<_>>()?;
        let rows = ops::product_rows(dims, MAX_UNROLL, "the contexts of a bound");
        Ok(self.op(rows, None)?.collect())
    }

    pub(super) fn set_members<'v>(
        &mut self,
        set: &'v CanonValue,
        id: Option<ExprId>,
    ) -> R<&'v [CanonValue]> {
        self.op(ops::set_members(&Reader, set, "enumeration"), id)
    }

    /// `env` with the frames one context of `binds` pushes, each tuple bound destructured now,
    /// TLC's error for a member of another length
    pub(super) fn bind_context(
        &mut self,
        binds: &'a [Bind],
        ctx: &[CanonValue],
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        let mut inner = env.clone();
        for (b, x) in binds.iter().zip(ctx) {
            let slots = self.bind_slots(b, x, id)?;
            inner = self.push_env_from(
                &inner,
                slots,
                Source::MemberOf(Scoped {
                    expr: &b.set,
                    env: env.clone(),
                }),
            );
        }
        Ok(inner)
    }

    fn bind_slots(&mut self, b: &Bind, x: &CanonValue, id: Option<ExprId>) -> R<Vec<Bound<'a>>> {
        if !b.tuple {
            return Ok(vec![Bound::Val(CoreVal::Static(x.clone()))]);
        }
        match super::tuple_parts(x) {
            Some(xs) if xs.len() == b.n as usize => Ok(xs
                .into_iter()
                .map(|c| Bound::Val(CoreVal::Static(c)))
                .collect()),
            Some(_) | None => self.fail(
                FaultCause::EvalError,
                format!("Attempted to bind a tuple of {} names to {x}", b.n),
                id,
            ),
        }
    }

    /// One bound of a loop over `domain` and the member its body reads
    pub(super) fn bound(&mut self, domain: Domain) -> (PlanBound, CoreVal) {
        let sort = match &domain {
            Domain::Set(set) => sorts::elem(&sorts::of(set)),
            Domain::Interval { .. } => Sort::Int,
        };
        let shape = self.member_shape(&domain);
        let elem = self.temp(sort.clone(), shape);
        let x = CoreVal::Dynamic(elem, sort.clone());
        (PlanBound { elem, sort, domain }, x)
    }

    /// The plan of a loop over `domains` and the members its body reads
    pub(super) fn plan(&mut self, domains: Vec<Domain>) -> (IterPlan, Vec<CoreVal>) {
        let (bounds, members) = domains.into_iter().map(|d| self.bound(d)).unzip();
        (IterPlan { bounds }, members)
    }

    /// The environment of a loop's body, each tuple bound taken apart now
    pub(super) fn bind_members(
        &mut self,
        binds: &'a [Bind],
        members: Vec<CoreVal>,
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        let mut inner = env.clone();
        for (b, x) in binds.iter().zip(members) {
            let slots = self.bind_member(b, x, id)?;
            inner = self.push_env_from(
                &inner,
                slots,
                Source::MemberOf(Scoped {
                    expr: &b.set,
                    env: env.clone(),
                }),
            );
        }
        Ok(inner)
    }

    // how TLC holds a set

    /// How TLC holds the set `e` evaluates to
    pub(super) fn form(&self, e: &'a Expr, env: &Env<'a>) -> SetClass {
        set_form(self.input, &self.facts.forms, e, env)
    }

    /// Whether TLC lists the set `e` evaluates to, and every set inside it, canonically
    pub(super) fn computed(&self, e: &'a Expr, env: &Env<'a>) -> bool {
        computed(self.input, &self.facts.forms, e, env)
    }

    /// Whether TLC lists the evaluated value `v` of `e`, and every set inside it, canonically.
    /// A static empty set whose expression is proven TLC-reducible (`SetEnumValue` or
    /// `IntervalValue`) has zero members, so it is listed and contains no unlisted inner sets
    pub(super) fn computed_val(&self, e: &'a Expr, env: &Env<'a>, v: &CoreVal) -> bool {
        self.computed(e, env)
            || (matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()))
                && self.form(e, env).reduces() == Some(true))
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

    /// How many members TLC may list to walk the contexts of `binds` over `sets`
    pub(super) fn listed_contexts(
        &mut self,
        binds: &'a [Bind],
        sets: &[CoreVal],
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Option<u64>> {
        let mut n = Some(1u64);
        for (b, set) in binds.iter().zip(sets) {
            let Some(most) = self.listed_most(set, id)? else {
                return Ok(None);
            };
            // a set TLC keeps may list repeats, no more than its parts listed
            let most = match self.form(&b.set, env).lists_canonically() {
                true => most,
                false => most.max(self.entries),
            };
            n = n.and_then(|n| n.checked_mul(most));
        }
        Ok(n)
    }

    /// The members `x' \in e` assigns, in TLC's order
    pub(super) fn stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        self.charge(1)?;
        if let Some(op) = self.shared_repeats(e, env, 32)? {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: Some(op),
                expr: Some(e.id()),
                why: "walking a constant definition whose set may repeat members: TLC shares \
                      the value and meets each repeat only until some operation builds it in \
                      place"
                    .into(),
            }));
        }
        let Some((e, source)) = self.set_source(e, env, 32)? else {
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
        let class = self.form(e, env);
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
            if !self.narrows_lazily(e, a, class, env)? {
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
            if !self.narrows_lazily(e, &b.set, class, env)? {
                return self.whole_stream(e, env, st);
            }
            let base = self.stream(&b.set, env, st)?;
            if !matches!(&base, Stream::Static(xs) if xs.is_empty())
                && self.facts.effects.at(p.id()).any()
            {
                return unsupported("a filter with effects TLC runs as it enumerates a lazy set");
            }
            self.binds_tuples(std::slice::from_ref(b), env)?;
            return self.kept_stream(base, &Keep::Pred(b, p, env.clone()), st, id);
        }
        self.whole_stream(e, env, st)
    }

    /// A static `UNION inner` whose outer set lists canonically, whose component sets each
    /// enumerate distinct members without repeats, and whose non-empty components are strictly
    /// separated in TLC's order: lazy enumeration then matches canonical order with zero repeats
    fn separated_big_union(
        &mut self,
        inner: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<Stream>> {
        if !self.form(inner, env).lists_canonically() || self.facts.effects.at(inner.id()).any() {
            return Ok(None);
        }
        let Some((src, src_env)) = self.set_source(inner, env, 32)? else {
            return Ok(None);
        };
        let distinct_parts = if let ExprKind::SetMap(body, binds) = &src.kind {
            let inner_env = member_frames(binds, &src_env);
            self.enumerates_distinct(body, &inner_env, 32)?
        } else if let ExprKind::SetEnum(xs) = &src.kind {
            let mut ok = true;
            for x in xs {
                if !self.enumerates_distinct(x, &src_env, 32)? {
                    ok = false;
                    break;
                }
            }
            ok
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
        st: &St,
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
        let swapped = match (self.form(a, env).reduces(), self.form(b, env).reduces()) {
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
        e: &'a Expr,
        base: &'a Expr,
        class: SetClass,
        env: &Env<'a>,
    ) -> R<bool> {
        if class.reduces() == Some(true) || self.enumerates_distinct(base, env, 32)? {
            return Ok(false);
        }
        match class.reduces() {
            Some(false) => Ok(true),
            Some(true) | None => Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(e.id()),
                why: "an assignment from a set TLC may or may not keep lazily over a set that \
                      repeats members, which decides whether it enumerates the repeats"
                    .into(),
            })),
        }
    }

    /// Whether enumerating the set `e` evaluates to yields each member once: TLC normalizes
    /// an enumeration before it enumerates it; a lazy union does not, nor a lazy `\cap`, `\`
    /// or filter of a set that repeats members, and a set whose form the syntax does not tell
    /// is not known to
    pub(super) fn enumerates_distinct(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> R<bool> {
        let Some(next) = depth.checked_sub(1) else {
            return Ok(false);
        };
        let Some((e, env)) = self.set_source(e, env, 32)? else {
            return Ok(false);
        };
        match self.form(e, &env) {
            SetClass::Enumerated | SetClass::Reduced | SetClass::Lazy(LazyForm::Subset) => {
                return Ok(true);
            }
            // TLC walks each field set, factor or range as it enumerates, repeats included
            SetClass::Lazy(LazyForm::Product) => {
                let parts: Vec<&'a Expr> = if let ExprKind::RecordSet(fields) = &e.kind {
                    fields.iter().map(|(_, x)| x).collect()
                } else if let ExprKind::Product(xs) = &e.kind {
                    xs.iter().collect()
                } else if let ExprKind::FuncSet(a, b) = &e.kind {
                    vec![&**a, &**b]
                } else {
                    return Ok(false);
                };
                for part in parts {
                    if !self.enumerates_distinct(part, &env, next)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            SetClass::Lazy(LazyForm::Union | LazyForm::Infinite) => return Ok(false),
            SetClass::Lazy(LazyForm::Intersect | LazyForm::Difference | LazyForm::Filter)
            | SetClass::Unknown => {}
        }
        // TLC enumerates a lazy `\cap` or `\` by its left operand and a filter by its base,
        // and computes them normalized otherwise
        if let ExprKind::Builtin(BuiltinId::Intersect | BuiltinId::SetMinus, args) = &e.kind
            && let [a, _] = args.as_slice()
        {
            return self.enumerates_distinct(a, &env, next);
        }
        if let ExprKind::SetFilter(b, _) = &e.kind {
            return self.enumerates_distinct(&b.set, &env, next);
        }
        Ok(false)
    }

    /// The members of `base` that `keep` admits, in `base`'s order, repeats included. Each
    /// test runs as TLC runs it while it enumerates the lazy set, so only a test this pass
    /// decides with no statement left to run is admitted
    fn kept_stream(
        &mut self,
        base: Stream,
        keep: &Keep<'a>,
        st: &St,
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
            Keep::In(s) => self.member(x, s, st, id),
            Keep::Out(s) => {
                let v = self.member(x, s, st, id)?;
                Ok(self.not(v))
            }
            Keep::Pred(b, p, env) => {
                let benv =
                    self.bind_context(std::slice::from_ref(*b), std::slice::from_ref(m), env, id)?;
                self.truth(p, &benv, st, "a set filter's predicate")
            }
        }
    }

    /// The members of the set `e` evaluates to, in the order TLC enumerates a normalized set
    fn whole_stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        let id = Some(e.id());
        // a set taken out of another value, such as a field or a chosen member, is walked as
        // its operation left it, a lazy union's repeats included
        if self.form(e, env) != SetClass::Lazy(LazyForm::Infinite)
            && !self.enumerates_distinct(e, env, 32)?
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

    /// The constant definition a walk of `e` reaches through the wrappers [`Spec::set_source`]
    /// follows, where its value may enumerate repeats. TLC computes such a definition once and
    /// shares its value, and any use that converts it in place (`Cardinality`, an equality, a
    /// fingerprint, a listing elsewhere in the spec) makes every later walk meet each member
    /// once, which the compiled walk cannot follow; a LET definition is computed again at each
    /// use, so no use builds another's value
    fn shared_repeats(&mut self, e: &'a Expr, env: &Env<'a>, depth: usize) -> R<Option<OpId>> {
        let Some(next) = depth.checked_sub(1) else {
            return Ok(None);
        };
        self.charge(1)?;
        if let ExprKind::Label(x) = &e.kind {
            return self.shared_repeats(x, env, next);
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let inner = self.let_env(g, env);
            return self.shared_repeats(body, &inner, next);
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match lookup(env, *slot) {
                Some((Bound::Lazy(scoped), _)) => {
                    self.shared_repeats(scoped.expr, &scoped.env, next)
                }
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.shared_repeats(&def.body, &at, next)
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => Ok(None),
            };
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
        {
            let def = &self.input.program.ops[*op];
            if def.startup == Startup::Value && !self.enumerates_distinct(e, env, 32)? {
                return Ok(Some(*op));
            }
            if def.params.is_empty() && !def.rec_fn {
                return self.shared_repeats(&def.body, &None, next);
            }
        }
        Ok(None)
    }

    /// Follow transparent wrappers before deciding how TLC enumerates a set. A definition
    /// startup kept is no wrapper: a walk meets the value startup admitted, normalized already,
    /// not the one its body builds
    fn set_source(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> R<Option<(&'a Expr, Env<'a>)>> {
        let Some(next) = depth.checked_sub(1) else {
            return Ok(None);
        };
        self.charge(1)?;
        match &e.kind {
            ExprKind::Label(x) => self.set_source(x, env, next),
            ExprKind::Let(g, body) => {
                let inner = self.let_env(g, env);
                self.set_source(body, &inner, next)
            }
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(scoped), _)) => self.set_source(scoped.expr, &scoped.env, next),
                Some((Bound::Let(def), at))
                    if def.params.is_empty()
                        && !def.recursive
                        && !self.facts.effects.at(def.body.id()).any() =>
                {
                    self.set_source(&def.body, &at, next)
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    Ok(Some((e, env.clone())))
                }
            },
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                let kept = matches!(self.input.startup.memos.get(op.index()), Some(Some(Ok(_))));
                if !kept
                    && def.params.is_empty()
                    && !def.rec_fn
                    && !self.facts.effects.op(*op).any()
                {
                    self.set_source(&def.body, &None, next)
                } else {
                    Ok(Some((e, env.clone())))
                }
            }
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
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
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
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
            | ExprKind::Temporal(..) => Ok(Some((e, env.clone()))),
        }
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
        kind: Collect,
        domains: (&'a [Bind], Vec<CoreVal>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (binds, sets) = domains;
        if kind == Collect::Filter
            && binds.len() == 1
            && sets.len() == 1
            && self.regs.is_none()
            && let Some(folded) =
                self.try_static_filter_mask(&sets[0], &binds[0], body, env, st, id)?
        {
            return Ok(folded);
        }
        let filtered = sets.first().cloned();
        let (plan, members) = self.plan(sets.into_iter().map(Domain::Set).collect());
        let body_in = |s: &mut Self, members: Vec<CoreVal>| {
            let inner = s.bind_members(binds, members, env, id)?;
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
                    return unsupported("a set map without a returning body");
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

    /// `left \subseteq right`, testing each member of `left` against `right` without building
    /// the enclosing powerset or interval. `EnumerableValue.isSubsetEq` walks `left` in the
    /// order it lists it and stops at the first member outside, so that order decides whether
    /// a member outside or a member whose test fails comes first
    pub(super) fn subset_of(
        &mut self,
        left: &'a Expr,
        right: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let left_val = self.value(left, env, st)?;
        let known = self.computed_val(left, env, &left_val);
        let target = self.set_val(right, env, st)?;
        let outer = std::mem::replace(&mut self.unlisted, !known);
        let r = self.order_free(known, id, |s| s.all_members(left_val, &target, st, id));
        self.unlisted = outer;
        r
    }

    /// Runs a speculative constant-mask probe under an isolated per-probe and cumulative node
    /// budget so a declined or over-budget probe never consumes the enclosing compilation's
    /// `NODE_LIMIT` or inflates its unroll counter
    fn fold_trial<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<T>>) -> R<Option<T>> {
        if self.fold_spent >= FOLD_TOTAL_LIMIT {
            return Ok(None);
        }
        self.charge(1)?;
        let remaining = FOLD_TOTAL_LIMIT.saturating_sub(self.fold_spent);
        let limit = FOLD_TRIAL_LIMIT.min(remaining);
        let saved_budget = self.budget;
        let saved_unrolled = self.unrolled;
        let saved_in_fold = self.in_fold_trial;
        let mut local = NodeBudget::default();
        let precharge = NODE_LIMIT.get().saturating_sub(limit);
        let _ = local.charge(precharge);
        self.budget = local;
        self.in_fold_trial = true;
        let res = self.trial(f);
        self.in_fold_trial = saved_in_fold;
        self.budget = saved_budget;
        self.unrolled = saved_unrolled;
        match res {
            Ok(v) => Ok(v),
            Err(Halt::Halted(h)) => Err(Halt::Halted(h)),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
        }
    }

    /// Precomputes a constant intersection mask for `{x \in base : body}` when `base` lowers to a
    /// bitmask over a small finite universe and `body` evaluates purely to a static Boolean for
    /// every possible member of `base`
    fn try_static_filter_mask(
        &mut self,
        base: &CoreVal,
        bind: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let CoreVal::Dynamic(_, Sort::Set(_)) = base else {
            return Ok(None);
        };
        let base_shape = self.shape(base);
        let elem_shape = self.shapes.elem(base_shape);
        if !self.is_bitmask_set(&sorts::of(base)) {
            return Ok(None);
        }
        let Some(universe) = self.shapes.list(elem_shape, MASK_UNIVERSE_LIMIT) else {
            return Ok(None);
        };
        let kept = self.fold_trial(|s| {
            let mut kept = Vec::with_capacity(universe.len());
            for x in &universe {
                s.open();
                let res = s
                    .bind_context(std::slice::from_ref(bind), std::slice::from_ref(x), env, id)
                    .and_then(|inner| s.truth(body, &inner, st, "a set filter's predicate"));
                let stmts = s.close();
                if !stmts.is_empty() {
                    return Ok(None);
                }
                match res {
                    Ok(v) => match static_bool(&v) {
                        Some(true) => kept.push(x.clone()),
                        Some(false) => {}
                        None => return Ok(None),
                    },
                    Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
                    Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(None),
                }
            }
            Ok(Some(kept))
        })?;
        let Some(kept) = kept else {
            return Ok(None);
        };
        if kept.len() == universe.len() {
            return Ok(Some(base.clone()));
        }
        let mask_val = self.op(self.tree.set(kept.clone()), id)?;
        if kept.is_empty() {
            return Ok(Some(CoreVal::Static(mask_val)));
        }
        let mask = CoreVal::Static(mask_val);
        let sort = sorts::join(&sorts::of(base), &sorts::of(&mask));
        let set = self.produce(
            SetSource::Combine(SetOp::Intersect, base.clone(), mask),
            sort,
            id,
        )?;
        if let CoreVal::Dynamic(t, _) = &set {
            let ids: Vec<ShapeId> = kept.iter().map(|v| self.shapes.value(v.clone())).collect();
            let elem = self.shapes.join_all(ids);
            let kept_len = u32::try_from(kept.len()).ok();
            let card = match (self.capacity(base_shape), kept_len) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
            let shape = self.shapes.set(elem, card);
            self.holds(*t, shape);
        }
        Ok(Some(set))
    }

    /// Precomputes a constant membership decision for `left \subseteq target` when every
    /// possible member of `left`'s finite universe tests purely against `target` without
    /// runtime statements, effects, or faults
    fn try_static_all_members(
        &mut self,
        left: &CoreVal,
        target: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let CoreVal::Dynamic(_, Sort::Set(_)) = left else {
            return Ok(None);
        };
        let base_shape = self.shape(left);
        let elem_shape = self.shapes.elem(base_shape);
        let Some(universe) = self.shapes.list(elem_shape, MASK_UNIVERSE_LIMIT) else {
            return Ok(None);
        };
        let bitmask = self.is_bitmask_set(&sorts::of(left));
        let decision = self.fold_trial(|s| {
            let mut kept = if bitmask {
                Vec::with_capacity(universe.len())
            } else {
                Vec::new()
            };
            let mut all_in = true;
            for x in &universe {
                s.open();
                let res = s.member(CoreVal::Static(x.clone()), target, st, id);
                let stmts = s.close();
                if !stmts.is_empty() {
                    return Ok(None);
                }
                match res {
                    Ok(v) => match static_bool(&v) {
                        Some(true) => {
                            if bitmask {
                                kept.push(x.clone());
                            }
                        }
                        Some(false) => {
                            if !bitmask {
                                return Ok(None);
                            }
                            all_in = false;
                        }
                        None => return Ok(None),
                    },
                    Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
                    Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(None),
                }
            }
            Ok(Some((all_in, kept)))
        })?;
        let Some((all_in, kept)) = decision else {
            return Ok(None);
        };
        if all_in {
            return Ok(Some(self.bool(true)));
        }
        let allowed = self.op(self.tree.set(kept), id)?;
        let allowed = CoreVal::Static(allowed);
        let unlisted = self.unlisted;
        self.compared(&sorts::of(left), &sorts::of(&allowed), id, |_| unlisted)?;
        self.subseteq(left.clone(), allowed, id).map(Some)
    }

    /// Whether a set of `sort` lowers to a bitmask (`Rep::Set` or `Rep::Mask`) rather than a
    /// capacity-bounded member array, reading the shared layout rules owned by `lower/rep.rs`
    fn is_bitmask_set(&mut self, sort: &Sort) -> bool {
        let Sort::Set(elem) = sort else {
            return false;
        };
        if sorts::has_dynamic(elem) {
            return false;
        }
        match &**elem {
            Sort::Bool => true,
            Sort::Str => self.input.names.len() <= 64 || layout_has_bitset(self.layout, elem),
            Sort::Model => {
                let models_fit = self.models.as_ref().is_some_and(|m| match m.node() {
                    Node::Set(xs) => xs.len() <= 64,
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => false,
                });
                models_fit || layout_has_bitset(self.layout, elem)
            }
            Sort::Int => {
                self.layout.view.is_none()
                    && !layout_lists_integers(self.layout)
                    && layout_has_bitset(self.layout, elem)
                    && self.int_sets_bounded()
            }
            Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => layout_has_bitset(self.layout, elem),
        }
    }

    /// Whether every integer set shape known so far across state variables and temporaries has a
    /// finite element range within `MAX_SET_BITS`
    fn int_sets_bounded(&mut self) -> bool {
        let shapes: Vec<ShapeId> = self
            .vars
            .iter()
            .chain(self.held.values())
            .copied()
            .collect();
        let mut seen = HashSet::new();
        shapes
            .into_iter()
            .all(|id| self.shape_int_sets_bounded(id, &mut seen))
    }

    fn shape_int_sets_bounded(&mut self, id: ShapeId, seen: &mut HashSet<ShapeId>) -> bool {
        let id = self.shapes.open(id);
        if !seen.insert(id) {
            return true;
        }
        match self.shapes.get(id).clone() {
            Shape::Set { elem, .. } => {
                let elem_id = self.shapes.open(elem);
                match self.shapes.get(elem_id) {
                    Shape::Int(_) => self
                        .shapes
                        .count(elem_id)
                        .is_some_and(|n| n <= MAX_SET_BITS as u64),
                    Shape::Dynamic => false,
                    Shape::Bottom
                    | Shape::Value(_)
                    | Shape::Atoms(_)
                    | Shape::Set { .. }
                    | Shape::Seq { .. }
                    | Shape::Tuple(_)
                    | Shape::Records(_)
                    | Shape::Fun { .. }
                    | Shape::Map { .. } => self.shape_int_sets_bounded(elem_id, seen),
                }
            }
            Shape::Seq { elem, .. }
            | Shape::Fun { range: elem, .. }
            | Shape::Map { range: elem, .. } => self.shape_int_sets_bounded(elem, seen),
            Shape::Tuple(xs) => xs.iter().all(|&x| self.shape_int_sets_bounded(x, seen)),
            Shape::Records(rows) => rows.iter().all(|r| {
                r.0.iter()
                    .all(|(_, s)| self.shape_int_sets_bounded(*s, seen))
            }),
            Shape::Bottom | Shape::Value(_) | Shape::Atoms(_) | Shape::Int(_) | Shape::Dynamic => {
                true
            }
        }
    }

    fn all_members(
        &mut self,
        left: CoreVal,
        target: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let SetVal::Value(v) = target {
            let unlisted = self.unlisted;
            self.compared(&sorts::of(&left), &sorts::of(v), id, |_| unlisted)?;
            return self.subseteq(left, v.clone(), id);
        }
        if self.regs.is_none()
            && let Some(folded) = self.try_static_all_members(&left, target, st, id)?
        {
            return Ok(folded);
        }
        match self.enumerable(left, id)? {
            CoreVal::Static(s) if self.raising == Raising::Unordered => {
                // a member TLC may test before one outside has to be tested too
                let mut ok = self.bool(true);
                for x in self.set_members(&s, id)? {
                    let inside = self.member(CoreVal::Static(x.clone()), target, st, id)?;
                    ok = self.connect(true, ok, inside);
                }
                Ok(ok)
            }
            CoreVal::Static(s) => {
                let mut ok = self.bool(true);
                for x in self.set_members(&s, id)? {
                    ok = self.short(true, ok, |sp| {
                        sp.member(CoreVal::Static(x.clone()), target, st, id)
                    })?;
                }
                Ok(ok)
            }
            domain @ CoreVal::Dynamic(..) => {
                let (bound, x) = self.bound(Domain::Set(domain));
                let plan = IterPlan {
                    bounds: vec![bound],
                };
                let acc = self.b.fresh_temp(Sort::Bool);
                let inside = CoreVal::Dynamic(acc, Sort::Bool);
                if self.raising == Raising::Unordered {
                    // a member TLC may test before one outside has to be tested too
                    let body = self.looped(|s| {
                        s.block(|s| {
                            let x = s.member(x, target, st, id)?;
                            Ok(s.connect(true, inside.clone(), x))
                        })
                    })?;
                    let plan = FoldPlan::Value {
                        sort: Sort::Bool,
                        seed: self.bool(true),
                        source: FoldSource::Members(plan),
                    };
                    self.b.push(Stmt::Fold { acc, plan, body });
                    return Ok(inside);
                }
                let body = self.looped(|s| s.block(|s| s.member(x, target, st, id)))?;
                self.b.push(Stmt::quantifier(acc, true, plan, body));
                Ok(inside)
            }
        }
    }

    /// The members `x' \subseteq S` assigns: each subset of S
    pub(super) fn subsets(
        &mut self,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Stream> {
        match self.value(s, env, st)? {
            CoreVal::Static(c) => {
                if let Some(n) = members(&c).map(|m| m.len()).filter(|&n| n > 12) {
                    return too_large("SUBSET of a set", Some(n), id);
                }
                let all = ops::subset::<_, OpError>(self.tree, &c);
                let all = self.op(all, id)?;
                Ok(Stream::Static(self.set_members(&all, id)?.to_vec()))
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                let sort = Sort::Set(Box::new(sorts::of(&v)));
                self.produce(SetSource::Power(v), sort, id)
                    .map(Stream::Dynamic)
            }
            v @ CoreVal::Dynamic(_, Sort::Dynamic) => self.whole_power(v, id).map(Stream::Dynamic),
            CoreVal::Dynamic(..) => unsupported("SUBSET of a non-set"),
        }
    }

    /// Whether the value of `x` is in the set `s` denotes, `x` evaluated first and the set's
    /// parts once. A powerset (`SubsetValue.member`) walks `x`'s members in the order TLC
    /// lists them until the first outside its base, as `\subseteq` does
    pub(super) fn member_of(
        &mut self,
        x: &'a Expr,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let id = Some(s.id());
        let shape = member_shape(self.input, s, env.clone());
        self.track_shape(&shape);
        let xv = self.value(x, env, st)?;
        let known = !self.tests_subsets(&shape) || self.computed_val(x, env, &xv);
        let sv = match shape {
            MemberShape::Whole(..) => self.whole_val(s, env, st)?,
            shape @ (MemberShape::Records(_)
            | MemberShape::Union(_)
            | MemberShape::Functions(..)
            | MemberShape::Subsets(_)) => self.shape_val(shape, st)?,
        };
        let unlisted = self.may_be_unlisted(x, env, &xv);
        let outer = std::mem::replace(&mut self.unlisted, unlisted);
        let r = self.order_free(known, id, |s| s.member(xv, &sv, st, id));
        self.unlisted = outer;
        r
    }

    /// Whether testing membership in a set of this shape may enter a powerset anywhere
    pub(super) fn tests_subsets(&self, shape: &MemberShape<'a, Env<'a>>) -> bool {
        match shape {
            MemberShape::Records(fields) => fields.iter().any(|(_, s)| self.tests_subsets(s)),
            MemberShape::Union(parts) => parts.iter().any(|p| self.tests_subsets(p)),
            MemberShape::Functions(d, r) => self.tests_subsets(d) || self.tests_subsets(r),
            MemberShape::Subsets(_) => true,
            MemberShape::Whole(e, at) => self.form(e, at).reduces() != Some(true),
        }
    }

    /// Whether `key` is in the domain `set` of a function applied to it, TLC's error where it
    /// is not
    pub(super) fn in_domain(
        &mut self,
        key: CoreVal,
        set: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<()> {
        let inside = self.member(key, set, st, id)?;
        self.check_inside(inside, id)
    }

    /// The set `e` denotes as membership tests it: by the shape a record product gives it
    /// where membership walks one's fields, otherwise by its own form
    pub(super) fn set_val(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<SetVal<'a>> {
        let shape = member_shape(self.input, e, env.clone());
        self.track_shape(&shape);
        match shape {
            MemberShape::Whole(..) => self.whole_val(e, env, st),
            shape @ (MemberShape::Records(_)
            | MemberShape::Union(_)
            | MemberShape::Functions(..)
            | MemberShape::Subsets(_)) => self.shape_val(shape, st),
        }
    }

    /// Promotes untracked `LET` and argument frames created by `member_shape` to tracked
    /// [`FrameId`]s before `shape_val` specializes expressions inside them
    fn track_shape(&mut self, shape: &MemberShape<'a, Env<'a>>) {
        match shape {
            MemberShape::Records(fields) => {
                for (_, s) in fields {
                    self.track_shape(s);
                }
            }
            MemberShape::Union(parts) => {
                for p in parts {
                    self.track_shape(p);
                }
            }
            MemberShape::Functions(d, r) => {
                self.track_shape(d);
                self.track_shape(r);
            }
            MemberShape::Subsets(base) => self.track_shape(base),
            MemberShape::Whole(_, env) => track_env(&mut self.frames, env),
        }
    }

    fn shape_val(&mut self, shape: MemberShape<'a, Env<'a>>, st: &St) -> R<SetVal<'a>> {
        self.charge(1)?;
        match shape {
            MemberShape::Records(fields) => {
                // TLC evaluates the field sets as written, then ranks them by name
                let mut out = Vec::with_capacity(fields.len());
                for (n, s) in fields {
                    let name = self.ranked_name(self.input.program.names.text(n))?;
                    out.push((name, self.shape_val(s, st)?));
                }
                ranked_set(out)
            }
            MemberShape::Union(parts) => {
                let class = |e: &'a Expr, at: &Env<'a>| self.form(e, at);
                let order = match parts.as_slice() {
                    [a, b] => UnionOrder::of(a.reduces(class), b.reduces(class)),
                    _ => None,
                };
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.shape_val(p, st)?);
                }
                Ok(union(order, out))
            }
            MemberShape::Functions(d, r) => {
                let d = self.shape_val(*d, st)?;
                let r = self.shape_val(*r, st)?;
                Ok(SetVal::FuncSet(Box::new(d), Box::new(r)))
            }
            MemberShape::Subsets(base) => Ok(SetVal::Subset(Box::new(self.shape_val(*base, st)?))),
            MemberShape::Whole(e, env) => self.whole_val(e, &env, st),
        }
    }

    /// The set `e` denotes by its own form
    fn whole_val(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<SetVal<'a>> {
        let id = Some(e.id());
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Seq, args) if args.len() == 1 => Ok(SetVal::Sequences(
                Box::new(self.set_val(&args[0], env, st)?),
            )),
            ExprKind::Builtin(BuiltinId::Nat, args) if args.is_empty() => Ok(SetVal::Nat),
            ExprKind::Builtin(BuiltinId::IntSet, args) if args.is_empty() => Ok(SetVal::Int),
            ExprKind::Builtin(BuiltinId::Range, args) if args.len() == 2 => {
                let lo = self.value(&args[0], env, st)?;
                let lo = self.integer(lo, FaultCause::EvalError, id)?;
                let hi = self.value(&args[1], env, st)?;
                let hi = self.integer(hi, FaultCause::EvalError, id)?;
                Ok(SetVal::Interval(lo, hi))
            }
            ExprKind::Builtin(BuiltinId::Subset, args) if args.len() == 1 => {
                Ok(SetVal::Subset(Box::new(self.set_val(&args[0], env, st)?)))
            }
            ExprKind::FuncSet(d, r) => {
                let d = self.set_val(d, env, st)?;
                // evaluate a listed range once, without packing a temporary set whose
                // members need not occur in any stored set's universe
                let r = if let ExprKind::SetEnum(xs) = &r.kind {
                    let values = xs
                        .iter()
                        .map(|x| self.value(x, env, st))
                        .collect::<R<Vec<_>>>()?;
                    if values.iter().all(|v| matches!(v, CoreVal::Static(_))) {
                        SetVal::Value(self.make_set(values, Some(r.id()))?)
                    } else {
                        if !self.needs_arena(&values.iter().collect::<Vec<_>>()) {
                            self.member_sort(&values, Some(r.id()))?;
                        }
                        SetVal::Listed(values)
                    }
                } else {
                    self.set_val(r, env, st)?
                };
                Ok(SetVal::FuncSet(Box::new(d), Box::new(r)))
            }
            ExprKind::RecordSet(fs) => {
                // TLC evaluates the field sets as written, then ranks them by name
                let mut out = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    let name = self.ranked_name(self.input.program.names.text(*n))?;
                    out.push((name, self.set_val(x, env, st)?));
                }
                ranked_set(out)
            }
            ExprKind::Product(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.set_val(p, env, st)?);
                }
                Ok(SetVal::Product(out))
            }
            // a union TLC keeps lazily tests its operands in the order it keeps them; one it
            // computes is tested as its value
            ExprKind::Builtin(BuiltinId::Union, args) if args.len() == 2 => {
                let class = self.form(e, env).reduces();
                if class == Some(true) {
                    return Ok(SetVal::Value(self.value(e, env, st)?));
                }
                let of = |x: &'a Expr| self.form(x, env).reduces();
                let order = UnionOrder::of(of(&args[0]), of(&args[1]));
                let a = self.set_val(&args[0], env, st)?;
                let b = self.set_val(&args[1], env, st)?;
                Ok(union(order.filter(|_| class.is_some()), vec![a, b]))
            }
            // a filter over a set TLC computes is computed whole
            ExprKind::SetFilter(b, p)
                if !b.tuple && self.form(&b.set, env).reduces() == Some(false) =>
            {
                let base = self.set_val(&b.set, env, st)?;
                Ok(SetVal::Filter {
                    base: Box::new(base),
                    pred: p,
                    env: env.clone(),
                })
            }
            ExprKind::Label(x) => self.set_val(x, env, st),
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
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
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::Record(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => {
                let val = self.value(e, env, st)?;
                let known = self.computed_val(e, env, &val);
                let set = SetVal::Value(val);
                // a set TLC keeps tests a member by its parts, in an order its value loses
                Ok(match known {
                    true => set,
                    false => SetVal::Doubtful(Box::new(set)),
                })
            }
        }
    }

    fn member(&mut self, x: CoreVal, s: &SetVal<'a>, st: &St, id: Option<ExprId>) -> R<CoreVal> {
        if self.regs.is_some() || matches!(s, SetVal::Value(_)) {
            return self.member_inner(x, s, st, id);
        }
        let mark = self.b.mark();
        self.open();
        let r = self.member_inner(x, s, st, id);
        if let Ok(ref v) = r
            && static_bool(v).is_some()
            && stmts_pure(self.b.top_stmts())
        {
            self.close();
            self.forget(mark);
            return r;
        }
        self.merge_scope();
        r
    }

    fn member_inner(
        &mut self,
        x: CoreVal,
        s: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.charge(1)?;
        match s {
            SetVal::Value(set) => {
                if self.unlisted {
                    self.tested(&x, set, id)?;
                }
                self.contains(x, set.clone(), id)
            }
            SetVal::Doubtful(set) => {
                let outer = std::mem::replace(&mut self.unlisted, true);
                let r = self.order_free(false, id, |s| s.member(x, set, st, id));
                self.unlisted = outer;
                r
            }
            SetVal::Listed(values) => {
                let mut found = self.bool(false);
                for v in values {
                    let unlisted = self.unlisted;
                    self.compared(&sorts::of(&x), &sorts::of(v), id, |_| unlisted)?;
                    found = self.short(false, found, |s| s.eq(x.clone(), v.clone(), id))?;
                }
                Ok(found)
            }
            SetVal::Nat | SetVal::Int if varies(&x) => self.unless_model(&x.clone(), id, |sp| {
                let label = "Attempted to check if a value that is no integer is in Nat or Int";
                let x = sp.of_kind(x, Sort::Int, (FaultCause::ModuleError, label.into()), id);
                sp.member(x, s, st, id)
            }),
            SetVal::Nat | SetVal::Int => {
                let Some(i) = self.int_member(&x, FaultCause::ModuleError, id)? else {
                    return Ok(self.bool(false));
                };
                match s {
                    SetVal::Nat => {
                        let zero = CoreVal::Static(self.tree.int(0));
                        self.compare(CoreBinOp::Ge, i, zero, id)
                    }
                    SetVal::Int
                    | SetVal::Interval(..)
                    | SetVal::Value(_)
                    | SetVal::Doubtful(_)
                    | SetVal::Listed(_)
                    | SetVal::Sequences(_)
                    | SetVal::Subset(_)
                    | SetVal::FuncSet(..)
                    | SetVal::Union(_)
                    | SetVal::RecordSet(_)
                    | SetVal::Product(_)
                    | SetVal::Filter { .. } => Ok(self.bool(true)),
                }
            }
            SetVal::Interval(lo, hi) => {
                // TLC's IntervalValue.member returns FALSE for any value when hi < lo
                let non_empty = self.compare(CoreBinOp::Le, lo.clone(), hi.clone(), id)?;
                if varies(&x) {
                    return self.short(true, non_empty, |sp| {
                        sp.unless_model(&x.clone(), id, |sp| {
                            let label =
                                "Attempted to check if a value that is no integer is in an interval";
                            let error = (FaultCause::EvalError, label.into());
                            let x = sp.of_kind(x, Sort::Int, error, id);
                            sp.member(x, s, st, id)
                        })
                    });
                }
                self.short(true, non_empty, |s| {
                    let Some(i) = s.int_member(&x, FaultCause::EvalError, id)? else {
                        return Ok(s.bool(false));
                    };
                    let ge = s.compare(CoreBinOp::Ge, i.clone(), lo.clone(), id)?;
                    let le = s.compare(CoreBinOp::Le, i, hi.clone(), id)?;
                    Ok(s.connect(true, ge, le))
                })
            }
            SetVal::Sequences(base) => {
                if let CoreVal::Static(v) = &x
                    && let Node::Seq(xs) = v.node()
                {
                    let mut ok = self.bool(true);
                    for x in xs {
                        let x = CoreVal::Static(x.clone());
                        ok = self.short(true, ok, |s| s.member(x, base, st, id))?;
                    }
                    return Ok(ok);
                }
                if varies(&x) && sorts::of(&x) == Sort::Dynamic {
                    // a model value or string is no sequence, which TLC answers in ways of its own
                    return self.raising(self.raising.entry(), |s| s.whole_seq(x, base, st, id));
                }
                if !matches!(sorts::of(&x), Sort::Seq(_)) {
                    return unsupported("a Seq membership test on a value without a sequence sort");
                }
                let domain = self.domain(x.clone(), id)?;
                let (bound, i) = self.bound(Domain::Set(domain));
                let plan = IterPlan {
                    bounds: vec![bound],
                };
                let acc = self.b.fresh_temp(Sort::Bool);
                let body = self.looped(|s| {
                    s.block(|s| {
                        let v = s.apply(x, i, id)?;
                        s.member(v, base, st, id)
                    })
                })?;
                self.b.push(Stmt::quantifier(acc, true, plan, body));
                Ok(CoreVal::Dynamic(acc, Sort::Bool))
            }
            SetVal::Subset(base) => match (&x, sorts::of(&x)) {
                (CoreVal::Static(c), _) if members(c).is_none() => self.fail(
                    FaultCause::EvalError,
                    format!("Attempted to check if the value {c} is in a powerset"),
                    id,
                ),
                (_, Sort::Set(_) | Sort::Dynamic) | (CoreVal::Static(_), _) => {
                    self.all_members(x, base, st, id)
                }
                (CoreVal::Dynamic(..), _) => {
                    unsupported("membership in a powerset of a value that may be no set")
                }
            },
            SetVal::FuncSet(d, r) => {
                let dom = match &**d {
                    SetVal::Value(dom) => dom.clone(),
                    // an interval equals the enumeration of its members
                    SetVal::Interval(lo, hi) => self.interval(lo, hi, id)?,
                    SetVal::Doubtful(_)
                    | SetVal::Listed(_)
                    | SetVal::Nat
                    | SetVal::Int
                    | SetVal::Sequences(_)
                    | SetVal::Subset(_)
                    | SetVal::FuncSet(..)
                    | SetVal::Union(_)
                    | SetVal::RecordSet(_)
                    | SetVal::Product(_)
                    | SetVal::Filter { .. } => {
                        return unsupported("a function set over a domain TLC keeps lazily");
                    }
                };
                let keys = match &dom {
                    CoreVal::Static(c) => match members(c) {
                        Some(keys) => Some(keys),
                        None => {
                            return self.fail(
                                FaultCause::EvalError,
                                format!("the domain {c} of a function set is no set"),
                                id,
                            );
                        }
                    },
                    CoreVal::Dynamic(..) => None,
                };
                if matches!(&x, CoreVal::Dynamic(_, Sort::Dynamic)) {
                    return self.unless_model(&x, id, |s| {
                        let have = s.domain(x.clone(), id)?;
                        let same = s.eq(have, dom.clone(), id)?;
                        s.short(true, same, |s| s.ranged(&x, keys, dom.clone(), r, st, id))
                    });
                }
                if !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                let have = self.domain(x.clone(), id)?;
                let dom_ok = self.eq(have, dom.clone(), id)?;
                let Some(keys) = keys else {
                    return self
                        .short(true, dom_ok, |s| s.ranged(&x, None, dom.clone(), r, st, id));
                };
                self.short(true, dom_ok, |s| {
                    let mut acc = s.bool(true);
                    for k in keys {
                        acc = s.short(true, acc, |s| {
                            let v = s.apply(x.clone(), CoreVal::Static(k), id)?;
                            s.member(v, r, st, id)
                        })?;
                    }
                    Ok(acc)
                })
            }
            SetVal::Union(parts) => {
                // SetCupValue.member tests its operands in order, stopping at one that holds
                let mut ok = self.bool(false);
                for part in parts {
                    ok = self.short(false, ok, |s| s.member(x.clone(), part, st, id))?;
                }
                Ok(ok)
            }
            SetVal::RecordSet(product) => {
                if matches!(&x, CoreVal::Dynamic(_, Sort::Dynamic)) {
                    return self.unless_model(&x, id, |s| s.whole_record(&x, product, st, id));
                }
                if !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                // TLC calls toRcd before it walks the fields. Canonical sequences lose whether
                // an empty function came from an interval, which cannot convert
                match self.record_names(&x)? {
                    RecordNames::One(names) => self.record_walk(&x, &names, product, st, id),
                    RecordNames::Any(rows) => {
                        // the domain decides which names TLC walks, and the rows' differ
                        let have = self.domain(x.clone(), id)?;
                        self.record_rows(&x, &have, rows, product, st, id)
                    }
                    RecordNames::Unknown => {
                        unsupported("record-set membership without a known record form")
                    }
                }
            }
            SetVal::Product(factors) => match (&x, sorts::of(&x)) {
                (CoreVal::Static(c), _) => match c.node() {
                    Node::Model(_) => match model_member(&x, self.types.typed()) {
                        Some(false) => Ok(self.bool(false)),
                        Some(true) | None => self.model_fault(&x, id),
                    },
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Set(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => match super::tuple_parts(c) {
                        Some(xs) if xs.len() == factors.len() => {
                            let mut acc = self.bool(true);
                            for (elem, f) in xs.into_iter().zip(factors) {
                                acc = self.short(true, acc, |s| {
                                    s.member(CoreVal::Static(elem), f, st, id)
                                })?;
                            }
                            Ok(acc)
                        }
                        Some(_) => Ok(self.bool(false)),
                        None if matches!(
                            c.node(),
                            Node::Fun(kv) if kv.iter().all(|(k, _)| matches!(k.node(), Node::Int(_)))
                        ) =>
                        {
                            // TLC's `SetOfTuplesValue.member` returns FALSE for any function whose
                            // domain is an interval or contains only integers, faulting only on a
                            // non-integer key
                            Ok(self.bool(false))
                        }
                        None => self.fail(
                            FaultCause::EvalError,
                            format!(
                                "Attempted to check if non-tuple {c} is in a Cartesian product"
                            ),
                            id,
                        ),
                    },
                },
                (CoreVal::Dynamic(..), Sort::Tuple(xs)) => {
                    if xs.len() != factors.len() {
                        return Ok(self.bool(false));
                    }
                    let mut acc = self.bool(true);
                    for (i, f) in factors.iter().enumerate() {
                        acc = self.short(true, acc, |s| {
                            let k = CoreVal::Static(s.tree.int(i as i32 + 1));
                            let elem = s.apply(x.clone(), k, id)?;
                            s.member(elem, f, st, id)
                        })?;
                    }
                    Ok(acc)
                }
                (CoreVal::Dynamic(..), Sort::Seq(_)) => {
                    let len = self.bind(CoreExpr::Unary(CoreUnOp::Len, x.clone()), Sort::Int);
                    let want = CoreVal::Static(self.tree.int(factors.len() as i32));
                    let same = self.eq(len, want, id)?;
                    self.short(true, same, |s| {
                        let mut acc = s.bool(true);
                        for (i, f) in factors.iter().enumerate() {
                            acc = s.short(true, acc, |s| {
                                let k = CoreVal::Static(s.tree.int(i as i32 + 1));
                                let elem = s.apply(x.clone(), k, id)?;
                                s.member(elem, f, st, id)
                            })?;
                        }
                        Ok(acc)
                    })
                }
                (CoreVal::Dynamic(..), Sort::Model) => match model_member(&x, self.types.typed()) {
                    Some(false) => Ok(self.bool(false)),
                    Some(true) | None => self.model_fault(&x, id),
                },
                (CoreVal::Dynamic(..), Sort::Dynamic) if self.has_arena() => {
                    self.unless_model(&x, id, |s| {
                        s.raising(s.raising.entry(), |s| {
                            let len = s.length(&x, id)?;
                            let want = s.int(factors.len())?;
                            let same = s.eq(len, want, id)?;
                            s.short(true, same, |s| {
                                let mut acc = s.bool(true);
                                for (i, f) in factors.iter().enumerate() {
                                    let at = s.int(i + 1)?;
                                    acc = s.short(true, acc, |s| {
                                        let part = s.apply(x.clone(), at, id)?;
                                        s.member(part, f, st, id)
                                    })?;
                                }
                                Ok(acc)
                            })
                        })
                    })
                }
                (CoreVal::Dynamic(..), Sort::Function { .. } | Sort::Dynamic) => {
                    unsupported("membership of a function or dynamic value in a Cartesian product")
                }
                (
                    CoreVal::Dynamic(..),
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Set(_)
                    | Sort::Variants(_)
                    | Sort::Record(_),
                ) => self.fail(
                    FaultCause::EvalError,
                    "Attempted to check if a non-tuple is in a Cartesian product".into(),
                    id,
                ),
            },
            SetVal::Filter { base, pred, env } => {
                let inside = self.member(x.clone(), base, st, id)?;
                self.short(true, inside, |s| {
                    let benv = s.push_env(env, vec![Bound::Val(x)]);
                    s.truth(pred, &benv, st, "a set filter's predicate")
                })
            }
        }
    }

    /// Whether every element of the sequence `x`, held whole, is in `base`
    fn whole_seq(
        &mut self,
        x: CoreVal,
        base: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (lo, hi) = (self.int(1)?, self.length(&x, id)?);
        self.every(Domain::Interval { lo, hi }, |s, i| {
            let v = s.apply(x.clone(), i, id)?;
            s.member(v, base, st, id)
        })
    }

    /// Whether `test` holds of every member of `domain`, tested in order up to one it fails
    fn every(
        &mut self,
        domain: Domain,
        test: impl FnOnce(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let (bound, x) = self.bound(domain);
        let bounds = vec![bound];
        let acc = self.b.fresh_temp(Sort::Bool);
        let body = self.looped(|s| s.block(|s| test(s, x)))?;
        self.b
            .push(Stmt::quantifier(acc, true, IterPlan { bounds }, body));
        Ok(CoreVal::Dynamic(acc, Sort::Bool))
    }

    /// Whether the value of `x` at every key of its domain `dom`, listed in `keys` where they
    /// are known, is in `range`
    fn ranged(
        &mut self,
        x: &CoreVal,
        keys: Option<Vec<CanonValue>>,
        dom: CoreVal,
        range: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(keys) = keys else {
            return self.every(Domain::Set(dom), |s, k| {
                let v = s.apply(x.clone(), k, id)?;
                s.member(v, range, st, id)
            });
        };
        let mut acc = self.bool(true);
        for k in keys {
            acc = self.short(true, acc, |s| {
                let v = s.apply(x.clone(), CoreVal::Static(k), id)?;
                s.member(v, range, st, id)
            })?;
        }
        Ok(acc)
    }

    /// Whether the value `x` held whole is in the record set `product`. TLC walks the fields in
    /// order until the names part, so a record of other names fails no test of a field both
    /// have, whose errors stop the run
    fn whole_record(
        &mut self,
        x: &CoreVal,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let fields: Vec<_> = product.iter().map(|(n, s)| (n.clone(), s)).collect();
        let keys = fields
            .iter()
            .map(|(n, _)| self.tree.str(n.clone()))
            .collect::<Result<Vec<_>, _>>();
        let keys = self.op(keys, id)?;
        let names = self.op(self.tree.set(keys.clone()), id)?;
        let have = self.on_arena_or_trap(ArenaOp::Domain, [x.clone()], id)?;
        let names = [have.clone(), CoreVal::Static(names)];
        let here = self.on_arena_or_trap(ArenaOp::Eq, names, id)?;
        self.cond(
            here,
            |s| {
                let mut acc = s.bool(true);
                for (key, (_, want)) in keys.iter().zip(&fields) {
                    acc = s.short(true, acc, |s| {
                        let v = s.apply(x.clone(), CoreVal::Static(key.clone()), id)?;
                        s.member(v, want, st, id)
                    })?;
                }
                Ok(acc)
            },
            |s| {
                s.raising(s.raising.entry(), |s| {
                    for (key, (_, want)) in keys.iter().zip(&fields) {
                        let key = CoreVal::Static(key.clone());
                        let pair = [key.clone(), have.clone()];
                        let held = s.on_arena(ArenaOp::In, pair, id)?;
                        s.short(true, held, |s| {
                            let v = s.apply(x.clone(), key, id)?;
                            s.member(v, want, st, id)
                        })?;
                    }
                    Ok(s.bool(false))
                })
            },
        )
    }

    /// Whether the record `x`, whose domain `have` is one of `rows`, is in the record set
    /// `product`
    fn record_rows(
        &mut self,
        x: &CoreVal,
        have: &CoreVal,
        mut rows: Vec<RankedFields<()>>,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(names) = rows.pop() else {
            return unsupported("record-set membership of a record with no form");
        };
        if rows.is_empty() {
            return self.record_walk(x, &names, product, st, id);
        }
        let keys = names
            .iter()
            .map(|(n, ())| self.tree.str(n.clone()))
            .collect::<Result<Vec<_>, _>>();
        let keys = self.op(keys, id)?;
        let dom = self.op(self.tree.set(keys), id)?;
        let here = self.eq(have.clone(), CoreVal::Static(dom), id)?;
        self.cond(
            here,
            |s| s.record_walk(x, &names, product, st, id),
            |s| s.record_rows(x, have, rows, product, st, id),
        )
    }

    /// Whether the record `x` with the fields `names` is in the record set `product`, tested
    /// field by field in the names' rank order as `SetOfRcdsValue.member` does
    fn record_walk(
        &mut self,
        x: &CoreVal,
        names: &RankedFields<()>,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let walk = product.lockstep(names).map_err(|e| {
            Halt::from(DeclineReason::UnsupportedFeature {
                why: format!("a record-set test TLC cannot rank: {e:?}"),
            })
        })?;
        match walk {
            Lockstep::Lengths => Ok(self.bool(false)),
            Lockstep::Walk { prefix, end } => {
                let mut acc = self.bool(true);
                for pair in prefix {
                    let key = self.op(self.tree.str(pair.name.clone()), id)?;
                    acc = self.short(true, acc, |s| {
                        let v = s.apply(x.clone(), CoreVal::Static(key), id)?;
                        s.member(v, pair.want, st, id)
                    })?;
                }
                match end {
                    WalkEnd::Matched => Ok(acc),
                    // the names part after every field before them held
                    WalkEnd::NameMismatch => self.short(true, acc, |s| Ok(s.bool(false))),
                }
            }
        }
    }

    /// The field names of a record candidate in rank order
    fn record_names(&self, x: &CoreVal) -> R<RecordNames> {
        let ranked = |names: Vec<Name>| match RankedFields::new(
            names.into_iter().map(|n| (n, ())).collect(),
        ) {
            Ok(fields) => Ok(fields),
            Err(e) => unsupported(format!("a record whose fields TLC cannot rank: {e:?}")),
        };
        let names: Vec<_> = match (x, sorts::of(x)) {
            (CoreVal::Static(c), _) => match c.node() {
                Node::Rec(fs) => fs.iter().map(|(n, _)| n.clone()).collect(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Fun(_) => return Ok(RecordNames::Unknown),
            },
            (CoreVal::Dynamic(..), Sort::Record(fs)) => {
                fs.keys().map(|k| self.ranked_name(k)).collect::<R<_>>()?
            }
            (CoreVal::Dynamic(..), Sort::Variants(rows)) => {
                let rows = rows
                    .iter()
                    .map(|fs| ranked(fs.keys().map(|k| self.ranked_name(k)).collect::<R<_>>()?))
                    .collect::<R<Vec<_>>>()?;
                return Ok(RecordNames::Any(rows));
            }
            (
                CoreVal::Dynamic(..),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Function { .. }
                | Sort::Dynamic,
            ) => return Ok(RecordNames::Unknown),
        };
        ranked(names).map(RecordNames::One)
    }

    /// Whether `x` is a value TLC tests against a set of functions: a function, or a model
    /// value an untyped model compares as no member; TLC's error for any other value
    fn function_like(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<bool> {
        match sorts::of(x) {
            Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. } => Ok(true),
            Sort::Model => match model_member(x, self.types.typed()) {
                Some(false) => Ok(false),
                Some(true) | None => self.model_fault(x, id),
            },
            Sort::Dynamic => {
                unsupported("a set-of-functions membership of a value of varying shape")
            }
            Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Set(_) => self.fail(
                FaultCause::EvalError,
                "Attempted to check if a value that is no function is in a set of functions".into(),
                id,
            ),
        }
    }

    /// `x` as an integer to test against `Nat`, `Int` or an interval: none for an untyped
    /// model value, which TLC says is in none of them, and TLC's error for another value, of
    /// `cause`: `Nat` and `Int` are a module's sets, an interval the evaluator's
    fn int_member(
        &mut self,
        x: &CoreVal,
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        match sorts::of(x) {
            Sort::Int => Ok(Some(x.clone())),
            Sort::Model => match model_member(x, self.types.typed()) {
                Some(false) => Ok(None),
                Some(true) | None => self.model_fault(x, id),
            },
            Sort::Dynamic => unsupported("an integer membership of a value of varying shape"),
            Sort::Bottom
            | Sort::Bool
            | Sort::Str
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. } => self.fail(
                cause,
                format!(
                    "Attempted to check if a value of sort {:?} is in a set of integers",
                    sorts::of(x)
                ),
                id,
            ),
        }
    }

    /// TLC's error comparing a typed model value with a value of another kind, or a decline
    /// where whether it is typed is known only at run time
    fn model_fault<T>(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<T> {
        match x {
            CoreVal::Static(c) => self.fail(
                FaultCause::EvalError,
                format!(
                    "Attempted to compare the typed model value {c} with a value of another kind"
                ),
                id,
            ),
            CoreVal::Dynamic(..) => {
                unsupported("a model value that may be typed, compared with another kind")
            }
        }
    }

    /// The value of a filter `{x \in S : P}` computed whole, over a set known at compile
    /// time: every member's predicate evaluated in order
    pub(super) fn filter(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        self.binds_tuples(std::slice::from_ref(b), env)?;
        let set = self.value(&b.set, env, st)?;
        let set = self.enumerable(set, id)?;
        let (one, sets) = (std::slice::from_ref(b), std::slice::from_ref(&set));
        let listed = self.listed_contexts(one, sets, env, id)?;
        self.lists(listed, id)?;
        let CoreVal::Static(set) = set else {
            return self.collect_set(
                Collect::Filter,
                (std::slice::from_ref(b), vec![set]),
                p,
                env,
                st,
                id,
            );
        };
        let ctxs = self.contexts(std::slice::from_ref(&set))?;
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
        for ctx in ctxs {
            let benv = self.bind_context(std::slice::from_ref(b), &ctx, env, id)?;
            let v = self.truth(p, &benv, st, "a set filter's predicate")?;
            let x = ctx.into_iter().next().expect("one bound");
            match static_bool(&v) {
                Some(true) => kept.push(x),
                Some(false) => {}
                None => maybe.push((v, x)),
            }
        }
        let base = self.op(self.tree.set(kept), id)?;
        let mut acc = CoreVal::Static(base);
        let empty = self.op(self.tree.set(Vec::new()), id)?;
        for (c, x) in maybe {
            let one = self.op(self.tree.set(vec![x]), id)?;
            let part = self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
            let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
            acc = self.produce(SetSource::Combine(SetOp::Union, acc, part), sort, id)?;
        }
        Ok(acc)
    }
}

/// A union TLC tests `parts` of in `order`, or in one the syntax does not tell
fn union<'a>(order: Option<UnionOrder>, parts: Vec<SetVal<'a>>) -> SetVal<'a> {
    match order {
        Some(order) => SetVal::Union(order.arrange(parts)),
        None => SetVal::Doubtful(Box::new(SetVal::Union(parts))),
    }
}

/// Field sets ranked as TLC's record product ranks them
fn ranked_set<'a>(fields: Vec<(warpspec_value::canon::Name, SetVal<'a>)>) -> R<SetVal<'a>> {
    match RankedFields::new(fields) {
        Ok(fields) => Ok(SetVal::RecordSet(fields)),
        Err(e) => unsupported(format!(
            "a record product whose fields TLC cannot rank: {e:?}"
        )),
    }
}

/// Whether every statement in `stmts` is a pure, non-failing binding that can be dropped once
/// its enclosing membership test folds to a constant Boolean
fn stmts_pure(stmts: &[Stmt]) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Let {
            def: Def::Expr(expr),
            ..
        } => expr_pure(expr),
        Stmt::Let {
            def: Def::ReadRegister { .. },
            ..
        }
        | Stmt::Check { .. }
        | Stmt::Effect { .. }
        | Stmt::If { .. }
        | Stmt::Fold { .. }
        | Stmt::Witness { .. } => false,
    })
}

fn expr_pure(expr: &CoreExpr) -> bool {
    matches!(
        expr,
        CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(
                CoreUnOp::Not | CoreUnOp::Domain | CoreUnOp::Card | CoreUnOp::Len,
                _,
            )
            | CoreExpr::Binary(
                CoreBinOp::Apply
                    | CoreBinOp::Eq
                    | CoreBinOp::Ne
                    | CoreBinOp::Lt
                    | CoreBinOp::Le
                    | CoreBinOp::Gt
                    | CoreBinOp::Ge
                    | CoreBinOp::In
                    | CoreBinOp::SubsetEq
                    | CoreBinOp::And
                    | CoreBinOp::Or,
                _,
                _,
            )
            | CoreExpr::Select { .. }
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
    )
}
