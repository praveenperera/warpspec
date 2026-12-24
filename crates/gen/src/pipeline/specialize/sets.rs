//! Sets where TLC does not simply list them: the domains of bounds and the iteration over
//! them, the stream `x' \in S` assigns from, and membership in a set TLC tests by its
//! definition
//!
//! - Every bound's domain is evaluated once, in source order (a bound that shares the set
//!   before it reuses it), and checked to be enumerable before the next is evaluated, as TLC's
//!   `ContextEnumerator` does; its contexts run with the first bound varying fastest, and a
//!   tuple bound is destructured only when its context is reached.
//! - `x' \in S` assigns the members of S in the order TLC's `elements()` gives them, as the
//!   analysis's [`SetFacts`] say TLC holds S: a set TLC reduces enumerates normalized; a lazy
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

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Entry, Startup};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, LetGroup, LocalSlot, OpId};
use warpspec_value::canon::{
    CanonValue, Lockstep, Name, Node, OpError, RankedFields, Reader, WalkEnd, ops,
};

use super::env::{Bound, Callable, Env, let_frame, lookup, push};
use super::value::Demand;
use super::{
    Halt, MAX_UNROLL, R, Spec, St, members, model_member, sorts, static_bool, static_int,
    too_large, unsupported,
};
use crate::pipeline::analysis::{
    Application, Count, LazyForm, Listing, MemberShape, OperatorCall, SetClass, ShapeFrames,
    UnionOrder, member_shape,
};
use crate::pipeline::core_ir::{
    Bound as PlanBound, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, End, IterPlan,
    SetExpr, SetOp, SetSource, Sort, Stmt,
};
use crate::pipeline::types::DeclineReason;

/// The members `x' \in S` assigns, in TLC's order
pub(super) enum Stream {
    /// Known at compile time, repeats included
    Static(Vec<CanonValue>),
    /// A set known only at run time, whose members a loop visits in TLC's order
    Dynamic(CoreVal),
    /// A lazy union enumerates its two streams without deduplicating their overlap
    Concat(Box<[Stream; 2]>),
}

/// `env` with one frame per element of `frames`, in order
pub(super) fn push_frames<'a>(env: &Env<'a>, frames: Vec<Vec<Bound<'a>>>) -> Env<'a> {
    frames.into_iter().fold(env.clone(), |en, f| push(&en, f))
}

/// The frames a membership shape's sets are specialized in: a LET definition of no arguments
/// and an argument passed unevaluated are aliases the shape follows; a value is not
impl<'a> ShapeFrames<'a> for Env<'a> {
    fn global() -> Self {
        None
    }

    fn let_group(&self, g: &'a LetGroup) -> Self {
        let_frame(g, self)
    }

    fn alias(&self, slot: LocalSlot) -> Option<(&'a Expr, Self)> {
        match lookup(self, slot)? {
            (Bound::Lazy(x, xenv), _) => Some((x, xenv)),
            (Bound::Let(def), at) => def.params.is_empty().then_some((&def.body, at)),
            (Bound::Op(_) | Bound::Val(_), _) => None,
        }
    }
}

/// A set as membership tests it, its parts evaluated
enum SetVal<'a> {
    Value(CoreVal),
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
        let mut sets: Vec<CoreVal> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match sets.last() {
                Some(prev) if b.shares_set => prev.clone(),
                Some(_) | None => {
                    let v = self.value(&b.set, env, st)?;
                    self.enumerable(v, id)?
                }
            };
            sets.push(s);
        }
        Ok(sets)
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
        self.op(self.tree.set(xs), FaultCause::EvalError, id)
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
        Ok(self.op(rows, FaultCause::EvalError, None)?.collect())
    }

    pub(super) fn set_members<'v>(
        &mut self,
        set: &'v CanonValue,
        id: Option<ExprId>,
    ) -> R<&'v [CanonValue]> {
        self.op(
            ops::set_members(&Reader, set, "enumeration"),
            FaultCause::EvalError,
            id,
        )
    }

    /// The frames one context of `binds` pushes, each tuple bound destructured now, TLC's
    /// error for a member of another length
    pub(super) fn bind_frames(
        &mut self,
        binds: &'a [Bind],
        ctx: &[CanonValue],
        id: Option<ExprId>,
    ) -> R<Vec<Vec<Bound<'a>>>> {
        let mut frames = Vec::with_capacity(binds.len());
        for (b, x) in binds.iter().zip(ctx) {
            frames.push(self.bind_slots(b, x, id)?);
        }
        Ok(frames)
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

    /// The plan of a loop over `sets`, none a tuple bound, with the environment its body
    /// reads each member in
    pub(super) fn plan(&mut self, domains: Vec<Domain>, env: &Env<'a>) -> (IterPlan, Env<'a>) {
        let mut bounds = Vec::with_capacity(domains.len());
        let mut benv = env.clone();
        for domain in domains {
            let sort = match &domain {
                Domain::Set(set) => sorts::elem(&sorts::of(set)),
                Domain::Interval { .. } => Sort::Int,
            };
            let elem = self.b.fresh_temp(sort.clone());
            benv = push(
                &benv,
                vec![Bound::Val(CoreVal::Dynamic(elem, sort.clone()))],
            );
            bounds.push(PlanBound { elem, sort, domain });
        }
        (IterPlan { bounds }, benv)
    }

    /// The members `x' \in e` assigns, in TLC's order
    pub(super) fn stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        self.charge(1)?;
        if let Some(op) = self.shared_repeats(e, env, 32)? {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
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
            && let Application::LazyOperator(OperatorCall::Global(op, args)) =
                self.applications.get(e.id(), Entry::Value)?
        {
            let (body, inner) = self.call_frame(&Callable::Global(*op), args, env, &[])?;
            return self.unfold(|s| s.stream(body, &inner, st));
        }
        let class = self.set_facts(e).class;
        if let ExprKind::Builtin(BuiltinId::BigUnion, args) = &e.kind
            && let [arg] = args.as_slice()
        {
            return self.flatten_stream(e, arg, class, env, st);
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
            // each member of `a` is tested in `b` canonically
            if self.set_facts(a).deep_unordered
                && self.tests_subsets(&member_shape(self.input, b, env.clone()))
            {
                return unordered_powerset(id);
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
            if !matches!(&base, Stream::Static(xs) if xs.is_empty()) && self.has_effects(p)? {
                return unsupported("a filter with effects TLC runs as it enumerates a lazy set");
            }
            return self.kept_stream(base, &Keep::Pred(b, p, env.clone()), st, id);
        }
        self.whole_stream(e, env, st)
    }

    /// `UNION arg`: flattened and normalized where TLC flattens it at once; kept lazily over
    /// a normalized enumeration of intervals, each interval's members in order, repeats
    /// between them included
    fn flatten_stream(
        &mut self,
        e: &'a Expr,
        arg: &'a Expr,
        class: SetClass,
        env: &Env<'a>,
        st: &St,
    ) -> R<Stream> {
        let id = Some(e.id());
        let outer = self.set_facts(arg);
        match class.reduces() {
            Some(true) => return self.whole_stream(e, env, st),
            Some(false)
                if outer.class == SetClass::Enumerated
                    && outer.members.class == SetClass::Interval => {}
            Some(false) | None => return unsupported("UNION with unknown enumeration order"),
        }
        // normalize the outer set once, but keep overlaps between its members
        let Stream::Static(sets) = self.whole_stream(arg, env, st)? else {
            return unsupported("UNION known only at run time");
        };
        let mut out = Vec::new();
        for set in sets {
            let Some(xs) = members(&set) else {
                return unsupported("a non-set member of UNION");
            };
            out.extend(xs);
            if out.len() > MAX_UNROLL {
                return too_large("UNION", Some(out.len()), id);
            }
        }
        Ok(Stream::Static(out))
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
            Err(Halt::Decline(DeclineReason::IdentitySensitive {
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
            self.set_facts(a).class.reduces(),
            self.set_facts(b).class.reduces(),
        ) {
            (Some(true) | Some(false), Some(false)) => false,
            (Some(false), Some(true)) => {
                if self.has_effects(a)? {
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
            Some(true) | None => Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(e.id()),
                why: "an assignment from a set TLC may or may not keep lazily over a set that \
                      repeats members, which decides whether it enumerates the repeats"
                    .into(),
            })),
        }
    }

    /// Whether TLC lists the set `e` evaluates to in canonical order, each member once
    /// ([`Listing::Canonical`])
    fn lists_canonically(&mut self, e: &'a Expr, env: &Env<'a>) -> R<bool> {
        Ok(self
            .set_source(e, env, 32)?
            .is_some_and(|(e, _)| self.set_facts(e).listing == Listing::Canonical))
    }

    /// Whether enumerating the set `e` evaluates to yields each member once: TLC normalizes
    /// an enumeration before it enumerates it ([`Listing::Canonical`]); a lazy union does
    /// not, nor a lazy `\cap`, `\` or filter of a set that repeats members, and a set whose
    /// listing depends on what TLC did to it since it was built is not known to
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
        let facts = self.set_facts(e);
        if facts.listing == Listing::Canonical {
            return Ok(true);
        }
        match facts.class {
            SetClass::Enumerated
            | SetClass::Interval
            | SetClass::Reducible
            | SetClass::Lazy(LazyForm::Subset) => {
                return Ok(true);
            }
            // TLC walks each field set, factor or range as it enumerates, repeats included
            SetClass::Lazy(LazyForm::RecordProduct | LazyForm::FunctionSet | LazyForm::Product) => {
                let parts: Vec<&'a Expr> = match &e.kind {
                    ExprKind::RecordSet(fields) => fields.iter().map(|(_, x)| x).collect(),
                    ExprKind::Product(xs) => xs.iter().collect(),
                    ExprKind::FuncSet(a, b) => vec![&**a, &**b],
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
                    | ExprKind::Temporal(..) => return Ok(false),
                };
                for part in parts {
                    if !self.enumerates_distinct(part, &env, next)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            SetClass::Lazy(LazyForm::Union | LazyForm::Flatten | LazyForm::Infinite) => {
                return Ok(false);
            }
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
            self.b.open();
            let r = self.keeps(&m, keep, st, id);
            let stmts = self.b.close();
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
                Err(h @ (Halt::Unreached(_) | Halt::Decline(_))) => return Err(h),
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
            Keep::In(s) => self.wrapped(|sp| sp.member(x, s, st, id)),
            Keep::Out(s) => {
                let v = self.wrapped(|sp| sp.member(x, s, st, id))?;
                Ok(self.not(v))
            }
            Keep::Pred(b, p, env) => {
                let frames =
                    self.bind_frames(std::slice::from_ref(*b), std::slice::from_ref(m), id)?;
                let benv = push_frames(env, frames);
                self.truth(p, &benv, st, "a set filter's predicate")
            }
        }
    }

    /// The members of the set `e` evaluates to, in the order TLC enumerates a normalized set
    fn whole_stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        let id = Some(e.id());
        // a set taken out of another value, such as a field or a chosen member, is walked as
        // its operation left it, a lazy union's repeats included
        if let Some(facts) = self.facts_at(id)
            && facts.class != SetClass::Lazy(LazyForm::Infinite)
            && !self.enumerates_distinct(e, env, 32)?
        {
            return Err(Halt::Decline(DeclineReason::IdentitySensitive {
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
                if ms.len() > MAX_UNROLL {
                    return too_large("an assignment's members", Some(ms.len()), id);
                }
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
            return self.shared_repeats(body, &let_frame(g, env), next);
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.shared_repeats(x, &xenv, next),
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
            ExprKind::Let(g, body) => self.set_source(body, &let_frame(g, env), next),
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.set_source(x, &xenv, next),
                Some((Bound::Let(def), at))
                    if def.params.is_empty()
                        && matches!(self.has_effects(&def.body), Ok(false)) =>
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
                    && self.op_has_effects(*op) == Some(false)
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
        // the solver sees intermediates even where a filter or constraint narrows storage, and
        // a set it never evaluated has no room: its producer declines rather than guess one
        let room = || {
            self.built(id).map(|f| match f.distinct {
                Count::AtMost(n) => u32::try_from(n).unwrap_or(u32::MAX),
                Count::Unknown => u32::MAX,
            })
        };
        let capacity = match &source {
            SetSource::Listed(xs) => u32::try_from(xs.len()).unwrap_or(u32::MAX),
            // the empty set is a member of every powerset
            SetSource::Power(_) => room()?.max(1),
            SetSource::Combine(..) | SetSource::Flatten(_) | SetSource::Comprehension { .. } => {
                room()?
            }
        };
        if capacity as usize > MAX_UNROLL {
            return too_large("a set temporary", Some(capacity as usize), id);
        }
        Ok(self
            .b
            .bind(CoreExpr::Set(Box::new(SetExpr { capacity, source })), sort))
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
        if binds.iter().any(|b| b.tuple) {
            return unsupported("a tuple bound in a set comprehension");
        }
        let (plan, inner) = self.plan(sets.into_iter().map(Domain::Set).collect(), env);
        self.loops += 1;
        let result = self.block(|s| match kind {
            Collect::Filter => s.truth(body, &inner, st, "a set filter's predicate"),
            Collect::Map => s.value(body, &inner, st),
        });
        self.loops -= 1;
        let body = result?;
        let elem = match kind {
            Collect::Filter => plan.bounds[0].sort.clone(),
            Collect::Map => match &body.end {
                End::Yield(v) => self.member_sort(std::slice::from_ref(v), id)?,
                End::If { .. } | End::Raise(_) => {
                    return unsupported("a set map without a returning body");
                }
            },
        };
        self.produce(
            SetSource::Comprehension { kind, plan, body },
            Sort::Set(Box::new(elem)),
            id,
        )
    }

    /// `left \subseteq right`, testing each member of `left` against `right` without building
    /// the enclosing powerset or interval. `EnumerableValue.isSubsetEq` walks `left` in the
    /// order it lists it and stops at the first member outside, so that order decides whether
    /// a member outside or a member whose test fails comes first: a left set listed
    /// canonically is walked in its normalized order, and any other in TLC's own stream order,
    /// repeats included, which [`Self::stream`] follows exactly or declines
    pub(super) fn subset_of(
        &mut self,
        left: &'a Expr,
        right: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // each member is tested canonically, which follows TLC only where no set inside it
        // lists in an order of its own
        let shape = member_shape(self.input, right, env.clone());
        if self.set_facts(left).deep_unordered && self.tests_subsets(&shape) {
            return unordered_powerset(id);
        }
        // TLC reduces `SUBSET A \subseteq SUBSET B` to `A \subseteq B`
        // (`SubsetValue.isSubsetEq`), walking A as it holds it; the powerset walk below meets
        // A's members in that order (as singletons, which a canonical powerset lists in its
        // base's order) only where A lists canonically
        if self.may_be_powerset(right, env)? && !self.powerset_base_canonical(left, env)? {
            return unordered_powerset(id);
        }
        // a set listing each member once in its own order (a product) is still walked in
        // that order, which only the stream follows
        if self.lists_canonically(left, env)? {
            let left = self.value(left, env, st)?;
            let target = self.set_val(right, env, st)?;
            return self.wrapped(|s| s.all_members(left, &target, st, id));
        }
        let members = self.stream(left, env, st)?;
        let target = self.set_val(right, env, st)?;
        self.wrapped(|s| s.each_member(members, &target, st, id))
    }

    /// Whether TLC may hold the set `e` evaluates to as a `SubsetValue`
    fn may_be_powerset(&mut self, e: &'a Expr, env: &Env<'a>) -> R<bool> {
        let Some((e, _)) = self.set_source(e, env, 32)? else {
            return Ok(true);
        };
        Ok(match self.set_facts(e).class {
            SetClass::Lazy(LazyForm::Subset) | SetClass::Unknown => true,
            SetClass::Enumerated
            | SetClass::Interval
            | SetClass::Reducible
            | SetClass::Lazy(
                LazyForm::Union
                | LazyForm::Intersect
                | LazyForm::Difference
                | LazyForm::Filter
                | LazyForm::Flatten
                | LazyForm::RecordProduct
                | LazyForm::FunctionSet
                | LazyForm::Product
                | LazyForm::Infinite,
            ) => false,
        })
    }

    /// Whether the set `e` evaluates to is no `SubsetValue`, or is `SUBSET A` of a base A the
    /// analysis saw listed canonically
    fn powerset_base_canonical(&mut self, e: &'a Expr, env: &Env<'a>) -> R<bool> {
        if !self.may_be_powerset(e, env)? {
            return Ok(true);
        }
        let Some((e, env)) = self.set_source(e, env, 32)? else {
            return Ok(false);
        };
        let class = self.set_facts(e).class;
        if let (ExprKind::Builtin(BuiltinId::Subset, args), SetClass::Lazy(LazyForm::Subset)) =
            (&e.kind, class)
        {
            return Ok(matches!(args.as_slice(), [base] if self.lists_canonically(base, &env)?));
        }
        Ok(false)
    }

    /// Whether every member `members` lists, in that order, is in `target`, stopping at the
    /// first outside
    fn each_member(
        &mut self,
        members: Stream,
        target: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match members {
            Stream::Static(xs) => {
                let mut ok = self.bool(true);
                for x in xs {
                    ok =
                        self.short(true, ok, |sp| sp.member(CoreVal::Static(x), target, st, id))?;
                }
                Ok(ok)
            }
            Stream::Dynamic(left) => self.all_members(left, target, st, id),
            Stream::Concat(_) => {
                unsupported("walking a lazy union with a side known only at run time")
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
            return self.subseteq(left, v.clone(), id);
        }
        match self.enumerable(left, id)? {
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
                let sort = sorts::elem(&sorts::of(&domain));
                let elem = self.b.fresh_temp(sort.clone());
                let x = CoreVal::Dynamic(elem, sort.clone());
                let plan = IterPlan {
                    bounds: vec![PlanBound {
                        elem,
                        sort,
                        domain: Domain::Set(domain),
                    }],
                };
                let acc = self.b.fresh_temp(Sort::Bool);
                self.loops += 1;
                let body = self.block(|s| s.member(x, target, st, id));
                self.loops -= 1;
                self.b.push(Stmt::quantifier(acc, true, plan, body?));
                Ok(CoreVal::Dynamic(acc, Sort::Bool))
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
                let all = self.op(all, FaultCause::EvalError, id)?;
                Ok(Stream::Static(self.set_members(&all, id)?.to_vec()))
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                let sort = Sort::Set(Box::new(sorts::of(&v)));
                self.produce(SetSource::Power(v), sort, id)
                    .map(Stream::Dynamic)
            }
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
        if let MemberShape::Subsets(base) = shape {
            // each member is tested canonically, which follows TLC only where no set inside
            // it lists in an order of its own
            if self.set_facts(x).deep_unordered && self.tests_subsets(&base) {
                return unordered_powerset(id);
            }
            if self.lists_unordered(x, env)? {
                let members = self.stream(x, env, st)?;
                let base = self.shape_val(*base, st)?;
                return self.wrapped(|s| s.each_member(members, &base, st, id));
            }
            let xv = self.value(x, env, st)?;
            let target = SetVal::Subset(Box::new(self.shape_val(*base, st)?));
            return self.member(xv, &target, st, id);
        }
        if self.tests_subsets(&shape) && self.contains_unordered(x) {
            return unordered_powerset(id);
        }
        let xv = self.value(x, env, st)?;
        let sv = match shape {
            MemberShape::Whole(..) => self.whole_val(s, env, st)?,
            shape @ (MemberShape::Records(_)
            | MemberShape::Union(_)
            | MemberShape::Functions(..)
            | MemberShape::Subsets(_)) => self.shape_val(shape, st)?,
        };
        self.member(xv, &sv, st, id)
    }

    /// Whether testing membership in a set of this shape enters a powerset anywhere, as the
    /// analysis's facts of each set tested whole say ([`SetFacts::has_subset`])
    pub(super) fn tests_subsets(&self, shape: &MemberShape<'a, Env<'a>>) -> bool {
        match shape {
            MemberShape::Records(fields) => fields.iter().any(|(_, s)| self.tests_subsets(s)),
            MemberShape::Union(parts) => parts.iter().any(|p| self.tests_subsets(p)),
            MemberShape::Functions(d, r) => self.tests_subsets(d) || self.tests_subsets(r),
            MemberShape::Subsets(_) => true,
            MemberShape::Whole(e, _) => self.set_facts(e).has_subset(),
        }
    }

    /// Whether the analysis saw the set `e` evaluates to listed in an order of its own; a set
    /// it saw listed canonically, or a value that is no set, is not
    fn lists_unordered(&mut self, e: &'a Expr, env: &Env<'a>) -> R<bool> {
        Ok(match self.set_source(e, env, 32)? {
            Some((e, _)) => self
                .facts_at(Some(e.id()))
                .is_some_and(|f| f.listing == Listing::Unordered),
            None => true,
        })
    }

    /// The set `e` denotes as membership tests it: by the shape a record product gives it
    /// where membership walks one's fields, otherwise by its own form
    fn set_val(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<SetVal<'a>> {
        match member_shape(self.input, e, env.clone()) {
            MemberShape::Whole(..) => self.whole_val(e, env, st),
            shape @ (MemberShape::Records(_)
            | MemberShape::Union(_)
            | MemberShape::Functions(..)
            | MemberShape::Subsets(_)) => self.shape_val(shape, st),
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
                let class = |e: &'a Expr| self.set_facts(e).class;
                let order = match parts.as_slice() {
                    [a, b] => UnionOrder::of(a.reduces(class), b.reduces(class)),
                    _ => None,
                };
                let Some(order) = order else {
                    return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                        op: None,
                        expr: None,
                        why: "membership in a union whose operand TLC tests first the analysis \
                              cannot tell"
                            .into(),
                    }));
                };
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.shape_val(p, st)?);
                }
                Ok(SetVal::Union(order.arrange(out)))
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
        let identity = |why: &str| {
            Err(Halt::Decline(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: why.into(),
            }))
        };
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Seq, args) if args.len() == 1 => Ok(SetVal::Sequences(
                Box::new(self.set_val(&args[0], env, st)?),
            )),
            ExprKind::Builtin(BuiltinId::Nat, args) if args.is_empty() => Ok(SetVal::Nat),
            ExprKind::Builtin(BuiltinId::IntSet, args) if args.is_empty() => Ok(SetVal::Int),
            ExprKind::Builtin(BuiltinId::Strings, args) if args.is_empty() => Ok(SetVal::Strings),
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
                        self.member_sort(&values, Some(r.id()))?;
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
                match self.set_facts(e).class.reduces() {
                    Some(true) => Ok(SetVal::Value(self.value(e, env, st)?)),
                    Some(false) => {
                        let reduces = |x: &'a Expr| self.set_facts(x).class.reduces();
                        let Some(order) = UnionOrder::of(reduces(&args[0]), reduces(&args[1]))
                        else {
                            return identity(
                                "membership in a lazy union whose operand TLC tests first the \
                                 analysis cannot tell",
                            );
                        };
                        let a = self.set_val(&args[0], env, st)?;
                        let b = self.set_val(&args[1], env, st)?;
                        Ok(SetVal::Union(order.arrange(vec![a, b])))
                    }
                    None => identity("membership in a union TLC may or may not keep lazily"),
                }
            }
            ExprKind::Builtin(BuiltinId::Intersect | BuiltinId::SetMinus, args)
                if args.len() == 2 =>
            {
                match (
                    self.set_facts(&args[0]).class.reduces(),
                    self.set_facts(&args[1]).class.reduces(),
                ) {
                    (Some(true), Some(true)) => Ok(SetVal::Value(self.value(e, env, st)?)),
                    (Some(true) | Some(false) | None, Some(false) | None)
                    | (Some(false) | None, Some(true)) => {
                        identity("membership in a set combination with a non-reducible operand")
                    }
                }
            }
            // `UNION s` of a state variable tests the members of `s` one by one, which may
            // walk a record product's fields the value alone does not order
            ExprKind::Builtin(BuiltinId::BigUnion, args)
                if args.len() == 1 && matches!(args[0].kind, ExprKind::Var(_)) =>
            {
                if self.set_facts(e).record_fields {
                    return identity(
                        "membership in UNION of a set whose member may walk a record \
                         product's fields",
                    );
                }
                Ok(SetVal::Value(self.value(e, env, st)?))
            }
            ExprKind::Builtin(BuiltinId::BigUnion, args) if args.len() == 1 => {
                identity("membership in a lazy UNION set")
            }
            ExprKind::SetFilter(b, p) if !b.tuple => match self.set_facts(&b.set).class.reduces() {
                Some(true) => {
                    let v = self.value(e, env, st)?;
                    Ok(SetVal::Value(v))
                }
                Some(false) => {
                    let base = self.set_val(&b.set, env, st)?;
                    Ok(SetVal::Filter {
                        base: Box::new(base),
                        pred: p,
                        env: env.clone(),
                    })
                }
                None => identity("a filter over a set whose form TLC decides"),
            },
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
                // a record product reached as a value no shape followed (an evaluated
                // argument, a definition with arguments) loses the order its fields are
                // walked in
                if self.set_facts(e).record_fields {
                    return identity(
                        "membership in a record product reached through a value, whose field \
                         order the test cannot follow",
                    );
                }
                Ok(SetVal::Value(self.value(e, env, st)?))
            }
        }
    }

    /// Whether TLC reduces the set `e` evaluates to (an enumeration, an interval, a map, or a
    /// filter of one), computing a filter over it whole
    pub(super) fn reduces(&self, e: &'a Expr) -> bool {
        self.set_facts(e).class.reduces() == Some(true)
    }

    /// Whether `x` is in `s`. `Nat`, `Int` and `Seq(S)` are Java objects whose test raises an
    /// error of its own, while a set TLC builds of others reports any error of theirs as an
    /// evaluation error
    fn member(&mut self, x: CoreVal, s: &SetVal<'a>, st: &St, id: Option<ExprId>) -> R<CoreVal> {
        match s {
            SetVal::Value(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Interval(..)
            | SetVal::Sequences(_) => self.member_in(x, s, st, id),
            SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::Union(_)
            | SetVal::RecordSet(_)
            | SetVal::Product(_)
            | SetVal::Filter { .. } => self.wrapped(|sp| sp.member_in(x, s, st, id)),
        }
    }

    /// Runs the walk `f` of a set TLC builds of others, which reports any error a member test
    /// raises as an evaluation error
    fn wrapped<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.raising(self.raising.entry(), f)
    }

    fn member_in(&mut self, x: CoreVal, s: &SetVal<'a>, st: &St, id: Option<ExprId>) -> R<CoreVal> {
        self.charge(1)?;
        match s {
            SetVal::Value(set) => self.contains(x, set.clone(), id),
            SetVal::Listed(values) => {
                let mut found = self.bool(false);
                for v in values {
                    found = self.short(false, found, |s| s.eq(x.clone(), v.clone(), id))?;
                }
                Ok(found)
            }
            SetVal::Nat => match self.atom_member(&x, &Sort::Int, FaultCause::ModuleError, id)? {
                Some(i) => {
                    let zero = CoreVal::Static(self.tree.int(0));
                    self.compare(CoreBinOp::Ge, i, zero, id)
                }
                None => Ok(self.bool(false)),
            },
            SetVal::Int => {
                let int = self.atom_member(&x, &Sort::Int, FaultCause::ModuleError, id)?;
                Ok(self.bool(int.is_some()))
            }
            SetVal::Strings => {
                let string = self.atom_member(&x, &Sort::Str, FaultCause::ModuleError, id)?;
                Ok(self.bool(string.is_some()))
            }
            SetVal::Interval(lo, hi) => {
                // TLC's IntervalValue.member returns FALSE for any value when hi < lo
                let non_empty = self.compare(CoreBinOp::Le, lo.clone(), hi.clone(), id)?;
                self.short(true, non_empty, |s| {
                    let Some(i) = s.atom_member(&x, &Sort::Int, FaultCause::EvalError, id)? else {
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
                    return self.each_member(Stream::Static(xs.to_vec()), base, st, id);
                }
                if !matches!(sorts::of(&x), Sort::Seq(_)) {
                    return unsupported("a Seq membership test on a value without a sequence sort");
                }
                let domain = self.domain(x.clone(), id)?;
                let elem = self.b.fresh_temp(Sort::Int);
                let plan = IterPlan {
                    bounds: vec![PlanBound {
                        elem,
                        sort: Sort::Int,
                        domain: Domain::Set(domain),
                    }],
                };
                let acc = self.b.fresh_temp(Sort::Bool);
                self.loops += 1;
                let body = self.block(|s| {
                    let v = s.apply(x, CoreVal::Dynamic(elem, Sort::Int), id)?;
                    s.member(v, base, st, id)
                });
                self.loops -= 1;
                self.b.push(Stmt::quantifier(acc, true, plan, body?));
                Ok(CoreVal::Dynamic(acc, Sort::Bool))
            }
            SetVal::Subset(base) => match (&x, sorts::of(&x)) {
                (CoreVal::Static(c), _) if members(c).is_none() => self.fail(
                    FaultCause::EvalError,
                    format!("Attempted to check if the value {c} is in a powerset"),
                    id,
                ),
                (_, Sort::Set(_)) | (CoreVal::Static(_), _) => self.all_members(x, base, st, id),
                (CoreVal::Dynamic(..), _) => {
                    unsupported("membership in a powerset of a value that may be no set")
                }
            },
            SetVal::FuncSet(d, r) => {
                let dom = match &**d {
                    SetVal::Value(dom) => dom.clone(),
                    // an interval equals the enumeration of its members
                    SetVal::Interval(lo, hi) => self.interval(lo, hi, id)?,
                    SetVal::Listed(_)
                    | SetVal::Nat
                    | SetVal::Int
                    | SetVal::Strings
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
                let CoreVal::Static(dom_c) = &dom else {
                    return unsupported("a function set over a domain known only at run time");
                };
                let Some(keys) = members(dom_c) else {
                    return self.fail(
                        FaultCause::EvalError,
                        format!("the domain {dom_c} of a function set is no set"),
                        id,
                    );
                };
                if !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                let have = self.domain(x.clone(), id)?;
                let dom_ok = self.eq(have, dom.clone(), id)?;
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
                    Node::Model(_) => match model_member(&x, self.typed_models) {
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
                    let len = self
                        .b
                        .bind(CoreExpr::Unary(CoreUnOp::Len, x.clone()), Sort::Int);
                    let want = CoreVal::Static(self.tree.int(factors.len() as i32));
                    let same = self.compare(CoreBinOp::Eq, len, want, id)?;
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
                (CoreVal::Dynamic(..), Sort::Model) => match model_member(&x, self.typed_models) {
                    Some(false) => Ok(self.bool(false)),
                    Some(true) | None => self.model_fault(&x, id),
                },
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
                    let benv = push(env, vec![Bound::Val(x)]);
                    s.truth(pred, &benv, st, "a set filter's predicate")
                })
            }
        }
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
        let keys = self.op(keys, FaultCause::EvalError, id)?;
        let dom = self.op(self.tree.set(keys), FaultCause::EvalError, id)?;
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
            Halt::Decline(DeclineReason::UnsupportedFeature {
                why: format!("a record-set test TLC cannot rank: {e:?}"),
            })
        })?;
        match walk {
            Lockstep::Lengths => Ok(self.bool(false)),
            Lockstep::Walk { prefix, end } => {
                let mut acc = self.bool(true);
                for pair in prefix {
                    let key =
                        self.op(self.tree.str(pair.name.clone()), FaultCause::EvalError, id)?;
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
            Sort::Model => match model_member(x, self.typed_models) {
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

    /// `x` as a value of the sort `want`, to test against `Nat`, `Int`, `STRING` or an interval:
    /// none for an untyped model value, which TLC says is in none of them, and TLC's error of
    /// class `cause` for another value
    fn atom_member(
        &mut self,
        x: &CoreVal,
        want: &Sort,
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        match sorts::of(x) {
            sort if sort == *want => Ok(Some(x.clone())),
            Sort::Model => match model_member(x, self.typed_models) {
                Some(false) => Ok(None),
                Some(true) => self.fail(
                    cause,
                    "Attempted to check if a typed model value is in a set of atoms".into(),
                    id,
                ),
                None => unsupported("a model value that may be typed, compared with another kind"),
            },
            Sort::Dynamic => unsupported("an atom membership of a value of varying shape"),
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. } => self.fail(
                cause,
                format!(
                    "Attempted to check if a value of sort {:?} is in a set of values of sort {want:?}",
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
        lazy: bool,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let set = self.value(&b.set, env, st)?;
        let set = self.enumerable(set, id)?;
        let CoreVal::Static(set) = set else {
            if lazy && self.has_effects(p)? {
                return unsupported("a filter with effects over a set TLC keeps lazily");
            }
            self.built(id)?;
            let set = match self.narrowed(b, p, env, st, &set, id)? {
                Some(Narrowed::Whole(kept)) => return Ok(kept),
                Some(Narrowed::Rest(rest)) => rest,
                None => set,
            };
            return self.collect_set(
                Collect::Filter,
                (std::slice::from_ref(b), vec![set]),
                p,
                env,
                st,
                id,
            );
        };
        self.bounded(id)?;
        let ctxs = self.contexts(std::slice::from_ref(&set))?;
        if lazy && !ctxs.is_empty() && self.has_effects(p)? {
            return unsupported("a filter with effects over a set TLC keeps lazily");
        }
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
        for ctx in ctxs {
            let frames = self.bind_frames(std::slice::from_ref(b), &ctx, id)?;
            let benv = push_frames(env, frames);
            let v = self.truth(p, &benv, st, "a set filter's predicate")?;
            let x = ctx.into_iter().next().expect("one bound");
            match static_bool(&v) {
                Some(true) => kept.push(x),
                Some(false) => {}
                None => maybe.push((v, x)),
            }
        }
        self.built(id)?;
        let base = self.op(self.tree.set(kept), FaultCause::EvalError, id)?;
        let mut acc = CoreVal::Static(base);
        let empty = self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
        for (c, x) in maybe {
            let one = self.op(self.tree.set(vec![x]), FaultCause::EvalError, id)?;
            let part = self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
            let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
            acc = self.produce(SetSource::Combine(SetOp::Union, acc, part), sort, id)?;
        }
        Ok(acc)
    }

    /// `set` without the members the layout lists that `p` rejects whatever the state, whose
    /// tests can neither fail nor perform an effect: one intersection with a constant set
    /// tells them apart, and later code need not consider them. None where that drops nothing
    fn narrowed(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        set: &CoreVal,
        id: Option<ExprId>,
    ) -> R<Option<Narrowed>> {
        let Some(members) = self.b.known_members(set).cloned() else {
            return Ok(None);
        };
        if b.tuple || members.len() > super::MIXED_CONTEXTS || self.has_effects(p)? {
            return Ok(None);
        }
        let mut kept = Vec::with_capacity(members.len());
        let mut certain = true;
        for x in members.iter() {
            let ctx = std::slice::from_ref(x);
            self.b.open();
            let test = self
                .bind_frames(std::slice::from_ref(b), ctx, id)
                .and_then(|frames| {
                    let benv = push_frames(env, frames);
                    self.truth(p, &benv, st, "a set filter's predicate")
                });
            let quiet = !super::value::fails_or_acts(&self.b.close());
            match test.map(|v| static_bool(&v).filter(|_| quiet)) {
                Ok(Some(true)) => kept.push(x.clone()),
                Ok(Some(false)) => {}
                Err(Halt::Decline(_)) => return Ok(None),
                Ok(None) | Err(Halt::Fails(_) | Halt::Unreached(_)) => {
                    // a predicate that reads the state for its first member most likely does
                    // for all of them
                    if std::ptr::eq(x, &members[0]) {
                        return Ok(None);
                    }
                    certain = false;
                    kept.push(x.clone());
                }
            }
        }
        if kept.len() == members.len() {
            return Ok(certain.then(|| Narrowed::Whole(set.clone())));
        }
        let kept = self.op(self.tree.set(kept), FaultCause::EvalError, id)?;
        let source = SetSource::Combine(SetOp::Intersect, set.clone(), CoreVal::Static(kept));
        let rest = self.produce(source, sorts::of(set), id)?;
        Ok(Some(match certain {
            true => Narrowed::Whole(rest),
            false => Narrowed::Rest(rest),
        }))
    }
}

/// A set less the members a filter rejects whatever the state
enum Narrowed {
    /// The predicate holds of every member left
    Whole(CoreVal),
    /// The predicate decides over the members left
    Rest(CoreVal),
}

/// A test that enters a powerset with a value that is or holds a set TLC lists in an order of
/// its own: `SubsetValue.member` walks that set's members in its order, which the canonical
/// test does not follow
pub(super) fn unordered_powerset<T>(id: Option<ExprId>) -> R<T> {
    Err(Halt::Decline(DeclineReason::IdentitySensitive {
        op: None,
        expr: id,
        why: "a powerset test of a value holding a set TLC lists in an order of its own, whose \
              members it walks in that order"
            .into(),
    }))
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
