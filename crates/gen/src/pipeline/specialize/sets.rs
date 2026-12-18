//! Sets where TLC does not simply list them: the domains of bounds and the iteration over
//! them, the stream `x' \in S` assigns from, and membership in a set TLC tests by its
//! definition
//!
//! - Every bound's domain is evaluated once, in source order (a bound that shares the set
//!   before it reuses it), and checked to be enumerable before the next is evaluated, as TLC's
//!   `ContextEnumerator` does; its contexts run with the first bound varying fastest, and a
//!   tuple bound is destructured only when its context is reached.
//! - `x' \in S` assigns the members of S in the order TLC's `elements()` gives them: a union
//!   of two reducible sets normalizes as any set does, one with a single reducible side puts
//!   that side first (repeats included), and one with two lazy sides keeps written order,
//!   while a quantifier ranges over the normalized set.
//! - Membership in `Nat`, `Int`, an interval, `SUBSET`, a function set, a record set or a
//!   filter evaluates the set's parts once, eagerly, and then tests the member against them,
//!   so a range or a field set with effects runs once; a filter over a set TLC reduces (an
//!   enumeration, an interval, a map, or a filter of one) is computed whole first, one over
//!   any other set tests the member alone

#![deny(clippy::wildcard_enum_match_arm)]

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

use super::env::{Bound, Env, let_frame, lookup, push};
use super::{
    Halt, MAX_UNROLL, R, Spec, St, members, model_member, sorts, static_bool, unsupported,
};
use crate::pipeline::core_ir::{
    Bound as PlanBound, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, IterPlan, Sort,
};
use crate::pipeline::types::DeclineReason;

/// The members `x' \in S` assigns, in TLC's order
pub(super) enum Stream {
    /// Known at compile time, repeats included
    Static(Vec<CanonValue>),
    /// A set known only at run time, whose members a loop visits in TLC's order
    Dynamic(CoreVal),
}

/// `env` with one frame per element of `frames`, in order
pub(super) fn push_frames<'a>(env: &Env<'a>, frames: Vec<Vec<Bound<'a>>>) -> Env<'a> {
    frames.into_iter().fold(env.clone(), |en, f| push(&en, f))
}

/// How TLC holds the value a set expression evaluates to, which decides whether a filter over
/// it is computed whole or tested one member at a time
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// An enumeration or interval (TLC's `Reducible` values): a filter over it is computed
    Reducible,
    /// A set TLC keeps lazily: a filter over it tests each member alone
    Lazy,
    /// A value whose form depends on how it was built (a variable, a constant)
    Unknown,
}

/// A set as membership tests it, its parts evaluated
enum SetVal<'a> {
    Value(CoreVal),
    Nat,
    Int,
    Interval(CoreVal, CoreVal),
    Subset(Box<SetVal<'a>>),
    FuncSet(Box<SetVal<'a>>, Box<SetVal<'a>>),
    RecordSet(Vec<(CanonValue, SetVal<'a>)>),
    Product(Vec<SetVal<'a>>),
    /// `{x \in base : pred}` over a proven lazy base, tested one member at a time
    Filter {
        base: Box<SetVal<'a>>,
        pred: &'a Expr,
        env: Env<'a>,
    },
}

/// The parts of a function constructor reached through aliases
pub(super) type LambdaTarget<'a> = (&'a [Bind], &'a Expr, Env<'a>);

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

    /// `v` as a domain TLC can enumerate, its error for one it cannot
    fn enumerable(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => match members(c) {
                Some(_) => Ok(v),
                None => self.fail(
                    FaultCause::EvalError,
                    format!("TLC encountered a non-enumerable quantifier bound\n{c}"),
                    id,
                ),
            },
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
        let mut dims = Vec::with_capacity(sets.len());
        for s in sets {
            let Some(m) = members(s) else {
                return unsupported("a bound over a value that is no set");
            };
            dims.push(m);
        }
        let total = dims
            .iter()
            .try_fold(1usize, |acc, d| acc.checked_mul(d.len()));
        match total {
            Some(n) if n <= MAX_UNROLL => {}
            Some(_) | None => {
                return unsupported("a bound over more members than the specializer unrolls");
            }
        }
        if dims.iter().any(Vec::is_empty) {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        let mut at = vec![0usize; dims.len()];
        loop {
            out.push(at.iter().zip(&dims).map(|(&i, d)| d[i].clone()).collect());
            let mut k = 0;
            loop {
                let Some(i) = at.get_mut(k) else {
                    return Ok(out);
                };
                *i += 1;
                if *i < dims[k].len() {
                    break;
                }
                *i = 0;
                k += 1;
            }
        }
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
    pub(super) fn plan(
        &mut self,
        binds: &'a [Bind],
        sets: Vec<CoreVal>,
        env: &Env<'a>,
    ) -> (IterPlan, Env<'a>) {
        let mut bounds = Vec::with_capacity(binds.len());
        let mut benv = env.clone();
        for set in sets {
            let sort = sorts::elem(&sorts::of(&set));
            let elem = self.b.fresh_temp(sort.clone());
            benv = push(
                &benv,
                vec![Bound::Val(CoreVal::Dynamic(elem, sort.clone()))],
            );
            bounds.push(PlanBound {
                elem,
                sort,
                domain: set,
            });
        }
        (IterPlan { bounds }, benv)
    }

    /// The members `x' \in e` assigns, in TLC's order
    pub(super) fn stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        let id = Some(e.id());
        if let Some((a, b, aenv)) = self.union_of(e, env) {
            // TLC evaluates `\cup`'s left operand before its right, then asks the first side
            // that reduces to take the other: two that reduce make one normalized set; one
            // that reduces goes first in a lazy union (duplicates included); neither keeps
            // written order
            let swapped = match (self.class(a, &aenv), self.class(b, &aenv)) {
                (Class::Reducible, Class::Reducible) => return self.whole_stream(e, env, st),
                (Class::Reducible | Class::Lazy, Class::Lazy) => false,
                (Class::Lazy, Class::Reducible) => {
                    if self.has_effects(a, &aenv) {
                        return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                            op: None,
                            expr: id,
                            why: "an assignment from a union whose lazy left operand has effects \
                                  that may interleave with enumerating the right operand"
                                .into(),
                        }));
                    }
                    true
                }
                (Class::Unknown, Class::Reducible | Class::Lazy | Class::Unknown)
                | (Class::Reducible | Class::Lazy, Class::Unknown) => {
                    return Err(Halt::Decline(DeclineReason::IdentitySensitive {
                        op: None,
                        expr: id,
                        why: "an assignment from a union whose side TLC may or may not hold \
                              reduced, which decides the order it enumerates"
                            .into(),
                    }));
                }
            };
            let x = self.stream(a, &aenv, st)?;
            let y = self.stream(b, &aenv, st)?;
            return match (x, y) {
                (Stream::Static(mut p), Stream::Static(mut q)) => {
                    let out = if swapped {
                        q.extend(p);
                        q
                    } else {
                        p.extend(q);
                        p
                    };
                    if out.len() > MAX_UNROLL {
                        return unsupported("a union too large to unroll");
                    }
                    Ok(Stream::Static(out))
                }
                (
                    Stream::Static(_) | Stream::Dynamic(_),
                    Stream::Static(_) | Stream::Dynamic(_),
                ) => unsupported("an assignment from a union known only at run time"),
            };
        }
        self.whole_stream(e, env, st)
    }

    /// The members of the set `e` evaluates to, in the order TLC enumerates a normalized set
    fn whole_stream(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Stream> {
        let id = Some(e.id());
        let v = self.value(e, env, st)?;
        match self.enumerable(v, id)? {
            CoreVal::Static(c) => {
                let ms = members(&c).unwrap_or_default();
                if ms.len() > MAX_UNROLL {
                    return unsupported(
                        "an assignment from more members than the specializer unrolls",
                    );
                }
                Ok(Stream::Static(ms))
            }
            v @ CoreVal::Dynamic(..) => Ok(Stream::Dynamic(v)),
        }
    }

    /// The operands of a union `e` stands for, through labels, LETs and definitions of no
    /// parameters, with the environment they are written in
    fn union_of(&self, e: &'a Expr, env: &Env<'a>) -> Option<(&'a Expr, &'a Expr, Env<'a>)> {
        self.union_of_at(e, env, 32)
    }

    fn union_of_at(
        &self,
        e: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> Option<(&'a Expr, &'a Expr, Env<'a>)> {
        let next = depth.checked_sub(1)?;
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Union, args) if args.len() == 2 => {
                Some((&args[0], &args[1], env.clone()))
            }
            ExprKind::Label(x) => self.union_of_at(x, env, next),
            ExprKind::Let(g, body) => self.union_of_at(body, &let_frame(g, env), next),
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.union_of_at(x, &xenv, next),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.union_of_at(&def.body, &at, next)
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => None,
            },
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                // a definition with effects did them once at startup, where its value is kept
                if def.params.is_empty() && !def.rec_fn && !self.has_effects(&def.body, &None) {
                    self.union_of_at(&def.body, &None, next)
                } else {
                    None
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
            | ExprKind::Temporal(..) => None,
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
                if members(&c).is_some_and(|m| m.len() > 12) {
                    return unsupported("the subsets of a set too large to unroll");
                }
                let all = ops::subset::<_, OpError>(self.tree, &c);
                let all = self.op(all, FaultCause::EvalError, id)?;
                Ok(Stream::Static(members(&all).unwrap_or_default()))
            }
            CoreVal::Dynamic(..) => unsupported("the subsets of a set known only at run time"),
        }
    }

    /// Whether `x` is in the set `s` denotes, its parts evaluated once
    pub(super) fn member_of(
        &mut self,
        x: CoreVal,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let sv = self.set_val(s, env, st)?;
        self.member(x, &sv, st, Some(s.id()))
    }

    fn set_val(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<SetVal<'a>> {
        let id = Some(e.id());
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Nat, args) if args.is_empty() => Ok(SetVal::Nat),
            ExprKind::Builtin(BuiltinId::IntSet, args) if args.is_empty() => Ok(SetVal::Int),
            ExprKind::Builtin(BuiltinId::Range, args) if args.len() == 2 => {
                let lo = self.value(&args[0], env, st)?;
                let lo = self.integer(lo, id)?;
                let hi = self.value(&args[1], env, st)?;
                let hi = self.integer(hi, id)?;
                Ok(SetVal::Interval(lo, hi))
            }
            ExprKind::Builtin(BuiltinId::Subset, args) if args.len() == 1 => {
                Ok(SetVal::Subset(Box::new(self.set_val(&args[0], env, st)?)))
            }
            ExprKind::FuncSet(d, r) => {
                let d = self.set_val(d, env, st)?;
                let r = self.set_val(r, env, st)?;
                Ok(SetVal::FuncSet(Box::new(d), Box::new(r)))
            }
            ExprKind::RecordSet(fs) => {
                let mut out = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    let name = self.string(*n)?;
                    out.push((name, self.set_val(x, env, st)?));
                }
                Ok(SetVal::RecordSet(out))
            }
            ExprKind::Product(parts) => {
                let mut out = Vec::with_capacity(parts.len());
                for p in parts {
                    out.push(self.set_val(p, env, st)?);
                }
                Ok(SetVal::Product(out))
            }
            ExprKind::Builtin(
                BuiltinId::Union | BuiltinId::Intersect | BuiltinId::SetMinus,
                args,
            ) if args.len() == 2 => match (self.class(&args[0], env), self.class(&args[1], env)) {
                (Class::Reducible, Class::Reducible) => Ok(SetVal::Value(self.value(e, env, st)?)),
                _ => Err(Halt::Decline(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: Some(e.id()),
                    why: "membership in a set combination with a non-reducible operand".into(),
                })),
            },
            ExprKind::Builtin(BuiltinId::BigUnion, args) if args.len() == 1 => {
                Err(Halt::Decline(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: Some(e.id()),
                    why: "membership in a lazy UNION set".into(),
                }))
            }
            ExprKind::SetFilter(b, p) if !b.tuple => match self.class(&b.set, env) {
                Class::Reducible => {
                    let v = self.value(e, env, st)?;
                    Ok(SetVal::Value(v))
                }
                Class::Lazy => {
                    let base = self.set_val(&b.set, env, st)?;
                    Ok(SetVal::Filter {
                        base: Box::new(base),
                        pred: p,
                        env: env.clone(),
                    })
                }
                Class::Unknown => Err(Halt::Decline(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: Some(e.id()),
                    why: "a filter over a set whose form TLC decides".into(),
                })),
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
            | ExprKind::Temporal(..) => Ok(SetVal::Value(self.value(e, env, st)?)),
        }
    }

    /// Whether TLC reduces the set `e` evaluates to (an enumeration, an interval, a map, or a
    /// filter of one), computing a filter over it whole
    pub(super) fn reduces(&self, e: &'a Expr, env: &Env<'a>) -> bool {
        self.class(e, env) == Class::Reducible
    }

    /// How TLC holds the set `e` evaluates to
    fn class(&self, e: &'a Expr, env: &Env<'a>) -> Class {
        self.class_at(e, env, 32)
    }

    fn class_at(&self, e: &'a Expr, env: &Env<'a>, depth: usize) -> Class {
        let Some(next) = depth.checked_sub(1) else {
            return Class::Unknown;
        };
        match &e.kind {
            ExprKind::SetEnum(_) | ExprKind::SetMap(..) => Class::Reducible,
            ExprKind::Builtin(BuiltinId::Range, _) => Class::Reducible,
            ExprKind::SetFilter(b, _) => self.class_at(&b.set, env, next),
            // TLC asks the side that reduces to compute these: `\cup` reduces only when both
            // sides do, `\cap` when either does, and `\` when its left side does
            ExprKind::Builtin(BuiltinId::Union, args) if args.len() == 2 => {
                match (
                    self.class_at(&args[0], env, next),
                    self.class_at(&args[1], env, next),
                ) {
                    (Class::Reducible, Class::Reducible) => Class::Reducible,
                    (Class::Lazy, Class::Reducible | Class::Lazy | Class::Unknown)
                    | (Class::Reducible | Class::Unknown, Class::Lazy) => Class::Lazy,
                    (Class::Reducible | Class::Unknown, Class::Unknown)
                    | (Class::Unknown, Class::Reducible) => Class::Unknown,
                }
            }
            ExprKind::Builtin(BuiltinId::Intersect, args) if args.len() == 2 => {
                match (
                    self.class_at(&args[0], env, next),
                    self.class_at(&args[1], env, next),
                ) {
                    (Class::Reducible, Class::Reducible | Class::Lazy | Class::Unknown)
                    | (Class::Lazy | Class::Unknown, Class::Reducible) => Class::Reducible,
                    (Class::Lazy, Class::Lazy) => Class::Lazy,
                    (Class::Lazy | Class::Unknown, Class::Unknown)
                    | (Class::Unknown, Class::Lazy) => Class::Unknown,
                }
            }
            ExprKind::Builtin(BuiltinId::SetMinus, args) if args.len() == 2 => {
                self.class_at(&args[0], env, next)
            }
            ExprKind::Builtin(
                BuiltinId::Subset
                | BuiltinId::Union
                | BuiltinId::Intersect
                | BuiltinId::SetMinus
                | BuiltinId::BigUnion
                | BuiltinId::Nat
                | BuiltinId::IntSet,
                _,
            )
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_) => Class::Lazy,
            ExprKind::Label(x) => self.class_at(x, env, next),
            ExprKind::Let(g, body) => self.class_at(body, &let_frame(g, env), next),
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.class_at(x, &xenv, next),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.class_at(&def.body, &at, next)
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => Class::Unknown,
            },
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                if def.params.is_empty() && !def.rec_fn {
                    self.class_at(&def.body, &None, next)
                } else {
                    Class::Unknown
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
            | ExprKind::Temporal(..) => Class::Unknown,
        }
    }

    fn member(&mut self, x: CoreVal, s: &SetVal<'a>, st: &St, id: Option<ExprId>) -> R<CoreVal> {
        match s {
            SetVal::Value(set) => self.contains(x, set.clone(), id),
            SetVal::Nat | SetVal::Int => {
                let Some(i) = self.int_member(&x, id)? else {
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
                    | SetVal::Subset(_)
                    | SetVal::FuncSet(..)
                    | SetVal::RecordSet(_)
                    | SetVal::Product(_)
                    | SetVal::Filter { .. } => Ok(self.bool(true)),
                }
            }
            SetVal::Interval(lo, hi) => {
                // TLC's IntervalValue.member returns FALSE for any value when hi < lo
                let non_empty = self.compare(CoreBinOp::Le, lo.clone(), hi.clone(), id)?;
                self.short(true, non_empty, |s| {
                    let Some(i) = s.int_member(&x, id)? else {
                        return Ok(s.bool(false));
                    };
                    let ge = s.compare(CoreBinOp::Ge, i.clone(), lo.clone(), id)?;
                    let le = s.compare(CoreBinOp::Le, i, hi.clone(), id)?;
                    Ok(s.connect(true, ge, le))
                })
            }
            SetVal::Subset(base) => {
                let SetVal::Value(b) = &**base else {
                    return unsupported("membership in the subsets of a set TLC keeps lazily");
                };
                match (&x, sorts::of(&x)) {
                    (CoreVal::Static(c), _) if members(c).is_none() => self.fail(
                        FaultCause::EvalError,
                        format!("Attempted to check if the value {c} is in a powerset"),
                        id,
                    ),
                    (_, Sort::Set(_)) | (CoreVal::Static(_), _) => self.subseteq(x, b.clone(), id),
                    (CoreVal::Dynamic(..), _) => {
                        unsupported("membership in a powerset of a value that may be no set")
                    }
                }
            }
            SetVal::FuncSet(d, r) => {
                let SetVal::Value(dom) = &**d else {
                    return unsupported("a function set over a domain TLC keeps lazily");
                };
                let CoreVal::Static(dom_c) = dom else {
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
            SetVal::RecordSet(fs) => {
                let names: Vec<CanonValue> = fs.iter().map(|(n, _)| n.clone()).collect();
                let dom = self.op(self.tree.set(names), FaultCause::EvalError, id)?;
                if !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                let have = self.domain(x.clone(), id)?;
                let dom_ok = self.eq(have, CoreVal::Static(dom), id)?;
                self.short(true, dom_ok, |s| {
                    let mut acc = s.bool(true);
                    for (n, set) in fs {
                        acc = s.short(true, acc, |s| {
                            let v = s.apply(x.clone(), CoreVal::Static(n.clone()), id)?;
                            s.member(v, set, st, id)
                        })?;
                    }
                    Ok(acc)
                })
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

    /// Whether `x` is a value TLC tests against a set of functions: a function, or a model
    /// value an untyped model compares as no member; TLC's error for any other value
    fn function_like(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<bool> {
        match sorts::of(x) {
            Sort::Seq(_) | Sort::Tuple(_) | Sort::Record(_) | Sort::Function { .. } => Ok(true),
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

    /// `x` as an integer to test against `Nat`, `Int` or an interval: none for an untyped
    /// model value, which TLC says is in none of them, and TLC's error for another value
    fn int_member(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<Option<CoreVal>> {
        match sorts::of(x) {
            Sort::Int => Ok(Some(x.clone())),
            Sort::Model => match model_member(x, self.typed_models) {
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
            | Sort::Record(_)
            | Sort::Function { .. } => self.fail(
                FaultCause::EvalError,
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
        let set = self.value(&b.set, env, st)?;
        let set = self.enumerable(set, id)?;
        let CoreVal::Static(set) = set else {
            return unsupported("a set filter over a set known only at run time");
        };
        let ctxs = self.contexts(std::slice::from_ref(&set))?;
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
        self.set_budget(kept.len() + maybe.len())?;
        let base = self.op(self.tree.set(kept), FaultCause::EvalError, id)?;
        let mut acc = CoreVal::Static(base);
        let empty = self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
        for (c, x) in maybe {
            let one = self.op(self.tree.set(vec![x]), FaultCause::EvalError, id)?;
            let part = self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
            let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
            acc = self
                .b
                .bind(CoreExpr::Binary(CoreBinOp::SetUnion, acc, part), sort);
        }
        Ok(acc)
    }

    /// The function constructor `f` stands for where it is applied, through labels, LETs and
    /// definitions and arguments of no parameters, with the environment it is written in:
    /// TLC applies it without building it, evaluating its body at the one argument
    pub(super) fn lambda_of(
        &self,
        f: &'a Expr,
        env: &Env<'a>,
    ) -> Result<Option<LambdaTarget<'a>>, DeclineReason> {
        self.lambda_of_at(f, env, 32)
    }

    fn lambda_of_at(
        &self,
        f: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> Result<Option<LambdaTarget<'a>>, DeclineReason> {
        let Some(next) = depth.checked_sub(1) else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "function constructor alias chain exceeds specialization depth limit".into(),
            });
        };
        match &f.kind {
            ExprKind::FuncCons(binds, body) if binds.iter().all(|b| !b.tuple) => {
                Ok(Some((binds, body, env.clone())))
            }
            ExprKind::Label(x) => self.lambda_of_at(x, env, next),
            ExprKind::Let(g, body) => self.lambda_of_at(body, &let_frame(g, env), next),
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => {
                let no_args = match &f.kind {
                    ExprKind::CallLocal(_, args) => args.is_empty(),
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
                    | ExprKind::Temporal(..) => true,
                };
                match lookup(env, *slot) {
                    Some((Bound::Lazy(x, xenv), _)) if no_args => self.lambda_of_at(x, &xenv, next),
                    Some((Bound::Let(def), at)) if def.params.is_empty() && no_args => {
                        self.lambda_of_at(&def.body, &at, next)
                    }
                    Some((Bound::Lazy(..) | Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _))
                    | None => Ok(None),
                }
            }
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                let memo = matches!(self.input.startup.memos.get(op.index()), Some(Some(_)));
                if def.params.is_empty() && !def.rec_fn && !memo {
                    self.lambda_of_at(&def.body, &None, next)
                } else {
                    Ok(None)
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
            | ExprKind::Temporal(..) => Ok(None),
        }
    }

    /// The environment of a function constructor's body applied to `args`: its domains
    /// evaluated, then the arguments in `aenv`, each checked in its domain
    pub(super) fn lambda_frames(
        &mut self,
        binds: &'a [Bind],
        fenv: &Env<'a>,
        args: &'a [Expr],
        aenv: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        let doms = self.bind_sets(binds, fenv, st, id)?;
        let mut keys = Vec::with_capacity(args.len());
        for a in args {
            keys.push(self.value(a, aenv, st)?);
        }
        let comps = if binds.len() == 1 {
            match <[CoreVal; 1]>::try_from(keys) {
                Ok([k]) => vec![k],
                Err(ks) => vec![self.make_seq(ks, id)?],
            }
        } else if keys.len() == binds.len() {
            keys
        } else {
            match keys.as_slice() {
                [CoreVal::Static(t)] => match super::tuple_parts(t) {
                    Some(xs) if xs.len() == binds.len() => {
                        xs.into_iter().map(CoreVal::Static).collect()
                    }
                    Some(_) | None => {
                        return self.fail(
                            FaultCause::EvalError,
                            "Attempted to apply a function to an argument not in its domain".into(),
                            id,
                        );
                    }
                },
                _ => return unsupported("a function of several bounds applied to one value"),
            }
        };
        let mut ok = self.bool(true);
        for (c, d) in comps.iter().zip(&doms) {
            let m = self.contains(c.clone(), d.clone(), id)?;
            ok = self.connect(true, ok, m);
        }
        self.check(
            ok,
            FaultCause::EvalError,
            "Attempted to apply a function to an argument not in its domain".into(),
            id,
        )?;
        let frames = comps.into_iter().map(|c| vec![Bound::Val(c)]).collect();
        Ok(push_frames(fenv, frames))
    }
}
