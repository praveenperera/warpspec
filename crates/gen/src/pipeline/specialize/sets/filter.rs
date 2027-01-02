//! `{x \in S : P}` and the operators that keep some members of a set

use crate::pipeline::DeclineRule;
use std::fmt;
use std::rc::Rc;

use warpspec_lir::budget::NODE_LIMIT;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, OpError, ops};

use super::super::env::Env;
use super::super::{Halt, MAX_UNROLL, Mode, R, Spec, St, Trial, sorts, static_bool};
use super::SetVal;
use super::binds::TupleWidth;
use super::structure::ranked_fields;
use crate::pipeline::analysis::{FuncKind, UnionOrder};
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End, IterPlan, SetOp, SetSource,
    Sort, Stmt,
};

/// The most work the members of one initial filter may take between them
const MEMBER_WORK: u64 = 4 * NODE_LIMIT.get();

/// What becomes of the test of each member a filter meets at compile time
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemberTests {
    /// Each is code of its own
    Unrolled,
    /// Init enumerates more members than code is written for, so each test must have an answer
    /// at compile time
    Decided,
}

impl MemberTests {
    fn of(members: usize, mode: Mode) -> Self {
        match mode {
            Mode::Init if members > MAX_UNROLL => Self::Decided,
            Mode::Init
            | Mode::Next
            | Mode::Witness
            | Mode::WitnessPrime
            | Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => Self::Unrolled,
        }
    }
}

/// Why a filter over more initial members than code is written for has no value at compile time.
/// What its predicate declines for reasons of its own keeps that reason
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FilterDecline {
    /// The test is not one path of scalar operations on members of one sort, or it met a member
    /// it may fail on, so each member needs a walk of its own
    NotScalar,
    /// The walks of the members took more than `limit` steps between them
    TooMuchWork { limit: u64 },
    /// The test of some member reads what only the run knows
    NeedsRuntime,
}

/// The members of a set that a filter keeps, in order, up to one whose test fails
struct Kept {
    members: Vec<CanonValue>,
    failing: Option<CanonValue>,
}

impl fmt::Display for FilterDecline {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotScalar => f.write_str("a large initial filter with non-scalar work"),
            Self::TooMuchWork { limit } => {
                write!(
                    f,
                    "a large initial filter with more than {limit} steps of work"
                )
            }
            Self::NeedsRuntime => f.write_str("a large initial filter with runtime work"),
        }
    }
}

impl From<FilterDecline> for Halt {
    fn from(why: FilterDecline) -> Self {
        Halt::from(DeclineRule::LargeInitialFilter.with_detail(why.to_string()))
    }
}

impl<'a> Spec<'a> {
    /// Filters a reducible set `base` by membership in a lazy or unknown set `target`, keeping
    /// members inside (`keep_in == true`, for `\cap`) or outside (`keep_in == false`, for `\`).
    /// The test of each member runs for these `entries` in turn where they are given
    pub(in crate::pipeline::specialize) fn filter_by_set_val(
        &mut self,
        (base, entries): (CoreVal, Option<Rc<[CoreVal]>>),
        target: &SetVal<'a>,
        keep_in: bool,
        member_kind: FuncKind,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let base = self.enumerable(base, id)?;
        let entries = match (entries, &base) {
            (Some(entries), _) => entries,
            (None, CoreVal::Static(s)) => {
                let ms = self.set_members(s, id)?;
                ms.iter().cloned().map(CoreVal::Static).collect()
            }
            (None, CoreVal::Dynamic(..)) => {
                return self.produce_filter(base, id, |s, x| {
                    let inside = s.member_of_operand(x, target, member_kind, st, id)?;
                    Ok(if keep_in { inside } else { s.not(inside) })
                });
            }
        };
        if entries.is_empty() {
            return Ok(base);
        }
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CoreVal)> = Vec::new();
        for m in entries.iter() {
            let inside = self.member_of_operand(m.clone(), target, member_kind, st, id)?;
            let keep = if keep_in { inside } else { self.not(inside) };
            match (static_bool(&keep), m) {
                (Some(true), CoreVal::Static(m)) => kept.push(m.clone()),
                (Some(false), _) => {}
                (Some(true), CoreVal::Dynamic(..)) | (None, _) => maybe.push((keep, m.clone())),
            }
        }
        let mut acc = CoreVal::Static(self.op(self.tree.set(kept), id)?);
        let empty = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        for (c, m) in maybe {
            let one = self.make_set(vec![m], id)?;
            let part = self.select(c, one, empty.clone())?;
            let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
            acc = self.produce(SetSource::Combine(SetOp::Union, acc, part), sort, id)?;
        }
        Ok(acc)
    }

    /// The members of `set` that `keep` holds for, in a loop over them
    fn produce_filter(
        &mut self,
        set: CoreVal,
        id: Option<ExprId>,
        keep: impl FnOnce(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let (bound, x) = self.bound(Domain::Set(set));
        let elem = bound.sort.clone();
        let plan = IterPlan {
            bounds: vec![bound],
        };
        let body = self.looped(|s| s.block(|s| keep(s, x)))?;
        self.produce(
            SetSource::Comprehension {
                kind: Collect::Filter,
                plan,
                body,
            },
            sorts::set(elem),
            id,
        )
    }

    /// A lazy product enumerated directly by Init never grows a TLC ValueVec. Stream
    /// the rows into the predicate, retaining only the assignments. A failed probe
    /// must leave the original walk in charge of effects and error order.
    pub(in crate::pipeline::specialize) fn product_filter(
        &mut self,
        bind: &'a Bind,
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<Vec<CanonValue>>> {
        let Some((source, at)) = self.unwrap_set_tracked(st, &bind.set, env) else {
            return Ok(None);
        };
        if !matches!(source.kind, ExprKind::Product(_) | ExprKind::RecordSet(_))
            || !self.enumerates_distinct(st, source, &at)
        {
            return Ok(None);
        }
        self.binds_tuples(st, std::slice::from_ref(bind), env)?;
        let id = Some(source.id());
        let result = self.try_fold(|s| {
            let mut parts = Vec::new();
            if let ExprKind::RecordSet(fields) = &source.kind {
                let mut raw = Vec::new();
                for (name, field) in fields {
                    let rank = s.ranked_name(s.input.program.names.text(*name))?;
                    raw.push((rank, (s.string(*name)?, field)));
                }
                parts.extend(ranked_fields(raw)?.iter().map(|(_, pair)| pair.clone()));
            } else if let ExprKind::Product(xs) = &source.kind {
                for (i, x) in xs.iter().enumerate() {
                    let Ok(index) = i32::try_from(i + 1) else {
                        return Ok(None);
                    };
                    parts.push((s.tree.int(index), x));
                }
            }
            let mut keys = Vec::new();
            let mut choices = Vec::new();
            for (key, x) in parts {
                if !s.form(st, x, &at).lists_canonically() {
                    return Ok(None);
                }
                let block = s.block(|s| s.value(x, &at, st))?;
                let End::Yield(CoreVal::Static(v)) = block.end else {
                    return Ok(None);
                };
                if !block.stmts.is_empty() {
                    return Ok(None);
                }
                keys.push(key);
                choices.push(v);
            }
            let factors = choices
                .iter()
                .rev()
                .map(|v| s.set_members(v, id))
                .collect::<R<Vec<_>>>()?;
            // product_rows advances its first coordinate fastest, TLC its last.
            let rows = match ops::product_rows(
                factors,
                super::super::value::INIT_LISTED,
                "an initial product",
            ) {
                Ok(rows) => rows,
                Err(stop) => return Ok(Some(Err(stop))),
            };
            let tree = s.tree;
            let mut members = rows
                .map(|row| tree.function(keys.iter().cloned().zip(row.into_iter().rev()).collect()))
                .peekable();
            let Some(Ok(first)) = members.peek() else {
                return Ok(None);
            };
            let sort = sorts::of_value(first);
            s.filter_initial(sort, members, (bind, TupleWidth::Exact), pred, env, st)
                .map(|rows| Some(Ok(rows)))
        });
        match result {
            Ok(rows) => self.op(rows.transpose(), id),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Err(h @ Halt::Halted(_)) => Err(h),
        }
    }

    /// Specialize the predicate once and run its pure operations over the initial members.
    /// No context, code or fault site for an individual member escapes this trial
    fn filter_initial(
        &mut self,
        sort: Sort,
        members: impl Iterator<Item = Result<CanonValue, OpError>>,
        (bind, width): (&'a Bind, TupleWidth),
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Vec<CanonValue>> {
        let id = Some(pred.id());
        let first = self.b.fresh_temp(sort.clone());
        let member = CoreVal::Dynamic(first, sort.clone());
        let test = self.block(|s| {
            let inner = s.bind_loop(std::slice::from_ref(bind), vec![member], width, env, id)?;
            s.truth(pred, &inner, st, "a set filter's predicate")
        })?;
        let End::Yield(result) = test.end else {
            return Err(FilterDecline::NotScalar.into());
        };
        let mut kept = Vec::new();
        let mut values = std::collections::HashMap::with_capacity(test.stmts.len() + 1);
        for member in members {
            self.control.tick()?;
            let member = self.op(member, id)?;
            if sorts::join(&sort, &sorts::of_value(&member)) != sort {
                return Err(FilterDecline::NotScalar.into());
            }
            values.clear();
            values.insert(first, CoreVal::Static(member.clone()));
            for stmt in &test.stmts {
                let read = |v: &CoreVal| -> R<CoreVal> {
                    match v {
                        CoreVal::Static(_) => Ok(v.clone()),
                        CoreVal::Dynamic(t, _) => match values.get(t) {
                            Some(v) => Ok(v.clone()),
                            None => Err(FilterDecline::NotScalar.into()),
                        },
                    }
                };
                if let Stmt::Check { cond, .. } = stmt {
                    if static_bool(&read(cond)?) != Some(true) {
                        return Err(FilterDecline::NotScalar.into());
                    }
                    continue;
                }
                if let Stmt::Let {
                    dst,
                    def: Def::Expr(CoreExpr::Unary(CoreUnOp::Domain, f)),
                    ..
                } = stmt
                {
                    let domain = self.domain(read(f)?, id)?;
                    values.insert(*dst, domain);
                    continue;
                }
                let Stmt::Let {
                    dst,
                    def: Def::Expr(CoreExpr::Binary(op, a, b)),
                    ..
                } = stmt
                else {
                    return Err(FilterDecline::NotScalar.into());
                };
                let (a, b) = (read(a)?, read(b)?);
                use CoreBinOp as Op;
                let v = match op {
                    Op::Apply => self.apply(a, b, id)?,
                    Op::Add | Op::Sub | Op::Mul => self.arith(*op, a, b, id)?,
                    Op::Eq => self.eq(a, b, id)?,
                    Op::Lt | Op::Le | Op::Gt | Op::Ge => self.compare(*op, a, b, id)?,
                    Op::And | Op::Or => self.connect(*op == Op::And, a, b),
                    Op::In => self.contains(a, b, id)?,
                    Op::Ne
                    | Op::Bit(_)
                    | Op::Div
                    | Op::Mod
                    | Op::Pow
                    | Op::Range
                    | Op::SubsetEq
                    | Op::Append
                    | Op::Concat => {
                        return Err(FilterDecline::NotScalar.into());
                    }
                };
                if !matches!(v, CoreVal::Static(_)) {
                    return Err(FilterDecline::NotScalar.into());
                }
                values.insert(*dst, v);
            }
            let keep = match &result {
                CoreVal::Static(_) => static_bool(&result),
                CoreVal::Dynamic(t, _) => values.get(t).and_then(static_bool),
            };
            match keep {
                Some(true) => kept.push(member),
                Some(false) => {}
                None => return Err(FilterDecline::NotScalar.into()),
            }
        }
        Ok(kept)
    }

    /// Evaluate a predicate beyond [`Self::filter_initial`]'s operations at each known member.
    /// No code of a member's walk is kept, so the walks share [`MEMBER_WORK`] instead of the
    /// model's own allowance. It ends at the first member whose test fails
    fn filter_each(
        &mut self,
        members: &[CanonValue],
        (bind, width): (&'a Bind, TupleWidth),
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Kept> {
        let saved = (self.budget, self.unrolled);
        let mut left = MEMBER_WORK;
        let mut kept = Vec::new();
        for member in members {
            let keep = self.probe(|s| {
                let v = s.member_keeps(member, (bind, width), pred, env, st)?;
                let known = s.b.top_stmts().is_empty();
                Ok(Trial::Folded(static_bool(&v).filter(|_| known)))
            });
            let spent = self.budget.since(saved.0);
            (self.budget, self.unrolled) = saved;
            let Some(rest) = left.checked_sub(spent) else {
                return Err(FilterDecline::TooMuchWork { limit: MEMBER_WORK }.into());
            };
            left = rest;
            match keep {
                Ok(Some(true)) => kept.push(member.clone()),
                Ok(Some(false)) => {}
                Ok(None) => return Err(FilterDecline::NeedsRuntime.into()),
                Err(Halt::Fails(_)) => {
                    return Ok(Kept {
                        members: kept,
                        failing: Some(member.clone()),
                    });
                }
                Err(h @ (Halt::Decline(_) | Halt::Halted(_))) => return Err(h),
            }
        }
        Ok(Kept {
            members: kept,
            failing: None,
        })
    }

    fn member_keeps(
        &mut self,
        member: &CanonValue,
        (bind, width): (&'a Bind, TupleWidth),
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let (id, ctx) = (Some(pred.id()), std::slice::from_ref(member));
        let inner = self.bind_walked(std::slice::from_ref(bind), ctx, width, env, id)?;
        self.truth(pred, &inner, st, "a set filter's predicate")
    }

    /// The value of a filter `{x \in S : P}` computed whole, over a set known at compile
    /// time: every member's predicate evaluated in order
    pub(in crate::pipeline::specialize) fn filter(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        self.binds_tuples(st, std::slice::from_ref(b), env)?;
        let set = self.value(&b.set, env, st)?;
        let set = self.enumerable(set, id)?;
        let (one, sets) = (std::slice::from_ref(b), std::slice::from_ref(&set));
        let charge = self.contexts_charge(st, one, sets, env, id)?;
        let class = self.form(st, &b.set, env);
        let width = TupleWidth::of_filter(class);
        // TLC appends each member a filter of a listed set keeps
        let plan = self.materialization(charge, class.reduces() == Some(true), id)?;
        let CoreVal::Static(set) = set else {
            let first_site = self.b.sites().len();
            let output = self.collect_set(
                (Collect::Filter, width),
                (std::slice::from_ref(b), vec![set]),
                p,
                env,
                st,
                id,
            )?;
            // A check after the loop is equivalent only when later tests
            // cannot raise an earlier error or perform an effect.
            if self.b.sites().len() != first_site || self.effects_under(p, 1, env).any() {
                self.require_fit(plan, id)?;
            } else {
                self.check_appended(plan, |s| s.set_count(&output, id), id)?;
            }
            return Ok(output);
        };
        let members = self.set_members(&set, id)?;
        if let MemberTests::Decided = MemberTests::of(members.len(), st.mode) {
            let scalar = self.probe(|s| {
                let sort = sorts::join_all(members.iter().map(sorts::of_value));
                let members = members.iter().cloned().map(Ok);
                s.filter_initial(sort, members, (b, width), p, env, st)
                    .map(|members| {
                        Trial::Folded(Kept {
                            members,
                            failing: None,
                        })
                    })
            });
            let kept = match scalar {
                Err(Halt::Decline(_) | Halt::Fails(_)) => {
                    self.filter_each(members, (b, width), p, env, st)?
                }
                result => result?,
            };
            self.check_appended(plan, |s| s.int(kept.members.len()), id)?;
            if let Some(member) = &kept.failing {
                self.member_keeps(member, (b, width), p, env, st)?;
                return Err(FilterDecline::NeedsRuntime.into());
            }
            return self
                .op(self.tree.set(kept.members), id)
                .map(CoreVal::Static);
        }
        let ctxs = self.contexts(std::slice::from_ref(&set))?;
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
        let mut size = CoreVal::Static(self.tree.int(0));
        for ctx in ctxs {
            let benv = self.bind_walked(std::slice::from_ref(b), &ctx, width, env, id)?;
            let v = self.truth(p, &benv, st, "a set filter's predicate")?;
            // Check each append before evaluating the next predicate.
            let before = &mut size;
            self.check_appended(
                plan,
                |s| {
                    let added = s.select(v.clone(), s.int(1)?, s.int(0)?)?;
                    *before = s.arith(CoreBinOp::Add, before.clone(), added, id)?;
                    Ok(before.clone())
                },
                id,
            )?;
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
pub(super) fn union<'a>(order: Option<UnionOrder>, parts: Vec<SetVal<'a>>) -> SetVal<'a> {
    match order {
        Some(order) => SetVal::Union(order.arrange(parts)),
        None => SetVal::Doubtful(Box::new(SetVal::Union(parts))),
    }
}

/// Whether every statement in `stmts` is a pure, non-failing binding that can be dropped once
/// its enclosing membership test folds to a constant Boolean
pub(super) fn stmts_pure(stmts: &[Stmt]) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Let {
            def: Def::Expr(expr),
            ..
        } => expr_pure(expr),
        Stmt::Let {
            def: Def::ReadRegister { .. } | Def::RegisterSet { .. } | Def::ReadLevel(_),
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
