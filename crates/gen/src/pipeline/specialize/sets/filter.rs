//! `{x \in S : P}` and the operators that keep some members of a set

use warpspec_lir::budget::NODE_LIMIT;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, OpError, ops};

use super::super::env::Env;
use super::super::{Halt, MAX_UNROLL, R, Spec, St, Trial, sorts, static_bool, unsupported};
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

impl<'a> Spec<'a> {
    /// Filters a reducible set `base` by membership in a lazy or unknown set `target`, keeping
    /// members inside (`keep_in == true`, for `\cap`) or outside (`keep_in == false`, for `\`)
    pub(in crate::pipeline::specialize) fn filter_by_set_val(
        &mut self,
        base: CoreVal,
        target: &SetVal<'a>,
        keep_in: bool,
        member_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let base = self.enumerable(base, id)?;
        match base {
            CoreVal::Static(s) => {
                let ms = self.set_members(&s, id)?.to_vec();
                if ms.is_empty() {
                    return Ok(CoreVal::Static(s));
                }
                let mut kept: Vec<CanonValue> = Vec::new();
                let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
                for m in ms {
                    let inside = self.member_of_operand(
                        CoreVal::Static(m.clone()),
                        target,
                        member_kind,
                        st,
                        id,
                    )?;
                    let keep = if keep_in { inside } else { self.not(inside) };
                    match static_bool(&keep) {
                        Some(true) => kept.push(m),
                        Some(false) => {}
                        None => maybe.push((keep, m)),
                    }
                }
                let base_set = self.op(self.tree.set(kept), id)?;
                let mut acc = CoreVal::Static(base_set);
                let empty = self.op(self.tree.set(Vec::new()), id)?;
                for (c, m) in maybe {
                    let one = self.op(self.tree.set(vec![m]), id)?;
                    let part =
                        self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
                    let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
                    acc = self.produce(SetSource::Combine(SetOp::Union, acc, part), sort, id)?;
                }
                Ok(acc)
            }
            domain @ CoreVal::Dynamic(..) => {
                let (bound, x) = self.bound(Domain::Set(domain));
                let elem = bound.sort.clone();
                let plan = IterPlan {
                    bounds: vec![bound],
                };
                let body = self.looped(|s| {
                    s.block(|s| {
                        let inside = s.member_of_operand(x, target, member_kind, st, id)?;
                        Ok(if keep_in { inside } else { s.not(inside) })
                    })
                })?;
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
        }
    }

    /// A lazy product enumerated directly by Init never grows a TLC ValueVec. Stream
    /// the rows into the predicate, retaining only the assignments. A failed probe
    /// must leave the original walk in charge of effects and error order.
    pub(in crate::pipeline::specialize) fn product_filter(
        &mut self,
        bind: &'a Bind,
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St,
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
        st: &St,
    ) -> R<Vec<CanonValue>> {
        let id = Some(pred.id());
        let first = self.b.fresh_temp(sort.clone());
        let member = CoreVal::Dynamic(first, sort.clone());
        let test = self.block(|s| {
            let inner = s.bind_loop(std::slice::from_ref(bind), vec![member], width, env, id)?;
            s.truth(pred, &inner, st, "a set filter's predicate")
        })?;
        let End::Yield(result) = test.end else {
            return unsupported("a large initial filter that may fail");
        };
        let mut kept = Vec::new();
        let mut values = std::collections::HashMap::with_capacity(test.stmts.len() + 1);
        for member in members {
            self.control.tick()?;
            let member = self.op(member, id)?;
            if sorts::join(&sort, &sorts::of_value(&member)) != sort {
                return unsupported("a product filter over heterogeneous members");
            }
            values.clear();
            values.insert(first, CoreVal::Static(member.clone()));
            for stmt in &test.stmts {
                let read = |v: &CoreVal| -> R<CoreVal> {
                    match v {
                        CoreVal::Static(_) => Ok(v.clone()),
                        CoreVal::Dynamic(t, _) => match values.get(t) {
                            Some(v) => Ok(v.clone()),
                            None => unsupported("a large initial filter with a free temporary"),
                        },
                    }
                };
                if let Stmt::Check { cond, .. } = stmt {
                    if static_bool(&read(cond)?) != Some(true) {
                        return unsupported("a failed check in a large initial filter");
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
                    return unsupported("a large initial filter with non-scalar work");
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
                        return unsupported("a large initial filter with an unsupported operation");
                    }
                };
                if !matches!(v, CoreVal::Static(_)) {
                    return unsupported("a large initial filter with runtime work");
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
                None => return unsupported("a large initial filter with no Boolean result"),
            }
        }
        Ok(kept)
    }

    /// Evaluate a predicate beyond [`Self::filter_initial`]'s operations at each known member.
    /// No code of a member's walk is kept, so the walks share [`MEMBER_WORK`] instead of the
    /// model's own allowance
    fn filter_each(
        &mut self,
        members: &[CanonValue],
        (bind, width): (&'a Bind, TupleWidth),
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Vec<CanonValue>> {
        let id = Some(pred.id());
        let saved = (self.budget, self.unrolled);
        let mut left = MEMBER_WORK;
        let mut kept = Vec::new();
        for member in members {
            let keep = self.probe(|s| {
                let test = s.block(|s| {
                    let member = vec![CoreVal::Static(member.clone())];
                    let inner = s.bind_loop(std::slice::from_ref(bind), member, width, env, id)?;
                    s.truth(pred, &inner, st, "a set filter's predicate")
                })?;
                match &test.end {
                    End::Yield(v) if test.stmts.is_empty() => Ok(static_bool(v)),
                    End::Yield(_) | End::Raise(_) | End::If { .. } => Ok(None),
                }
                .map(Trial::Folded)
            });
            let spent = self.budget.since(saved.0);
            (self.budget, self.unrolled) = saved;
            let Some(rest) = left.checked_sub(spent) else {
                return unsupported("a large initial filter with too much work");
            };
            left = rest;
            match keep? {
                Some(true) => kept.push(member.clone()),
                Some(false) => {}
                None => return unsupported("a large initial filter with runtime work"),
            }
        }
        Ok(kept)
    }

    /// The value of a filter `{x \in S : P}` computed whole, over a set known at compile
    /// time: every member's predicate evaluated in order
    pub(in crate::pipeline::specialize) fn filter(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        self.binds_tuples(st, std::slice::from_ref(b), env)?;
        let set = self.value(&b.set, env, st)?;
        let set = self.enumerable(set, id)?;
        let (one, sets) = (std::slice::from_ref(b), std::slice::from_ref(&set));
        let listed = self.listed_contexts(st, one, sets, env, id)?;
        let limit = self.vector_limit();
        let class = self.form(st, &b.set, env);
        let width = TupleWidth::of_filter(class);
        let count = class.reduces() == Some(true) && listed.is_none_or(|n| n > limit);
        if !count {
            self.lists(listed, id)?;
        }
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
            if count {
                // A check after the loop is equivalent only when later tests
                // cannot raise an earlier error or perform an effect.
                if self.b.sites().len() != first_site || self.facts.effects.at(p.id()).any() {
                    self.lists(listed, id)?;
                } else {
                    self.check_materialized(&output, id)?;
                }
            }
            return Ok(output);
        };
        let members = self.set_members(&set, id)?;
        if members.len() > MAX_UNROLL && st.mode == super::super::Mode::Init {
            // the probe discards its fault sites, so no failure can refer back to one
            let scalar = self.probe(|s| {
                let sort = sorts::join_all(members.iter().map(sorts::of_value));
                let members = members.iter().cloned().map(Ok);
                s.filter_initial(sort, members, (b, width), p, env, st)
                    .map(Trial::Folded)
            });
            let kept = match scalar {
                Err(Halt::Decline(_)) => self.filter_each(members, (b, width), p, env, st),
                result => result,
            };
            let kept = match kept {
                Err(Halt::Fails(_)) => return unsupported("a failing large initial filter"),
                result => result?,
            };
            if count {
                self.check_listed(kept.len() as u64, id)?;
            }
            return self.op(self.tree.set(kept), id).map(CoreVal::Static);
        }
        let ctxs = self.contexts(std::slice::from_ref(&set))?;
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
        let mut size = CoreVal::Static(self.tree.int(0));
        for ctx in ctxs {
            let benv = self.bind_walked(std::slice::from_ref(b), &ctx, width, env, id)?;
            let v = self.truth(p, &benv, st, "a set filter's predicate")?;
            if count {
                // Check each append before evaluating the next predicate.
                let one = CoreVal::Static(self.tree.int(1));
                let zero = CoreVal::Static(self.tree.int(0));
                let added = self.select(v.clone(), one, zero)?;
                size = self.arith(CoreBinOp::Add, size, added, id)?;
                if let Ok(max) = i32::try_from(limit) {
                    let fits = self.compare(
                        CoreBinOp::Le,
                        size.clone(),
                        CoreVal::Static(self.tree.int(max)),
                        id,
                    )?;
                    self.check_set_size(fits, id)?;
                }
            }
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
