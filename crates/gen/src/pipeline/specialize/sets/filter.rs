//! `{x \in S : P}` and the operators that keep some members of a set

use std::fmt;

use warpspec_lir::budget::NODE_LIMIT;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, LocalSlot};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

use super::super::env::Env;
use super::super::folds::{Values, reads_slot};
use super::super::{Halt, MAX_LISTED, MAX_UNROLL, Mode, R, Spec, St, Trial, sorts, static_bool};
use super::SetVal;
use super::binds::TupleWidth;
use super::structure::ranked_fields;
use crate::pipeline::analysis::{FuncKind, UnionOrder};
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End, IterPlan, SetOp, SetSource,
    Sort, Stmt,
};
use crate::pipeline::types::DeclineReason;

/// The most work the members of one initial filter may take between them
const MEMBER_WORK: u64 = 4 * NODE_LIMIT.get();

/// What becomes of the test of each member a filter meets at compile time
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemberTests {
    /// Each is code of its own
    Unrolled,
    /// There are more than code is written for, so a loop over the listing tests them all where
    /// some test has no answer at compile time
    Looped,
    /// The same many in Init, which enumerates only members it knows, so each test must have an
    /// answer at compile time
    Decided,
}

impl MemberTests {
    fn of(members: usize, mode: Mode) -> Self {
        if members <= MAX_UNROLL {
            return Self::Unrolled;
        }
        match mode {
            Mode::Init => Self::Decided,
            Mode::Next
            | Mode::Witness
            | Mode::WitnessPrime
            | Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => Self::Looped,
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
    /// The test of some member fails, and no fault site outlives its walk to report it at
    Fails,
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
            Self::Fails => f.write_str("a failing large initial filter"),
        }
    }
}

impl From<FilterDecline> for Halt {
    fn from(why: FilterDecline) -> Self {
        Halt::from(DeclineReason::UnsupportedFeature {
            why: why.to_string(),
        })
    }
}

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
            let rows = match ops::product_rows(factors, MAX_LISTED, "an initial product") {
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
                return Err(FilterDecline::TooMuchWork { limit: MEMBER_WORK }.into());
            };
            left = rest;
            match keep? {
                Some(true) => kept.push(member.clone()),
                Some(false) => {}
                None => return Err(FilterDecline::NeedsRuntime.into()),
            }
        }
        Ok(kept)
    }

    /// The `members` that `pred` keeps, each decided at compile time
    fn decided(
        &mut self,
        members: &[CanonValue],
        (bind, width): (&'a Bind, TupleWidth),
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Vec<CanonValue>> {
        // the probe discards its fault sites, so no failure can refer back to one
        let scalar = self.probe(|s| {
            let sort = sorts::join_all(members.iter().map(sorts::of_value));
            let members = members.iter().cloned().map(Ok);
            s.filter_initial(sort, members, (bind, width), pred, env, st)
                .map(Trial::Folded)
        });
        match scalar {
            Err(Halt::Decline(_)) => self.filter_each(members, (bind, width), pred, env, st),
            result => result,
        }
    }

    /// [`Self::decided`] over `set`, none where a test has no answer at compile time. A predicate
    /// that reads the same values answers alike wherever it is met again
    fn try_decided(
        &mut self,
        set: &CanonValue,
        (bind, width): (&'a Bind, TupleWidth),
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Vec<CanonValue>>> {
        if self.facts.effects.at(pred.id()).any() || self.intermediate.is_some() {
            return Ok(None);
        }
        let members = self.set_members(set, Some(pred.id()))?;
        let kept = |tests: Values| {
            let passing = tests?;
            let passing = members.iter().zip(passing.iter());
            let passing = passing.filter(|(_, test)| matches!(test.node(), Node::Bool(true)));
            Some(passing.map(|(member, _)| member.clone()).collect())
        };
        let (stage, raising) = (self.stage, self.raising);
        let probe = (self.probes).probe((Collect::Filter, width, pred), env, st, stage, raising);
        if let Some(probe) = &probe
            && let Some(tests) = self.answered(probe, members, st)?
        {
            return Ok(kept(tests));
        }
        let (decided, reads) =
            self.track_primed_reads(|s| s.decided(members, (bind, width), pred, env, st));
        let tests: Values = match decided {
            Ok(decided) if reads.is_empty() => {
                let mut decided = decided.iter().peekable();
                let test = |member| decided.next_if_eq(&member).is_some();
                Some(
                    members
                        .iter()
                        .map(test)
                        .map(|b| self.tree.bool(b))
                        .collect(),
                )
            }
            Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => None,
            Err(halted @ Halt::Halted(_)) => return Err(halted),
        };
        if let Some(probe) = probe
            && reads.is_empty()
        {
            (self.probes).record(probe, members.to_vec(), tests.clone());
        }
        Ok(kept(tests))
    }

    /// `{E \in SUBSET S : \A e \in E : P}`, where `P` does not name `E`, as `SUBSET {e \in S : P}`:
    /// the members of a subset of `S` all satisfy `P` exactly where it is a subset of those that do.
    /// Several such tests joined by `/\` narrow `S` in turn. None where `S` or a test has no
    /// answer at compile time, where a test fails on a member, which TLC may never reach, and
    /// where TLC would list more subsets than `-maxSetSize` allows
    pub(in crate::pipeline::specialize) fn narrowed_power(
        &mut self,
        (b, p): (&'a Bind, &'a Expr),
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<CanonValue>> {
        let mut tests = Vec::new();
        if b.tuple || !tests_members(p, &mut tests) || tests.is_empty() {
            return Ok(None);
        }
        let whole = LocalSlot { depth: 1, idx: 0 };
        if tests.iter().any(|(_, test)| reads_slot(test, whole))
            || self.facts.effects.at(p.id()).any()
            || self.facts.effects.at(b.set.id()).any()
        {
            return Ok(None);
        }
        let narrowed = self.try_fold(|s| {
            let Some((source, at)) = s.unwrap_set_tracked(st, &b.set, env) else {
                return Ok(None);
            };
            let ExprKind::Builtin(BuiltinId::Subset, args) = &source.kind else {
                return Ok(None);
            };
            let [base] = args.as_slice() else {
                return Ok(None);
            };
            let Some(base) = s.known(base, &at, st)? else {
                return Ok(None);
            };
            let id = Some(p.id());
            let mut members = s.set_members(&base, id)?.to_vec();
            // no test reads the set itself, so any member of the power set stands for it
            let none = s.op(s.tree.set(Vec::new()), id)?;
            let inner = s.bind_context(std::slice::from_ref(b), &[none], env, id)?;
            for (e, test) in tests {
                members = s.decided(&members, (e, TupleWidth::Exact), test, &inner, st)?;
            }
            let listed = u32::try_from(members.len()).ok();
            let listed = listed.and_then(|n| 1u64.checked_shl(n));
            if listed.is_none_or(|n| n > s.vector_limit()) {
                return Ok(None);
            }
            s.op(s.tree.set(members), id).map(Some)
        });
        match narrowed {
            Ok(Some(base)) => self.static_power(&base, Some(b.set.id())).map(Some),
            Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Err(halted @ Halt::Halted(_)) => Err(halted),
        }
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
        if let Some(subsets) = self.narrowed_power((b, p), env, st)? {
            return Ok(CoreVal::Static(subsets));
        }
        self.binds_tuples(st, std::slice::from_ref(b), env)?;
        let set = self.value(&b.set, env, st)?;
        let set = self.enumerable(set, id)?;
        let (one, sets) = (std::slice::from_ref(b), std::slice::from_ref(&set));
        let charge = self.contexts_charge(st, one, sets, env, id)?;
        let class = self.form(st, &b.set, env);
        let width = TupleWidth::of_filter(class);
        // TLC appends each member a filter of a listed set keeps
        let plan = self.materialization(charge, class.reduces() == Some(true), id)?;
        let tests = match &set {
            CoreVal::Static(listed) => {
                MemberTests::of(self.set_members(listed, id)?.len(), st.mode)
            }
            CoreVal::Dynamic(..) => MemberTests::Looped,
        };
        if let (CoreVal::Static(listed), MemberTests::Looped) = (&set, tests)
            && let Some(kept) = self.try_decided(listed, (b, width), p, env, st)?
        {
            self.check_appended(plan, |s| s.int(kept.len()), id)?;
            return self.op(self.tree.set(kept), id).map(CoreVal::Static);
        }
        let (CoreVal::Static(set), MemberTests::Unrolled | MemberTests::Decided) = (&set, tests)
        else {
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
            if self.b.sites().len() != first_site || self.facts.effects.at(p.id()).any() {
                self.require_fit(plan, id)?;
            } else {
                self.check_appended(plan, |s| s.set_count(&output, id), id)?;
            }
            return Ok(output);
        };
        let members = self.set_members(set, id)?;
        if tests == MemberTests::Decided {
            let kept = match self.decided(members, (b, width), p, env, st) {
                Err(Halt::Fails(_)) => return Err(FilterDecline::Fails.into()),
                result => result?,
            };
            self.check_appended(plan, |s| s.int(kept.len()), id)?;
            return self.op(self.tree.set(kept), id).map(CoreVal::Static);
        }
        let ctxs = self.contexts(std::slice::from_ref(set))?;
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

/// Whether `p` holds of a set exactly where it holds of each member: `\A e \in E : P` of the set
/// `E` bound next, or several joined by `/\`. `tests` gets each `P` with its bound
fn tests_members<'a>(p: &'a Expr, tests: &mut Vec<(&'a Bind, &'a Expr)>) -> bool {
    if let ExprKind::And(xs) = &p.kind {
        return xs.iter().all(|x| tests_members(x, tests));
    }
    let ExprKind::Quant(true, binds, test) = &p.kind else {
        return false;
    };
    let [e] = binds.as_slice() else {
        return false;
    };
    let ExprKind::Local(LocalSlot { depth: 0, idx: 0 }) = e.set.kind else {
        return false;
    };
    tests.push((e, test));
    true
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
