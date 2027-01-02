//! Intervals too long to list, read by their ends as TLC reads an `IntervalValue`
//!
//! TLC holds `lo..hi` as its two ends. It tells from them how many members the interval has,
//! that it is finite and whether it equals another interval, and it walks the members one at a
//! time for `\subseteq`, membership in a powerset, `\cap`, `\`, CHOOSE and the quantifiers. Only
//! what `\cap` and `\` keep is listed, and counts against `-maxSetSize`.
//!
//! An interval of more members than 32 bits count, and whatever these walks decline, is left to
//! the listing of its members

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Node};

use super::super::env::{Env, Source};
use super::super::value::{CHOOSE_NONE, Demand};
use super::super::{
    Halt, MAX_UNROLL, R, Raising, Spec, St, sorts, static_bool, static_int, unsupported,
};
use super::binds::TupleWidth;
use super::choice::Choice;
use super::each::{RowBody, Rows};
use super::{Held, SetVal};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{FuncKind, LazyForm, SetClass, SetForm};
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreVal, Domain, End, FoldSource, IterPlan, SetOp, SetSource,
    Sort,
};

/// The ends of an interval, both integers
#[derive(Clone)]
struct Run {
    lo: CoreVal,
    hi: CoreVal,
}

impl Run {
    fn new(lo: CoreVal, hi: CoreVal) -> Self {
        Self { lo, hi }
    }

    fn known(&self) -> Option<(i32, i32)> {
        static_int(&self.lo).zip(static_int(&self.hi))
    }

    fn domain(&self) -> Domain {
        Domain::Interval {
            lo: self.lo.clone(),
            hi: self.hi.clone(),
        }
    }

    fn tested(&self) -> SetVal<'static> {
        SetVal::Interval(self.lo.clone(), self.hi.clone())
    }
}

/// One operand of a comparison
enum Side {
    Run(Run),
    Set(CoreVal),
}

fn left_to_listing<T>() -> R<T> {
    unsupported(
        DeclineRule::LoweringCapacityLimit,
        "an interval read by listing its members",
    )
}

/// Whether `e` may name an interval, told without following names
fn may_name(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(b, _) => *b == BuiltinId::Range,
        kind => matches!(
            kind,
            ExprKind::Local(_)
                | ExprKind::Label(..)
                | ExprKind::Call(..)
                | ExprKind::CallLocal(..)
                | ExprKind::Let(..)
                | ExprKind::If(..)
                | ExprKind::Case(..)
        ),
    }
}

fn one(row: Vec<CoreVal>) -> R<CoreVal> {
    match <[CoreVal; 1]>::try_from(row) {
        Ok([x]) => Ok(x),
        Err(_) => unsupported(DeclineRule::OperandSort, "a member of several parts"),
    }
}

/// Whether every member of `set` is an integer
fn of_ints(set: &CoreVal) -> bool {
    match set {
        CoreVal::Static(c) => {
            matches!(c.node(), Node::Set(xs) if xs.first().is_none_or(|x| matches!(x.node(), Node::Int(_))))
        }
        CoreVal::Dynamic(_, sort) => {
            matches!(sort, Sort::Set(elem) if matches!(**elem, Sort::Int | Sort::Bottom))
        }
    }
}

/// The set of integers `target` lists, where testing an integer against it cannot fail
fn listed_ints<'v>(target: &'v SetVal<'_>) -> Option<&'v CoreVal> {
    let set = if let SetVal::Doubtful(inner) = target {
        inner
    } else {
        target
    };
    if let SetVal::Value(set) | SetVal::Untold { set, .. } = set
        && of_ints(set)
    {
        return Some(set);
    }
    None
}

impl<'a> Spec<'a> {
    fn end(&self, i: i32) -> CoreVal {
        CoreVal::Static(self.tree.int(i))
    }

    /// The ends of the interval `e` denotes, evaluated
    fn run_of(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Run>> {
        if !may_name(e) || self.facts.effects.at(e.id()).any() {
            return Ok(None);
        }
        let form = self.inspected(e, env, st);
        if !matches!(form, SetForm::Interval { .. }) {
            return Ok(None);
        }
        let set = self.form_val(form, st)?;
        Ok(self.run_in(&set))
    }

    /// Whether `run` is read by its ends: it may have more members than code is written for, and
    /// is not known to have more than 32 bits count
    fn is_wide(&mut self, run: &Run) -> bool {
        match (run.known(), self.interval_most(&run.lo, &run.hi)) {
            (_, Some(n)) if n <= MAX_UNROLL as u64 => false,
            (Some(_), Some(n)) => i32::try_from(n).is_ok(),
            (None, Some(_)) | (_, None) => true,
        }
    }

    /// Whether `e` denotes an interval read by its ends. Nothing of the look is kept
    fn names_wide(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if !may_name(e) || self.regs.is_some() || self.raising == Raising::Unordered {
            return Ok(false);
        }
        let work = (self.budget, self.unrolled);
        let wide = self.trial(|s| {
            Ok(match s.run_of(e, env, st)? {
                Some(run) => s.is_wide(&run),
                None => false,
            })
        });
        (self.budget, self.unrolled) = work;
        match wide {
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(false),
            wide => wide,
        }
    }

    /// What `walk` gives, none where it declines
    fn unless_listed<T>(&mut self, walk: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        match self.attempt(walk) {
            Ok(v) => Ok(Some(v)),
            Err(Halt::Decline(_)) => Ok(None),
            Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
        }
    }

    fn wide_run(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Run> {
        match self.run_of(e, env, st)? {
            Some(run) => Ok(run),
            None => left_to_listing(),
        }
    }

    fn run_size(&mut self, run: &Run, id: Option<ExprId>) -> R<CoreVal> {
        self.interval_size(&run.lo, &run.hi, id)
    }

    fn run_empty(&mut self, run: &Run, id: Option<ExprId>) -> R<CoreVal> {
        self.compare(CoreBinOp::Gt, run.lo.clone(), run.hi.clone(), id)
    }

    /// The ends of the integers `target` holds, where it holds every one between them
    fn run_in(&self, target: &SetVal<'a>) -> Option<Run> {
        match target {
            SetVal::Interval(lo, hi) => Some(Run::new(lo.clone(), hi.clone())),
            SetVal::Nat => Some(Run::new(self.end(0), self.end(i32::MAX))),
            SetVal::Int => Some(Run::new(self.end(i32::MIN), self.end(i32::MAX))),
            SetVal::Sourced(inner) => self.run_in(inner),
            SetVal::Value(_)
            | SetVal::Untold { .. }
            | SetVal::Doubtful(_)
            | SetVal::Unsettled(_)
            | SetVal::Listed(_)
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Product(_)
            | SetVal::Either { .. }
            | SetVal::Filter { .. } => None,
        }
    }

    // \subseteq and membership in a powerset

    /// `left \subseteq right` where `left` is an interval read by its ends
    pub(in crate::pipeline::specialize) fn wide_subset_of(
        &mut self,
        (left, env): (&'a Expr, &Env<'a>),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if !may_name(left)
            || self.facts.effects.at(right.id()).any()
            || self.sorts_when_tested(st, right, right_env)
        {
            return Ok(None);
        }
        if !self.names_wide(left, env, st)? {
            let Some(choice) = self.wide_choice(left, env, st)? else {
                return Ok(None);
            };
            return self.unless_listed(|s| {
                s.chosen(&choice, st, &|s, (set, at)| {
                    s.settled_subset_of((set, at), (right, right_env), st, id)
                })
            });
        }
        self.unless_listed(|s| {
            let run = s.wide_run(left, env, st)?;
            let tested = s.tested_from(left, env, st, Source::MemberOf);
            let target = s.set_val(right, right_env, st)?.testing(&tested);
            let held = [s.held(st, left, env), s.held(st, right, right_env)];
            s.all_inside(&run, &target, held, st, id)
        })
    }

    /// The `IF` or `CASE` that `e` is where one of its sets is an interval read by its ends
    fn wide_choice(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Choice<'a>>> {
        if matches!(e.kind, ExprKind::Builtin(..))
            || self.facts.effects.at(e.id()).any()
            || self.form(st, e, env) != SetClass::Interval
        {
            return Ok(None);
        }
        let Some((chosen, at)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(None);
        };
        let Some(choice) = Choice::of(chosen, at) else {
            return Ok(None);
        };
        for set in choice.sets() {
            if self.names_wide(set, &choice.env, st)? {
                return Ok(Some(choice));
            }
        }
        Ok(None)
    }

    /// `x \in set` where `x` is an interval read by its ends and `set` a powerset
    pub(super) fn wide_member_of(
        &mut self,
        x: &'a Expr,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<CoreVal>> {
        if !may_name(x)
            || self.form(st, set, env) != SetClass::Lazy(LazyForm::Subset)
            || self.facts.effects.at(set.id()).any()
            || !self.names_wide(x, env, st)?
        {
            return Ok(None);
        }
        self.unless_listed(|s| {
            let run = s.wide_run(x, env, st)?;
            let tested = s.tested_from(x, env, st, Source::ValueOf);
            let held = [s.held(st, x, env), s.held(st, set, env)];
            let power = s.set_val(set, env, st)?.testing(&tested);
            let power = match &power {
                SetVal::Sourced(inner) => inner,
                power => power,
            };
            let SetVal::Subset(base) = power else {
                return left_to_listing();
            };
            s.all_inside(&run, base, held, st, Some(set.id()))
        })
    }

    /// Whether every member of `run` is in `target`, tested in order up to the first outside
    fn all_inside(
        &mut self,
        run: &Run,
        target: &SetVal<'a>,
        held: [Held; 2],
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.run_size(run, id)?;
        let outer = std::mem::replace(&mut self.unlisted, false);
        let r = self.raising(self.raising.source_demoted(), |s| {
            s.each_choice(target, &|s, target| {
                if let Some(other) = s.run_in(target) {
                    let empty = s.run_empty(run, id)?;
                    return s.short(false, empty, |s| {
                        let from = s.compare(CoreBinOp::Ge, run.lo.clone(), other.lo, id)?;
                        s.short(true, from, |s| {
                            s.compare(CoreBinOp::Le, run.hi.clone(), other.hi, id)
                        })
                    });
                }
                let walk = |s: &mut Self| {
                    let inside =
                        |s: &mut Self, x| s.member(x, target, FuncKind::NotFunction, st, id);
                    if let Some(ends) = run.known() {
                        let of = RowBody {
                            kind: Collect::Filter,
                            value: &|s, row| {
                                let inside = inside(s, one(row)?)?;
                                Ok(s.not(inside))
                            },
                        };
                        match s.interval_rows(&of, ends, 1)? {
                            Rows::Known {
                                failing: Some(row), ..
                            } => return s.raise_row(&of, row),
                            Rows::Known { kept, .. } => return Ok(s.bool(kept.is_empty())),
                            Rows::Runtime => {}
                        }
                    }
                    s.test_members(true, run.domain(), inside)
                };
                match target.compares_all(&Sort::Int, s.types) {
                    true => walk(s),
                    false => s.holding_all(held, walk),
                }
            })
        });
        self.unlisted = outer;
        r
    }

    // \cap and \

    /// The interval `op` walks and the set it tests the members against, where either operand
    /// is an interval read by its ends: the members kept, each once
    pub(in crate::pipeline::specialize) fn wide_narrowed(
        &mut self,
        op: SetOp,
        (left, left_env): (&'a Expr, &Env<'a>),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let keep = match op {
            SetOp::Union => return Ok(None),
            SetOp::Intersect => true,
            SetOp::Difference => false,
        };
        if [left, right]
            .iter()
            .any(|e| self.facts.effects.at(e.id()).any())
        {
            return Ok(None);
        }
        let class = self.value_class(st, left, left_env);
        let wide_left = self.names_wide(left, left_env, st)?;
        if !wide_left && !self.names_wide(right, right_env, st)? {
            return Ok(None);
        }
        if class.class == SetClass::Interval {
            return self.unless_listed(|s| {
                let run = s.wide_run(left, left_env, st)?;
                let target = s.set_val(right, right_env, st)?;
                s.run_size(&run, id)?;
                s.each_choice(&target, &|s, target| s.kept_of(&run, target, keep, st, id))
            });
        }
        // Tool hands a `\cap` whose left operand TLC keeps lazily to the right one
        if keep && class.class.reduces() == Some(false) {
            return self.unless_listed(|s| {
                let target = s.set_val(left, left_env, st)?;
                let run = s.wide_run(right, right_env, st)?;
                s.run_size(&run, id)?;
                s.each_choice(&target, &|s, target| s.kept_of(&run, target, keep, st, id))
            });
        }
        Ok(None)
    }

    /// The ends of `right` where it is an interval read by its ends that the members of a set
    /// TLC lists at once are tested against
    pub(in crate::pipeline::specialize) fn wide_target(
        &mut self,
        (left, left_env): (&'a Expr, &Env<'a>),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
    ) -> R<bool> {
        Ok(self.value_class(st, left, left_env).always_reduces()
            && ![left, right]
                .iter()
                .any(|e| self.facts.effects.at(e.id()).any())
            && self.names_wide(right, right_env, st)?)
    }

    /// The members of `run` inside `target` (`keep`) or outside it
    fn kept_of(
        &mut self,
        run: &Run,
        target: &SetVal<'a>,
        keep: bool,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(other) = self.run_in(target) {
            return self.kept_between(run, &other, keep, id);
        }
        let limit = self.vector_limit();
        if let Some(set) = listed_ints(target) {
            if keep {
                let kept = self.filter_by_set_val(
                    set.clone(),
                    &run.tested(),
                    true,
                    FuncKind::NotFunction,
                    st,
                    id,
                )?;
                self.check_materialized(&kept, id)?;
                return Ok(kept);
            }
            if let (Some((lo, hi)), CoreVal::Static(set)) = (run.known(), set) {
                let n = u64::try_from(i64::from(hi) - i64::from(lo) + 1).unwrap_or(0);
                let gone: Vec<i32> = (self.set_members(set, id)?.iter())
                    .filter_map(|x| static_int(&CoreVal::Static(x.clone())))
                    .filter(|x| (lo..=hi).contains(x))
                    .collect();
                self.check_listed(n - gone.len() as u64, id)?;
                if n - gone.len() as u64 > self.max_listed() as u64 {
                    return left_to_listing();
                }
                let kept = (lo..=hi).filter(|i| gone.binary_search(i).is_err());
                let kept = kept.map(|i| self.tree.int(i)).collect();
                return self.op(self.tree.set(kept), id).map(CoreVal::Static);
            }
        }
        let keeps = |s: &mut Self, x: CoreVal| -> R<CoreVal> {
            let inside = s.member_of_operand(x, target, FuncKind::NotFunction, st, id)?;
            Ok(if keep { inside } else { s.not(inside) })
        };
        if let Some(ends) = run.known() {
            let of = RowBody {
                kind: Collect::Filter,
                value: &|s, row| keeps(s, one(row)?),
            };
            let most = usize::try_from(limit).map_or(usize::MAX, |n| n.saturating_add(1));
            match self.interval_rows(&of, ends, most)? {
                Rows::Known {
                    failing: Some(row), ..
                } => return self.raise_row(&of, row),
                Rows::Known { kept, .. } => {
                    self.check_listed(kept.len() as u64, id)?;
                    if kept.len() > self.max_listed() {
                        return left_to_listing();
                    }
                    return self.op(self.tree.set(kept), id).map(CoreVal::Static);
                }
                Rows::Runtime => {}
            }
        }
        self.kept_by_run(run, &keeps, id)
    }

    /// The members of `run` that `keeps` holds for, collected by the run
    fn kept_by_run(
        &mut self,
        run: &Run,
        keeps: &dyn Fn(&mut Self, CoreVal) -> R<CoreVal>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let most = self.interval_most(&run.lo, &run.hi);
        let fits = most.is_some_and(|n| n <= self.vector_limit());
        let first = self.b.sites().len();
        let (bound, x) = self.bound(run.domain());
        let plan = IterPlan {
            bounds: vec![bound],
        };
        let body = self.looped(|s| s.block(|s| keeps(s, x)))?;
        if let End::Yield(v) = &body.end
            && let Some(all) = static_bool(v)
            && body.stmts.is_empty()
        {
            return match all {
                true => self.listed_runs(std::slice::from_ref(run), id),
                false => self.listed_runs(&[], id),
            };
        }
        let room = match most {
            Some(n) if n <= MAX_UNROLL as u64 => Sort::Set(Box::new(Sort::Int)),
            Some(_) | None if self.has_arena() => Sort::Dynamic,
            Some(_) | None => return left_to_listing(),
        };
        // TLC appends each member as it keeps it, so the error past the limit comes before
        // one a later test raises
        let counted = !fits && self.b.sites().len() != first;
        if counted {
            let (plan, x) = self.plan(vec![run.domain()]);
            let zero = self.int(0)?;
            self.fold_loop(zero, FoldSource::Members(plan), id, |s, n| {
                let kept = keeps(s, one(x.clone())?)?;
                let (more, same) = (s.int(1)?, s.int(0)?);
                let added = s.select(kept, more, same)?;
                let n = s.bind(CoreExpr::Binary(CoreBinOp::Add, n, added), Sort::Int);
                s.check_count(n.clone(), id)?;
                Ok(n)
            })?;
        }
        let source = SetSource::Comprehension {
            kind: Collect::Filter,
            plan,
            body,
        };
        let set = self.produce(source, room, id)?;
        if !fits && !counted {
            self.check_materialized(&set, id)?;
        }
        Ok(set)
    }

    /// The members of `run` inside `other` (`keep`) or outside it, told from their ends
    fn kept_between(
        &mut self,
        run: &Run,
        other: &Run,
        keep: bool,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let lo = self.extreme(CoreBinOp::Ge, &run.lo, &other.lo, id)?;
        let hi = self.extreme(CoreBinOp::Le, &run.hi, &other.hi, id)?;
        let shared = Run::new(lo, hi);
        if keep {
            return self.listed_runs(&[shared], id);
        }
        if let (Some((lo, hi)), Some((from, to))) = (run.known(), shared.known()) {
            if from > to {
                return self.listed_runs(std::slice::from_ref(run), id);
            }
            let mut parts = Vec::with_capacity(2);
            if lo < from {
                parts.push(Run::new(self.end(lo), self.end(from - 1)));
            }
            if to < hi {
                parts.push(Run::new(self.end(to + 1), self.end(hi)));
            }
            return self.listed_runs(&parts, id);
        }
        let apart = self.run_empty(&shared, id)?;
        let meets = self.not(apart.clone());
        let before = self.compare(CoreBinOp::Lt, run.lo.clone(), shared.lo.clone(), id)?;
        let before = self.connect(true, meets.clone(), before);
        let after = self.compare(CoreBinOp::Gt, run.hi.clone(), shared.hi.clone(), id)?;
        let after = self.connect(true, meets, after);
        let (empty_lo, empty_hi) = (self.end(1), self.end(0));
        let first_lo = self.select(before.clone(), run.lo.clone(), empty_lo.clone())?;
        let first_hi = self.cond(
            before,
            |s| s.stepped(CoreBinOp::Sub, &shared.lo),
            |_| Ok(empty_hi.clone()),
        )?;
        let rest_lo = self.cond(
            after.clone(),
            |s| s.stepped(CoreBinOp::Add, &shared.hi),
            |s| s.select(apart.clone(), run.lo.clone(), empty_lo),
        )?;
        let rest = self.connect(false, apart, after);
        let rest_hi = self.select(rest, run.hi.clone(), empty_hi)?;
        self.listed_runs(
            &[Run::new(first_lo, first_hi), Run::new(rest_lo, rest_hi)],
            id,
        )
    }

    /// `a` where `a op b`, else `b`
    fn extreme(
        &mut self,
        op: CoreBinOp,
        a: &CoreVal,
        b: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let first = self.compare(op, a.clone(), b.clone(), id)?;
        self.select(first, a.clone(), b.clone())
    }

    /// The integer next to `x`, which is known to be one
    fn stepped(&mut self, op: CoreBinOp, x: &CoreVal) -> R<CoreVal> {
        let one = self.int(1)?;
        self.arith(op, x.clone(), one, None)
    }

    /// The set of the members of `parts`, which share none
    fn listed_runs(&mut self, parts: &[Run], id: Option<ExprId>) -> R<CoreVal> {
        let mut count = self.int(0)?;
        for part in parts {
            let n = self.run_size(part, id)?;
            count = self.arith(CoreBinOp::Add, count, n, id)?;
        }
        self.check_count(count, id)?;
        let known: Option<Vec<(i32, i32)>> = parts.iter().map(Run::known).collect();
        if let Some(known) = known {
            let n: i64 = (known.iter())
                .map(|(lo, hi)| (i64::from(*hi) - i64::from(*lo) + 1).max(0))
                .sum();
            if usize::try_from(n).is_ok_and(|n| n > self.max_listed()) {
                return left_to_listing();
            }
            let xs: Vec<CanonValue> = (known.into_iter())
                .flat_map(|(lo, hi)| lo..=hi)
                .map(|i| self.tree.int(i))
                .collect();
            return self.op(self.tree.set(xs), id).map(CoreVal::Static);
        }
        let mut all: Option<CoreVal> = None;
        for part in parts {
            let set = match self.interval_most(&part.lo, &part.hi) {
                Some(n) if n <= MAX_UNROLL as u64 => self.interval(&part.lo, &part.hi, id)?,
                Some(_) | None if !self.has_arena() => self.interval(&part.lo, &part.hi, id)?,
                Some(_) | None => {
                    let (plan, x) = self.plan(vec![part.domain()]);
                    let x = one(x)?;
                    let body = self.looped(|s| s.block(|_| Ok(x)))?;
                    let source = SetSource::Comprehension {
                        kind: Collect::Map,
                        plan,
                        body,
                    };
                    self.produce(source, Sort::Dynamic, id)?
                }
            };
            all = Some(match all {
                Some(all) => self.canonical_set_op(SetOp::Union, all, set, [true, true], id)?,
                None => set,
            });
        }
        match all {
            Some(all) => Ok(all),
            None => self.discarded_set(id),
        }
    }

    // equality

    /// `a = b` where either is an interval read by its ends
    pub(in crate::pipeline::specialize) fn wide_equal(
        &mut self,
        (a, a_env): (&'a Expr, &Env<'a>),
        (b, b_env): (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if !(may_name(a) || may_name(b))
            || [a, b].iter().any(|e| self.facts.effects.at(e.id()).any())
        {
            return Ok(None);
        }
        if !self.names_wide(a, a_env, st)? && !self.names_wide(b, b_env, st)? {
            return Ok(None);
        }
        self.unless_listed(|s| {
            // TLC evaluates both operands before it lists either
            if s.may_raise_non_eval(b, st, 16) && s.form(st, a, a_env) != SetClass::Interval {
                s.value_by(a, a_env, st, Demand::Evaluated)?;
                s.value_by(b, b_env, st, Demand::Evaluated)?;
            }
            let x = s.side(a, a_env, st, id)?;
            let y = s.side(b, b_env, st, id)?;
            match (x, y) {
                (Side::Run(x), Side::Run(y)) => {
                    s.run_size(&x, id)?;
                    let empty = s.run_empty(&x, id)?;
                    s.cond(
                        empty,
                        |s| {
                            s.run_size(&y, id)?;
                            s.run_empty(&y, id)
                        },
                        |s| {
                            let from = s.eq(x.lo.clone(), y.lo.clone(), id)?;
                            s.short(true, from, |s| s.eq(x.hi.clone(), y.hi.clone(), id))
                        },
                    )
                }
                (Side::Run(run), Side::Set(set)) | (Side::Set(set), Side::Run(run)) => {
                    let n = s.run_size(&run, id)?;
                    let m = s.set_count(&set, id)?;
                    let same = s.eq(n, m, id)?;
                    s.short(true, same, |s| {
                        if !of_ints(&set) {
                            return left_to_listing();
                        }
                        let within = run.tested();
                        match &set {
                            CoreVal::Static(c) => {
                                let xs = s.set_members(c, id)?;
                                let ends: Vec<CoreVal> = (xs.first().into_iter())
                                    .chain(xs.last())
                                    .cloned()
                                    .map(CoreVal::Static)
                                    .collect();
                                let mut all = s.bool(true);
                                for x in ends {
                                    all = s.short(true, all, |s| {
                                        s.member(x, &within, FuncKind::NotFunction, st, id)
                                    })?;
                                }
                                Ok(all)
                            }
                            CoreVal::Dynamic(..) => {
                                s.test_members(true, Domain::Set(set.clone()), |s, x| {
                                    s.member(x, &within, FuncKind::NotFunction, st, id)
                                })
                            }
                        }
                    })
                }
                (Side::Set(_), Side::Set(_)) => left_to_listing(),
            }
        })
    }

    fn side(&mut self, e: &'a Expr, env: &Env<'a>, st: &St, id: Option<ExprId>) -> R<Side> {
        if let Some(run) = self.run_of(e, env, st)? {
            return Ok(Side::Run(run));
        }
        let class = self.form(st, e, env);
        if matches!(class, SetClass::Lazy(LazyForm::Infinite)) {
            return left_to_listing();
        }
        let set = self.value_by(e, env, st, Demand::Normalized)?;
        if !matches!(sorts::of(&set), Sort::Set(_)) {
            return left_to_listing();
        }
        let set = self.enumerable(set, id)?;
        if !self.always_sorted(&set) {
            return left_to_listing();
        }
        Ok(Side::Set(set))
    }

    // quantifiers, CHOOSE, Cardinality and IsFiniteSet

    /// The domain of a quantifier over `e` where it names an interval read by its ends
    pub(super) fn wide_domain(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Domain>> {
        if !self.names_wide(e, env, st)? {
            return Ok(None);
        }
        let run = self.wide_run(e, env, st)?;
        Ok(Some(run.domain()))
    }

    /// `CHOOSE b : body` over an interval read by its ends
    pub(in crate::pipeline::specialize) fn wide_choice_of(
        &mut self,
        b: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if b.tuple || self.facts.effects.at(body.id()).any() || !self.names_wide(&b.set, env, st)? {
            return Ok(None);
        }
        self.unless_listed(|s| {
            let run = s.wide_run(&b.set, env, st)?;
            s.run_size(&run, id)?;
            let binds = std::slice::from_ref(b);
            let holds = |s: &mut Self, x: CoreVal| {
                let inner = s.bind_loop(binds, vec![x], TupleWidth::Exact, env, id)?;
                s.truth(body, &inner, st, "a CHOOSE predicate")
            };
            if let Some(ends) = run.known() {
                let of = RowBody {
                    kind: Collect::Filter,
                    value: &|s, row| holds(s, one(row)?),
                };
                match s.interval_rows(&of, ends, 1)? {
                    Rows::Known {
                        failing: Some(row), ..
                    } => return s.raise_row(&of, row),
                    Rows::Known { kept, .. } => {
                        return match kept.into_iter().next() {
                            Some(x) => Ok(CoreVal::Static(x)),
                            None => s.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id),
                        };
                    }
                    Rows::Runtime => {}
                }
            }
            // whether another member is tested, the member, and whether it held
            let state = |s: &mut Self, parts: [CoreVal; 3]| {
                let sorts = vec![Sort::Bool, Sort::Int, Sort::Bool];
                s.bind(CoreExpr::MakeSeq(parts.into()), Sort::Tuple(sorts))
            };
            let empty = s.run_empty(&run, id)?;
            let going = s.not(empty);
            let none = s.bool(false);
            let seed = state(s, [going, run.lo.clone(), none]);
            let most = (s.interval_most(&run.lo, &run.hi))
                .and_then(|n| i32::try_from(n).ok())
                .unwrap_or(i32::MAX)
                .unsigned_abs();
            let (at_member, at_found) = (s.int(2)?, s.int(3)?);
            let last = s.fold_loop(seed, FoldSource::While { most }, id, |s, at| {
                let x = s.apply(at, at_member.clone(), id)?;
                let found = holds(s, x.clone())?;
                let more = s.compare(CoreBinOp::Lt, x.clone(), run.hi.clone(), id)?;
                let missing = s.not(found.clone());
                let going = s.connect(true, missing, more);
                let next = s.cond(
                    going.clone(),
                    |s| s.stepped(CoreBinOp::Add, &x),
                    |_| Ok(x.clone()),
                )?;
                Ok(state(s, [going, next, found]))
            })?;
            let found = s.apply(last.clone(), at_found, id)?;
            s.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
            s.apply(last, at_member, id)
        })
    }

    /// `Cardinality(e)` of an interval read by its ends
    pub(super) fn wide_count(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        if !self.names_wide(e, env, st)? {
            return Ok(None);
        }
        self.unless_listed(|s| {
            let run = s.wide_run(e, env, st)?;
            s.run_size(&run, id)
        })
    }

    /// Evaluates the ends of `e` where it is an interval read by its ends, which is finite
    pub(super) fn wide_finite(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if !self.names_wide(e, env, st)? {
            return Ok(false);
        }
        self.wide_run(e, env, st)?;
        Ok(true)
    }
}
