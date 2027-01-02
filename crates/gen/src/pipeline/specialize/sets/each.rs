//! The members of a large known set: what its rows are, and the walk that visits them
//!
//! A set known at compile time with more members than code is written for is a constant. Its
//! rows are evaluated once, here, in the order TLC evaluates them, up to the first that fails,
//! and a run reads the finished set from a table. Nothing is evaluated before the walk reaches
//! the set: where it is reached only under a condition, so is the error its rows raise

use std::cmp::Ordering;

use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

use super::super::action::{choose, raises};
use super::super::entries::SetMaterializationPlan;
use super::super::env::Env;
use super::super::{
    Halt, MAX_UNROLL, Mode, R, Spec, St, Trial, members, sorts, static_bool, static_int, too_large,
    unsupported,
};
use super::SetVal;
use super::stream::{Stream, Tests};
use crate::pipeline::DeclineRule;
use crate::pipeline::core_ir::eval::{Evaluator, Stop};
use crate::pipeline::core_ir::{
    Action, Collect, CoreBinOp, CoreVal, Domain, FoldSource, IterPlan, LoopPlan, Sort, TempId,
};

/// The most members of an interval evaluated at compile time through one shared body
const SHARED_WALK: usize = 1 << 23;

/// The most members of an interval specialized one at a time
const SEPARATE_WALK: usize = 1 << 14;

/// What the rows of a known set have for an answer
pub(in crate::pipeline::specialize) enum Rows<T> {
    /// What each kept row gives, in order, the row whose evaluation fails last
    Known {
        kept: Vec<T>,
        failing: Option<Vec<CanonValue>>,
    },
    /// The value of some row is known only to a run
    Runtime,
}

/// What a row gives: whether a filter keeps its member, or a map's value
pub(in crate::pipeline::specialize) struct RowBody<'r, 'a> {
    pub kind: Collect,
    pub value: &'r dyn Fn(&mut Spec<'a>, Vec<CoreVal>) -> R<CoreVal>,
}

impl<'a> Spec<'a> {
    /// What the contexts of `sets` give under `of`, the first bound varying fastest, up to
    /// `most` kept: a filter's members, a map's values with their repeats
    pub(in crate::pipeline::specialize) fn known_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        sets: &[CanonValue],
        most: usize,
        id: Option<ExprId>,
    ) -> R<Rows<CanonValue>> {
        let sorts: Vec<Sort> = sets
            .iter()
            .map(|s| sorts::elem(&sorts::of_value(s)))
            .collect();
        let dims = sets
            .iter()
            .map(|s| self.set_members(s, id))
            .collect::<R<Vec<_>>>()?;
        let rows = self.op(
            ops::product_rows(dims.clone(), self.max_listed(), "the contexts of a bound"),
            id,
        )?;
        match self.shared_rows(of, &sorts, rows.map(Ok), most)? {
            Rows::Runtime => {}
            known @ Rows::Known { .. } => return Ok(known),
        }
        let rows = self.op(
            ops::product_rows(dims, self.max_listed(), "the contexts of a bound"),
            id,
        )?;
        self.separate_rows(of, rows, most)
    }

    /// What the integers from `lo` to `hi` give under `of`, up to `most` kept. [`Rows::Runtime`]
    /// where the first [`SHARED_WALK`] of them, or [`SEPARATE_WALK`] where each is walked on its
    /// own, do not settle it
    pub(super) fn interval_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        (lo, hi): (i32, i32),
        most: usize,
    ) -> R<Rows<CanonValue>> {
        let tree = self.tree;
        let n = usize::try_from(i64::from(hi) - i64::from(lo) + 1).unwrap_or(0);
        let rows = |walked| (lo..=hi).take(walked).map(|i| vec![tree.int(i)]);
        let (rows, walked) =
            match self.shared_rows(of, &[Sort::Int], rows(SHARED_WALK).map(Ok), most)? {
                Rows::Runtime => (
                    self.separate_rows(of, rows(SEPARATE_WALK), most)?,
                    SEPARATE_WALK,
                ),
                known @ Rows::Known { .. } => (known, SHARED_WALK),
            };
        Ok(match rows {
            Rows::Known {
                kept,
                failing: None,
            } if n > walked && kept.len() < most => Rows::Runtime,
            rows @ (Rows::Known { .. } | Rows::Runtime) => rows,
        })
    }

    /// What the members `listed`, repeats included, give under `of`
    pub(super) fn listed_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        listed: &[CanonValue],
    ) -> R<Rows<CanonValue>> {
        let sort = [sorts::join_all(listed.iter().map(sorts::of_value))];
        let rows = || listed.iter().map(|x| vec![x.clone()]);
        match self.shared_rows(of, &sort, rows().map(Ok), usize::MAX)? {
            Rows::Runtime => self.separate_rows(of, rows(), usize::MAX),
            known @ Rows::Known { .. } => Ok(known),
        }
    }

    /// Specializes the body once and evaluates what it writes at each row. No code and no fault
    /// site of this trial is kept. [`Rows::Runtime`] where the one body does not serve every row
    pub(super) fn shared_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        members: &[Sort],
        rows: impl Iterator<Item = Result<Vec<CanonValue>, OpError>>,
        most: usize,
    ) -> R<Rows<CanonValue>> {
        if members.iter().any(sorts::has_dynamic) {
            return Ok(Rows::Runtime);
        }
        let evaluated = self.probe(|s| {
            let temps: Vec<TempId> = members
                .iter()
                .map(|sort| s.b.fresh_temp(sort.clone()))
                .collect();
            let Some(base) = temps.first().copied() else {
                return Ok(Trial::Proof(Rows::Runtime));
            };
            let row = temps.iter().zip(members);
            let row = row.map(|(t, sort)| CoreVal::Dynamic(*t, sort.clone()));
            let body = s.block(|s| (of.value)(s, row.collect()))?;
            let mut at = Evaluator::new(s.tree, base);
            let mut kept = Vec::new();
            for row in rows {
                s.control.tick()?;
                let row = s.op(row, None)?;
                for ((t, sort), x) in temps.iter().zip(members).zip(&row) {
                    if !sorts::admits(sort, x) {
                        return Ok(Trial::Proof(Rows::Runtime));
                    }
                    at.bind(*t, x.clone());
                }
                match at.block(&body) {
                    Ok(v) => match (of.kind, v.node()) {
                        (Collect::Filter, Node::Bool(true)) => kept.extend(row),
                        (Collect::Filter, Node::Bool(false)) => {}
                        (Collect::Filter, _) => return Ok(Trial::Proof(Rows::Runtime)),
                        (Collect::Map, _) => kept.push(v),
                    },
                    // the code shared between the rows may not know what one row alone does
                    Err(Stop::Fails(site)) if s.b.fault_site(site).traps() => {
                        return Ok(Trial::Proof(Rows::Runtime));
                    }
                    Err(Stop::Fails(_)) => {
                        let failing = Some(row);
                        return Ok(Trial::Folded(Rows::Known { kept, failing }));
                    }
                    Err(Stop::Unknown) => return Ok(Trial::Proof(Rows::Runtime)),
                }
                if kept.len() >= most {
                    break;
                }
            }
            let failing = None;
            Ok(Trial::Folded(Rows::Known { kept, failing }))
        });
        match evaluated {
            Err(Halt::Decline(_) | Halt::Fails(_)) => Ok(Rows::Runtime),
            result => result,
        }
    }

    /// Walks the body at each row on its own. No code of a walk is kept, so each row has the
    /// model's whole allowance and their number has no limit but the control's
    fn separate_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        rows: impl Iterator<Item = Vec<CanonValue>>,
        most: usize,
    ) -> R<Rows<CanonValue>> {
        let saved = (self.budget, self.unrolled);
        let mut kept = Vec::new();
        for row in rows {
            self.control.check()?;
            let value = self.probe(|s| {
                let known = row.iter().cloned().map(CoreVal::Static).collect();
                let v = (of.value)(s, known)?;
                Ok(match (v, s.b.top_stmts().is_empty()) {
                    (CoreVal::Static(v), true) => Trial::Folded(Some(v)),
                    _ => Trial::Proof(None),
                })
            });
            (self.budget, self.unrolled) = saved;
            match value {
                Ok(Some(v)) => match (of.kind, v.node()) {
                    (Collect::Filter, Node::Bool(true)) => kept.extend(row),
                    (Collect::Filter, _) => {}
                    (Collect::Map, _) => kept.push(v),
                },
                Ok(None) => return Ok(Rows::Runtime),
                Err(Halt::Fails(_)) => {
                    let failing = Some(row);
                    return Ok(Rows::Known { kept, failing });
                }
                Err(h @ (Halt::Decline(_) | Halt::Halted(_))) => return Err(h),
            }
            if kept.len() >= most {
                break;
            }
        }
        let failing = None;
        Ok(Rows::Known { kept, failing })
    }

    /// How many rows decide what becomes of a set built as `plan` says, one past the most TLC
    /// appends
    pub(in crate::pipeline::specialize) fn rows_before_stop(
        &self,
        plan: SetMaterializationPlan,
    ) -> usize {
        match plan {
            SetMaterializationPlan::Fits => usize::MAX,
            SetMaterializationPlan::CountAppends(_) => {
                usize::try_from(self.vector_limit()).map_or(usize::MAX, |n| n.saturating_add(1))
            }
        }
    }

    /// Raises the error of the row `row`, whose evaluation failed
    pub(in crate::pipeline::specialize) fn raise_row<T>(
        &mut self,
        of: &RowBody<'_, 'a>,
        row: Vec<CanonValue>,
    ) -> R<T> {
        let row = row.into_iter().map(CoreVal::Static).collect();
        (of.value)(self, row)?;
        unsupported(
            DeclineRule::CertainFailure,
            "a large known set whose row fails only as a run evaluates it",
        )
    }
}

/// What a walk does with a member
type Visit<'v, 'a> = &'v dyn Fn(&mut Spec<'a>, CoreVal) -> R<Action>;

/// A product, record set or function set as its factors, in the order TLC ranks their keys
pub(in crate::pipeline::specialize) struct Product {
    /// The key each factor gives the value of, none for a tuple
    keys: Option<Vec<CanonValue>>,
    factors: Vec<Domain>,
}

impl<'a> Spec<'a> {
    /// Visits the members `stream` enumerates, in TLC's order: an alternative for each of a few
    /// known ones, or loops
    pub(in crate::pipeline::specialize) fn each(
        &mut self,
        stream: Stream<'a>,
        st: &St<'a>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        match stream {
            Stream::Concat(parts) => {
                let [first, second] = *parts;
                let a = self.region(|s| s.each(first, st, visit))?;
                let b = self.region(|s| s.each(second, st, visit))?;
                Ok(choose(vec![a, b]))
            }
            Stream::Static(ms) => {
                if self.loops_over(&ms, st) {
                    return self.each_listed(ms, st, visit);
                }
                let alts = (ms.into_iter())
                    .map(|m| self.region(|s| visit(s, CoreVal::Static(m))))
                    .collect::<R<_>>()?;
                Ok(choose(alts))
            }
            Stream::Walked(domain) => self.each_in(domain, visit),
            Stream::Product(product) => self.each_row(product, visit),
            Stream::Tested(base, test) => {
                let tests = Tests {
                    test: &test,
                    then: None,
                };
                self.each_kept(*base, &tests, st, visit)
            }
        }
    }

    /// Visits the members of `stream` that pass `tests`. Each member's path runs them in turn,
    /// so the paths before it have run by then, and none follows one that fails
    fn each_kept(
        &mut self,
        stream: Stream<'a>,
        tests: &Tests<'_, 'a>,
        st: &St<'a>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        let passing = |s: &mut Self, x| s.each_passing(x, Some(tests), st, visit);
        let alternatives: Vec<Stream<'a>> = match stream {
            Stream::Tested(base, test) => {
                let tests = Tests {
                    test: &test,
                    then: Some(tests),
                };
                return self.each_kept(*base, &tests, st, visit);
            }
            Stream::Static(ms) if self.loops_over(&ms, st) => {
                return self.each_listed(ms, st, &passing);
            }
            Stream::Walked(_) | Stream::Product(_) => return self.each(stream, st, &passing),
            Stream::Concat(parts) => (*parts).into(),
            Stream::Static(ms) => (ms.into_iter()).map(|m| Stream::Static(vec![m])).collect(),
        };
        let mut alts = Vec::new();
        for part in alternatives {
            let a = self.region(|s| match part {
                Stream::Static(one) if one.len() == 1 => {
                    let one = one.into_iter().map(CoreVal::Static);
                    let alts = one.map(|x| passing(s, x)).collect::<R<_>>()?;
                    Ok(choose(alts))
                }
                part @ (Stream::Static(_)
                | Stream::Walked(_)
                | Stream::Product(_)
                | Stream::Concat(_)
                | Stream::Tested(..)) => s.each_kept(part, tests, st, visit),
            })?;
            if matches!(a, Action::Disabled) {
                continue;
            }
            let last = raises(&a);
            alts.push(a);
            if last {
                break;
            }
        }
        Ok(choose(alts))
    }

    /// Visits `x` where it passes `tests`
    fn each_passing(
        &mut self,
        x: CoreVal,
        tests: Option<&Tests<'_, 'a>>,
        st: &St<'a>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        let Some(Tests { test, then }) = tests else {
            return visit(self, x);
        };
        let kept = self.keeps(x.clone(), test, st)?;
        match static_bool(&kept) {
            Some(true) => self.each_passing(x, *then, st, visit),
            Some(false) => Ok(Action::Disabled),
            None => {
                let passes = self.branch(|s| s.each_passing(x, *then, st, visit))?;
                Ok(Action::If {
                    cond: kept,
                    then: Box::new(passes),
                    els: Box::new(Action::Disabled),
                })
            }
        }
    }

    /// Visits the members of `domain` by one loop
    fn each_in(&mut self, domain: Domain, visit: Visit<'_, 'a>) -> R<Action> {
        let (bound, x) = self.bound(domain);
        let body = self.looped(|s| s.region(|s| visit(s, x)))?;
        Ok(Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: vec![bound],
            }),
            body: Box::new(body),
        })
    }

    /// Visits the members of `product`, each built from its parts as it is reached
    fn each_row(&mut self, product: Product, visit: Visit<'_, 'a>) -> R<Action> {
        let Product { keys, factors } = product;
        let (plan, parts) = self.rows_plan(factors);
        let body = self.looped(|s| {
            s.region(|s| {
                let x = s.row(keys, parts)?;
                visit(s, x)
            })
        })?;
        Ok(Action::ForEach {
            plan: LoopPlan::Enumerate(plan),
            body: Box::new(body),
        })
    }

    /// The loop over the rows of `factors`, the last varying fastest as TLC enumerates them,
    /// and the part each gives a row
    fn rows_plan(&mut self, factors: Vec<Domain>) -> (IterPlan, Vec<CoreVal>) {
        // a plan's first bound varies fastest
        let (plan, mut parts) = self.plan(factors.into_iter().rev().collect());
        parts.reverse();
        (plan, parts)
    }

    /// The member of a product whose factors give it `parts`
    fn row(&mut self, keys: Option<Vec<CanonValue>>, parts: Vec<CoreVal>) -> R<CoreVal> {
        match keys {
            None => self.make_seq(parts, None),
            Some(keys) => self.make_function(keys.into_iter().zip(parts).collect(), None),
        }
    }

    /// The set `e` as the product of its factors, where it may have more members than code is
    /// written for
    pub(super) fn known_product(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Product>> {
        if !matches!(
            e.kind,
            ExprKind::Product(_) | ExprKind::RecordSet(_) | ExprKind::FuncSet(..)
        ) || self.facts.effects.at(e.id()).any()
        {
            return Ok(None);
        }
        let id = Some(e.id());
        let made = self.attempt(|s| {
            let made = match s.set_val(e, env, st) {
                Ok(set) => s.known_factors(set, id)?,
                Err(Halt::Fails(_)) => None,
                Err(h @ (Halt::Decline(_) | Halt::Halted(_))) => return Err(h),
            };
            made.map_or_else(
                || unsupported(DeclineRule::LazyValue, "a set listed whole"),
                Ok,
            )
        });
        match made {
            Err(Halt::Decline(_)) => Ok(None),
            made => made.map(Some),
        }
    }

    fn known_factors(&mut self, set: SetVal<'a>, id: Option<ExprId>) -> R<Option<Product>> {
        let (keys, sets): (_, Vec<SetVal<'a>>) = match set {
            SetVal::Sourced(set) => return self.known_factors(*set, id),
            SetVal::Product(sets) => (None, sets),
            SetVal::RecordSet(fields) => {
                let mut keys = Vec::with_capacity(fields.len());
                for (name, _) in fields.iter() {
                    keys.push(self.op(self.tree.str(name.clone()), id)?);
                }
                let Some(factors) = (fields.iter())
                    .map(|(_, set)| self.known_factor(set))
                    .collect::<R<Option<Vec<_>>>>()?
                else {
                    return Ok(None);
                };
                return Ok(large(Some(keys), factors));
            }
            SetVal::FuncSet(keys, range) => {
                let (Some((_, keys)), Some(range)) =
                    (self.known_factor(&keys)?, self.known_factor(&range)?)
                else {
                    return Ok(None);
                };
                let Domain::Set(CoreVal::Static(keys)) = keys else {
                    return Ok(None);
                };
                let keys = self.set_members(&keys, id)?.to_vec();
                let factors = vec![range; keys.len()];
                return Ok(large(Some(keys), factors));
            }
            SetVal::Value(_)
            | SetVal::Untold { .. }
            | SetVal::Unsettled(_)
            | SetVal::Doubtful(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Interval(..)
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Either { .. }
            | SetVal::Filter { .. } => return Ok(None),
        };
        let factors = (sets.iter())
            .map(|set| self.known_factor(set))
            .collect::<R<Option<Vec<_>>>>()?;
        Ok(factors.and_then(|factors| large(keys, factors)))
    }

    /// The most members the factor `set` may have, and a loop's domain over them, where both
    /// are known
    fn known_factor(&mut self, set: &SetVal<'a>) -> R<Option<(usize, Domain)>> {
        let domain = match set {
            SetVal::Sourced(set) => return self.known_factor(set),
            SetVal::Value(set) => Domain::Set(set.clone()),
            SetVal::Interval(lo, hi) => self.walked_interval(lo.clone(), hi.clone(), None)?,
            SetVal::Untold { .. }
            | SetVal::Unsettled(_)
            | SetVal::Doubtful(_)
            | SetVal::Listed(_)
            | SetVal::Nat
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
            | SetVal::Either { .. }
            | SetVal::Filter { .. } => return Ok(None),
        };
        let most = match &domain {
            Domain::Set(set @ CoreVal::Dynamic(..)) => self.most(set).map(|n| n as usize),
            Domain::Set(CoreVal::Static(_)) | Domain::Interval { .. } => size(&domain),
        };
        Ok(most.map(|n| (n, domain)))
    }

    /// `e` as a set TLC lists before it uses a member, where only a run knows what its tests
    /// give: the stream of its members, whose tests have all run by then, and how many it has
    pub(in crate::pipeline::specialize) fn listed_stream(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<(Stream<'a>, CoreVal)>> {
        let stream = self.stream(e, env, st)?;
        let Stream::Tested(..) = &stream else {
            return Ok(None);
        };
        Ok((self.count_kept(&stream, st, Some(e.id()))?).map(|count| (stream, count)))
    }

    /// Runs the tests of every member of `stream` in TLC's order, up to the first that fails,
    /// and counts the members they keep, which may be no more than `-maxSetSize`. None where
    /// TLC would list the members in another order
    pub(super) fn count_kept(
        &mut self,
        stream: &Stream<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let mut tests = Vec::new();
        let mut base = stream;
        while let Stream::Tested(inner, test) = base {
            tests.push(test);
            base = inner;
        }
        tests.reverse();
        let (keys, factors) = match base {
            Stream::Static(ms) => {
                let set = self.op(self.tree.set(ms.clone()), id)?;
                // a stream that repeats members, or keeps another order, is no listing
                if self.set_members(&set, id)? != ms.as_slice() {
                    return Ok(None);
                }
                (None, vec![Domain::Set(CoreVal::Static(set))])
            }
            Stream::Walked(domain) => (None, vec![domain.clone()]),
            Stream::Product(Product { keys, factors }) => (Some(keys.clone()), factors.clone()),
            Stream::Concat(_) | Stream::Tested(..) => return Ok(None),
        };
        let most = (factors.iter().map(size)).try_fold(1usize, |n, size| n.checked_mul(size?));
        let fits = most.is_some_and(|n| n as u64 <= self.vector_limit());
        let (plan, parts) = self.rows_plan(factors);
        let zero = self.int(0)?;
        let count = self.fold_loop(zero, FoldSource::Members(plan), id, |s, n| {
            let x = match &keys {
                Some(keys) => s.row(keys.clone(), parts.clone())?,
                None => match parts.as_slice() {
                    [x] => x.clone(),
                    _ => return unsupported(DeclineRule::OperandSort, "a member of several parts"),
                },
            };
            let mut passes = s.bool(true);
            for test in &tests {
                passes = s.short(true, passes, |s| s.keeps(x.clone(), test, st))?;
            }
            let (one, none) = (s.int(1)?, s.int(0)?);
            let added = s.select(passes, one, none)?;
            let n = s.arith(CoreBinOp::Add, n, added, id)?;
            if !fits {
                s.check_count(n.clone(), id)?;
            }
            Ok(n)
        })?;
        Ok(Some(count))
    }

    /// Whether the walk from `st` visits `listed` in loops rather than writing code for each
    fn loops_over(&mut self, listed: &[CanonValue], st: &St) -> bool {
        if listed.len() > MAX_UNROLL {
            return true;
        }
        if !st.mode.action() {
            return false;
        }
        if listed.len() > self.unroll {
            // a loop holds each member in one form
            let sort = sorts::join_all(listed.iter().map(sorts::of_value));
            if !matches!(sort, Sort::Bottom | Sort::Dynamic) {
                return true;
            }
        }
        self.unrolled = self.unrolled.max(listed.len());
        false
    }

    /// Visits `listed` in the order given, repeats included: one loop for each stretch a set
    /// holds in the same order
    fn each_listed(
        &mut self,
        listed: Vec<CanonValue>,
        st: &St<'a>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        let ascends = |a: &CanonValue, b: &CanonValue| self.tree.cmp(a, b) == Ok(Ordering::Less);
        let runs: Vec<_> = listed.chunk_by(ascends).map(<[_]>::to_vec).collect();
        if runs.len() > MAX_UNROLL {
            return too_large("an assignment's members", Some(listed.len()), None);
        }
        let looped = self.attempt(|s| {
            let mut alts = Vec::with_capacity(runs.len());
            for run in runs {
                let set = s.op(s.tree.set(run), None)?;
                alts.push(s.each_in(Domain::Set(CoreVal::Static(set)), visit)?);
            }
            Ok(choose(alts))
        });
        match looped {
            // only each member's own value may tell what the rest of Init does with it
            Err(Halt::Decline(d)) if st.mode == Mode::Init && !d.ran_out() => {
                let alts = (listed.into_iter())
                    .map(|x| self.region(|s| visit(s, CoreVal::Static(x))))
                    .collect::<R<_>>()?;
                Ok(choose(alts))
            }
            looped => looped,
        }
    }
}

/// How many members `domain` has, where that is known
fn size(domain: &Domain) -> Option<usize> {
    match domain {
        Domain::Set(CoreVal::Static(set)) => members(set).map(|xs| xs.len()),
        Domain::Set(CoreVal::Dynamic(..)) => None,
        Domain::Interval { lo, hi } => {
            let (lo, hi) = (i64::from(static_int(lo)?), i64::from(static_int(hi)?));
            usize::try_from((hi - lo + 1).max(0)).ok()
        }
    }
}

/// The product of `factors` where it has more members than code is written for
fn large(keys: Option<Vec<CanonValue>>, factors: Vec<(usize, Domain)>) -> Option<Product> {
    let rows = (factors.iter()).fold(1, |n: usize, (size, _)| n.saturating_mul(*size));
    (rows > MAX_UNROLL).then(|| Product {
        keys,
        factors: factors.into_iter().map(|(_, factor)| factor).collect(),
    })
}

/// A run of integers too long to list, walked from its first to its last
pub(super) fn walked(tree: &warpspec_value::canon::Tree, domain: Domain) -> Domain {
    let Domain::Set(CoreVal::Static(set)) = &domain else {
        return domain;
    };
    match run(set) {
        Some((lo, hi)) => Domain::Interval {
            lo: CoreVal::Static(tree.int(lo)),
            hi: CoreVal::Static(tree.int(hi)),
        },
        None => domain,
    }
}

/// The first and the last of the integers in `set` where it holds every one between them and
/// more than code is written for
pub(in crate::pipeline::specialize) fn run(set: &CanonValue) -> Option<(i32, i32)> {
    let Node::Set(xs) = set.node() else {
        return None;
    };
    if xs.len() <= MAX_UNROLL {
        return None;
    }
    let (Node::Int(lo), Node::Int(hi)) = (xs.first()?.node(), xs.last()?.node()) else {
        return None;
    };
    // the members are distinct and in order
    (i64::from(hi) - i64::from(lo) + 1 == i64::try_from(xs.len()).ok()?).then_some((lo, hi))
}
