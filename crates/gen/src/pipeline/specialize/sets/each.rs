//! The members of a large known set: what its rows are, and the walk that visits them
//!
//! A set known at compile time with more members than code is written for is a constant. Its
//! rows are evaluated once, here, in the order TLC evaluates them, up to the first that fails,
//! and a run reads the finished set from a table. Nothing is evaluated before the walk reaches
//! the set: where it is reached only under a condition, so is the error its rows raise

use std::cmp::Ordering;

use warpspec_lir::budget::NODE_LIMIT;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

use super::super::action::choose;
use super::super::entries::SetMaterializationPlan;
use super::super::{Halt, MAX_UNROLL, R, Spec, St, Trial, sorts, too_large, unsupported};
use crate::pipeline::core_ir::eval::{Evaluator, Stop};
use crate::pipeline::core_ir::{
    Action, Collect, CoreVal, Domain, IterPlan, LoopPlan, Sort, TempId,
};

/// The most members a known set may have for the compiler to list it
pub(in crate::pipeline::specialize) const KNOWN: usize = 1 << 22;

/// The most work the rows of one set may take between them where each is walked on its own
const ROW_WORK: u64 = 4 * NODE_LIMIT.get();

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
            ops::product_rows(dims.clone(), KNOWN, "the contexts of a bound"),
            id,
        )?;
        match self.shared_rows(of, &sorts, rows.map(Ok), most)? {
            Rows::Runtime => {}
            known @ Rows::Known { .. } => return Ok(known),
        }
        let rows = self.op(
            ops::product_rows(dims, KNOWN, "the contexts of a bound"),
            id,
        )?;
        self.separate_rows(of, rows, most)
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

    /// Walks the body at each row on its own. No code of a walk is kept, so the walks share
    /// [`ROW_WORK`] instead of the model's own allowance
    fn separate_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        rows: impl Iterator<Item = Vec<CanonValue>>,
        most: usize,
    ) -> R<Rows<CanonValue>> {
        let saved = (self.budget, self.unrolled);
        let mut left = ROW_WORK;
        let mut kept = Vec::new();
        for row in rows {
            let value = self.probe(|s| {
                let known = row.iter().cloned().map(CoreVal::Static).collect();
                let v = (of.value)(s, known)?;
                Ok(match (v, s.b.top_stmts().is_empty()) {
                    (CoreVal::Static(v), true) => Trial::Folded(Some(v)),
                    _ => Trial::Proof(None),
                })
            });
            let spent = self.budget.since(saved.0);
            (self.budget, self.unrolled) = saved;
            let Some(rest) = left.checked_sub(spent) else {
                return unsupported(format!(
                    "a large known set with more than {ROW_WORK} steps of work"
                ));
            };
            left = rest;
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
        unsupported("a large known set whose row fails only as a run evaluates it")
    }
}

/// What a walk does with a member
type Visit<'v, 'a> = &'v dyn Fn(&mut Spec<'a>, CoreVal) -> R<Action>;

impl<'a> Spec<'a> {
    /// Whether the walk from `st` visits `listed` in loops rather than writing code for each
    pub(in crate::pipeline::specialize) fn loops_over(
        &mut self,
        listed: &[CanonValue],
        st: &St,
    ) -> bool {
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
    pub(in crate::pipeline::specialize) fn each_listed(
        &mut self,
        listed: Vec<CanonValue>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        let ascends = |a: &CanonValue, b: &CanonValue| self.tree.cmp(a, b) == Ok(Ordering::Less);
        let runs: Vec<_> = listed.chunk_by(ascends).map(<[_]>::to_vec).collect();
        if runs.len() > MAX_UNROLL {
            return too_large("an assignment's members", Some(listed.len()), None);
        }
        let mut alts = Vec::with_capacity(runs.len());
        for run in runs {
            let set = self.op(self.tree.set(run), None)?;
            let (bound, x) = self.bound(Domain::Set(CoreVal::Static(set)));
            let body = self.looped(|s| s.region(|s| visit(s, x)))?;
            alts.push(Action::ForEach {
                plan: LoopPlan::Enumerate(IterPlan {
                    bounds: vec![bound],
                }),
                body: Box::new(body),
            });
        }
        Ok(choose(alts))
    }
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
