//! Iterative deepening uses the same admission, checks and trace recovery as BFS

use std::rc::Rc;

use warpspec_abi::wire::claim;

use crate::action::{Sink, Succ, generation_result};
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::memory::BudgetedVec;
use crate::par::ParPool;
use crate::value::Value;

use crate::check::failure::{Broken, Failure};
use crate::check::limits::Progress;
use crate::check::recovery::RecoverFrom;
use crate::check::report::{InitCount, Stats, Trace};
use crate::check::search::Search;
use crate::check::store::node_id;
use crate::check::verdict::{CheckError, NextCause, Replay, Verdict};
use crate::check::witness::{Evidence, RowPlan, mismatch, require};
use warpspec_abi::search_counts::DfidCounts;
use warpspec_abi::wire::claim::{Admission, DfidExit, SearchExit, Visit};

/// Whether the search totals already include the vectors built during replay
pub(super) enum ReplayCounts {
    Included,
    AddVectors,
}

/// A full vector must fit before any state in it can be checked
#[derive(Default)]
pub(super) struct Batch(BudgetedVec<(Vec<Option<Value>>, crate::action::Act)>);

impl Batch {
    pub(super) fn check_size(len: usize, limit: u64) -> R<()> {
        if len as u64 >= limit {
            return Err(Fault::eval(format!(
                "Too many possible next states for the last state in the trace (>{limit})."
            )));
        }
        Ok(())
    }

    pub(super) fn collect(
        &mut self,
        m: &Machine<'_>,
        vars: &[Option<Value>],
        act: &crate::action::Act,
    ) -> R<bool> {
        Self::check_size(self.0.len(), m.prog.max_set_size)?;
        let label = || "DFID action vector".to_owned();
        m.limits.memory.admit_value_growth(
            (vars.len() as u64).saturating_mul(std::mem::size_of::<Option<Value>>() as u64),
            label,
        )?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(vars.len())
            .map_err(|_| m.limits.memory.refuse(label()))?;
        values.extend_from_slice(vars);
        self.0
            .push((values, act.clone()), Some(&m.limits.memory), label)?;
        Ok(true)
    }

    pub(super) fn states(self) -> BudgetedVec<(Vec<Option<Value>>, crate::action::Act)> {
        self.0
    }
}

pub(super) fn stats(claim: &claim::ExitClaim, counts: DfidCounts) -> R<Stats> {
    let SearchExit::Dfid(end) = claim.outcome() else {
        return Err(mismatch());
    };
    let (generated, distinct, depth) = match end {
        DfidExit::Finished { initial, depth, .. } => (initial.size, initial.inserted, *depth),
        DfidExit::InitFailure(_) => (counts.generated, counts.distinct, 1),
        DfidExit::ExpansionFailure(e) => {
            let roots = &e.history.roots;
            let distinct = roots
                .iter()
                .filter(|c| c.admission == Admission::New)
                .count() as u64;
            let mut deepest = 1;
            for row in &e.history.rows {
                let Visit::Iteration { depth, .. } = row.visit else {
                    return Err(mismatch());
                };
                if row
                    .emissions
                    .iter()
                    .any(|e| e.candidate.admission == Admission::New)
                {
                    deepest = deepest.max(depth.get() + 1);
                }
            }
            (roots.len() as u64, distinct, deepest)
        }
    };
    Ok(Stats {
        init: Some(InitCount {
            generated,
            distinct,
        }),
        generated: counts.generated,
        distinct: counts.distinct,
        depth,
        ..Stats::default()
    })
}

impl<E: Evidence> Search<'_, '_, E> {
    pub(super) fn deepen(
        &mut self,
        _: &mut dyn FnMut(Progress),
        initial: BudgetedVec<u32>,
        _: Option<ParPool>,
    ) -> R<(Verdict, Option<Trace>)> {
        // DFIDModelChecker returns after Init if there are no actions to try
        if self.m.actions.get().is_some_and(Vec::is_empty) {
            return Ok((Verdict::Passed, None));
        }
        let roots = vec![(); initial.len()];
        let walk = self.dfid.as_mut().ok_or_else(mismatch)?;
        for &id in initial.iter() {
            require(walk.discover() == id as usize)?;
        }
        loop {
            let walk = self.dfid.as_mut().ok_or_else(mismatch)?;
            let Some((id, ())) = walk.next(&roots) else {
                return Ok((Verdict::Passed, None));
            };
            let depth = walk.path().len() as u64;
            let replay = walk.iteration() + 1 < walk.bound();
            if let Some(result) = self.dfid_parent(node_id(id)?, depth, replay)? {
                return Ok(result);
            }
            self.dfid.as_mut().ok_or_else(mismatch)?.expanded(id);
        }
    }

    // TLC builds a whole StateVec before checking any successor of that action
    pub(super) fn dfid_parent(
        &mut self,
        id: u32,
        depth: u64,
        replay: bool,
    ) -> R<Option<(Verdict, Option<Trace>)>> {
        let source = self.nodes[id as usize].state.clone();
        let mut buf = vec![None; source.len()];
        let mut fresh = BudgetedVec::new();
        let mut emitted = 0u64;
        let m = self.m;
        if self.prog.uses_trace {
            *m.search.trace_prefix.borrow_mut() = Some(self.trace_records(id)?);
        }
        if self.prog.uses_random_search {
            m.seed_state_rng(&source);
        }
        let fail = |search: &mut Self, f: Failure, counts, buf: &mut Vec<_>| {
            search.claimed_totals()?;
            let f = E::accept(search, f)?;
            let decision = search.recover(RecoverFrom::Verified(&f))?;
            // only a subsequent iteration can run TLC's call-stack tool
            let result = if replay && f.keeps_call_stack() {
                search.replay_actions(id, &source, depth, buf, &f, counts)?
            } else {
                (Replay::Skipped, None)
            };
            search.failed_after(f, result, decision).map(Some)
        };
        for index in 0..self.recovery_actions()? {
            let mut batch = Batch::default();
            let mut collect =
                |vars: &[Option<Value>], act: &crate::action::Act| batch.collect(m, vars, act);
            m.search.level.set(depth);
            m.enter_stage(crate::eval::Stage::Ordered);
            let result = crate::action::action_states(
                m,
                &source,
                &mut buf,
                index,
                &mut Sink::Batch(&mut collect),
            );
            m.enter_stage(crate::eval::Stage::Search);
            buf.fill(None);
            match generation_result(result)? {
                Ok(0) => {}
                Ok(_) => return Err(Fault::unsupported("DFID action composition counts")),
                Err(f) => {
                    self.evidence.generated(f.split)?;
                    // a generation fault's claim already counts the earlier vectors twice
                    let counts = match self.evidence.row_plan() {
                        RowPlan::Claimed(_) => ReplayCounts::Included,
                        RowPlan::Counted => ReplayCounts::AddVectors,
                    };
                    let (message, cause) =
                        CheckError::generation(f.fault, f.partial.is_some(), f.in_compose)?;
                    let failure = Failure::Next(Broken {
                        from: id,
                        action: f.action,
                        message,
                        cause,
                        successor: f.partial.map(|p| (Rc::from(p.vars), p.label)),
                        then_deadlocked: false,
                    });
                    return fail(self, failure, counts, &mut buf);
                }
            }
            let batch = batch.states();
            self.credit(batch.len() as u64)?;
            for (values, act) in batch {
                let Some(t) = Succ::complete(&values) else {
                    self.evidence.generated(Some(act.split()))?;
                    let missing: Vec<&str> = values
                        .iter()
                        .enumerate()
                        .filter(|(_, v)| v.is_none())
                        .map(|(j, _)| self.prog.hir.vars[j].as_str())
                        .collect();
                    let (noun, verb) = match missing.len() {
                        1 => ("variable", "is"),
                        _ => ("variables", "are"),
                    };
                    let message = CheckError::Incomplete(format!(
                        "Successor state is not completely specified by the next-state action. The following {noun} {verb} not defined: {}.",
                        missing.join(", ")
                    ));
                    let failure = Failure::Next(Broken {
                        from: id,
                        action: Some(act.name.clone()),
                        message,
                        cause: NextCause::Incomplete,
                        successor: Some((Rc::from(values), act.label())),
                        then_deadlocked: false,
                    });
                    return fail(self, failure, ReplayCounts::Included, &mut buf);
                };
                let fault = self.successor(
                    id,
                    0,
                    emitted,
                    &source,
                    t,
                    &act,
                    &Known::NONE,
                    depth + 1,
                    &mut fresh,
                )?;
                if let Some(f) = fault {
                    return fail(self, f, ReplayCounts::AddVectors, &mut buf);
                }
                emitted += 1;
                self.within_limits()?;
            }
        }
        if emitted == 0 && self.prog.check_deadlock {
            return fail(
                self,
                Failure::Deadlock(id),
                ReplayCounts::Included,
                &mut buf,
            );
        }
        Ok(None)
    }

    pub(super) fn credit(&mut self, count: u64) -> R<()> {
        self.stats.generated = self
            .stats
            .generated
            .checked_add(count)
            .ok_or_else(|| Fault::unsupported("DFID count overflow"))?;
        Ok(())
    }

    /// Takes the claimed search's totals at its failure, which the witness's own path cannot
    /// pass
    fn claimed_totals(&mut self) -> R<()> {
        if let RowPlan::Claimed(stats) = self.evidence.row_plan() {
            require(
                stats.generated >= self.stats.generated
                    && stats.distinct >= self.stats.distinct
                    && stats.depth >= self.depth()
                    && stats.depth <= self.depth().saturating_add(1),
            )?;
            self.stats = stats;
            self.install_counts();
        }
        Ok(())
    }
}
