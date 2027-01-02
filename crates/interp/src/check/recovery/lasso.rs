//! TLC's recovery of a temporal counterexample the check shows from states it already has,
//! walked for what it generates alone

use warpspec_abi::finalization::LassoClose;
use warpspec_abi::trace_recovery::WorkerObservers;
use warpspec_sema::hir::Expr;

use crate::action::{NextFault, Sink, Succ, action_states, enumerate_init, generation_result};
use crate::check::failure::{At, recovery};
use crate::check::recovery::path::{HeldComparison, compare_held_state};
use crate::check::recovery::{Step, recovered_fault};
use crate::check::search::Search;
use crate::check::witness::Evidence;
use crate::early::Known;
use crate::error::R;
use crate::eval::Deferral;
use crate::eval::Machine;
use crate::finalize::LassoStates;
use crate::fingerprint::kept_tuple;
use crate::list::List;
use crate::regenerated::{Rebuilt, Rewritten};
use crate::value::Value;

/// A temporal counterexample as TLC's liveness printer recovers it
pub(in crate::check) struct Recovered<'a> {
    pub(in crate::check) states: &'a [List<Value>],
    /// The index of the state it steps back to, None for a trace or a lasso that stutters,
    /// whose end TLC recovers no step from
    pub(in crate::check) back: Option<usize>,
}

impl LassoStates {
    /// What TLC's recovery of the lasso generates again
    pub(in crate::check) fn recovered(&self) -> Recovered<'_> {
        Recovered {
            states: &self.states,
            back: match self.close {
                LassoClose::BackTo(to) => Some(to),
                LassoClose::Stutter => None,
            },
        }
    }
}

/// What a state at a level of the search is told apart by
type KeyOf<'a> = &'a dyn Fn(&List<Value>, u64) -> R<Value>;

impl<E: Evidence> Search<'_, '_, E> {
    /// [`regenerate`] over a trace whose states this search tells apart
    pub(in crate::check) fn regenerate(&self, trace: Recovered<'_>) -> R<()> {
        let key = |t: &List<Value>, level| self.key_and_state(t, level).map(|(key, _)| key);
        let view = self.prog.plan.view.is_some();
        regenerate(self.m, self.init, trace, view.then_some(&key as KeyOf<'_>))
    }
}

impl<E: Evidence> Search<'_, '_, E> {
    /// Counts and writes to a graph the successors of kept state `i` once more, for TLC's
    /// replay of an error its liveness step raised there: the whole expansion, as Next did not
    /// raise
    pub(in crate::check) fn regenerate_expansion(&self, i: u32) -> R<()> {
        let m = self.m;
        if m.prog.draws_graph() {
            m.output.regenerated.write(m, Rewritten::Row)?;
        }
        if !m.prog.coverage {
            return Ok(());
        }
        let path = self.path(&At::Kept(i));
        let states: Vec<_> = path.iter().map(|step| step.0.clone()).collect();
        let taken = m.recounting(|| step(m, &states, &mut |_| Ok(false)));
        *m.search.trace_prefix.borrow_mut() = None;
        taken?.map(drop).map_err(|f| recovered_fault(f.fault))
    }

    /// Takes the step from the end of `path` to its successor `to` again, as TLC does after the
    /// path to print a state it then cannot (`Tool.getState`): with what Next prints and writes,
    /// every action through the one that gives a state equal to `to`, or all where none does
    /// because its values compare with nothing
    pub(in crate::check) fn rebuild_unprinted(&self, path: &[Step], to: &List<Value>) -> R<()> {
        let m = self.m;
        if !m.prog.coverage && m.prog.observe_counterexample == WorkerObservers::None {
            return Ok(());
        }
        let states: Vec<_> = path.iter().map(|step| step.0.clone()).collect();
        let mut same = |t: &List<Value>| {
            // TLC compares once the action has finished, so this must be pure
            let _deferred = m.defer(Deferral::Verification);
            let held =
                m.fast_tool(|| compare_held_state(to, t, &m.prog.state_order, m.budget()))?;
            Ok(held == HeldComparison::Equal)
        };
        let taken = step(m, &states, &mut same);
        *m.search.trace_prefix.borrow_mut() = None;
        // an error of its own ends the step as it ends TLC's
        taken.map(drop)
    }
}

/// Counts the states TLC generates recovering `trace`, for a run whose coverage shows them:
/// all of Init, then of each step every action through the one that gives its state, which is
/// known by its `view` where the spec has one. The run has shown that the walk changes
/// nothing it could print or write
pub(in crate::check) fn regenerate<'p>(
    m: &Machine<'p>,
    init: &'p Expr,
    trace: Recovered<'_>,
    view: Option<KeyOf<'_>>,
) -> R<()> {
    if !m.prog.coverage {
        return Ok(());
    }
    let walked = m.recounting(|| m.with_levels(0, None, || walk(m, init, trace, view)));
    *m.search.trace_prefix.borrow_mut() = None;
    walked
}

fn walk<'p>(
    m: &Machine<'p>,
    init: &'p Expr,
    Recovered { states, back }: Recovered<'_>,
    view: Option<KeyOf<'_>>,
) -> R<()> {
    let mut buf = vec![None; m.prog.hir.vars.len()];
    let mut emit = |_: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
        m.output.regenerated.initial();
        Ok(true)
    };
    let mut sink = Sink::new(&mut emit);
    m.output
        .regenerated
        .of_init(true, || enumerate_init(m, init, &mut buf, &mut sink, None))
        .map_err(|f| recovered_fault(f.fault))?;
    let closing = back.and_then(|to| states.get(to));
    for (from, to) in (1..).zip(states.iter().skip(1).chain(closing)) {
        let kept = kept_tuple(to, m.budget())?;
        let want = (view.map(|view| view(to, from as u64 + 1))).transpose()?;
        let mut same = |t: &List<Value>| {
            Ok(match (view, &want) {
                (Some(view), Some(want)) => view(t, from as u64 + 1)? == *want,
                _ => kept_tuple(t, m.budget())? == kept,
            })
        };
        let taken = step(m, &states[..from], &mut same);
        if !taken?.map_err(|f| recovered_fault(f.fault))? {
            return Err(recovery(
                "a step of a temporal counterexample Next does not give again",
            ));
        }
    }
    Ok(())
}

/// Generates the successors of the last state of `trace`, every action through the one that
/// gives a state that is the `same`, if any does
fn step(
    m: &Machine<'_>,
    trace: &[List<Value>],
    same: &mut dyn FnMut(&List<Value>) -> R<bool>,
) -> R<Result<bool, NextFault>> {
    let Some(from) = trace.last() else {
        return Ok(Ok(false));
    };
    let actions = m
        .next_actions()
        .map_err(|_| recovery("the actions of a counterexample"))?
        .len();
    if m.prog.uses_trace {
        let prefix = trace.iter().map(|s| m.state_record(s)).collect::<R<_>>()?;
        *m.search.trace_prefix.borrow_mut() = Some(prefix);
    }
    let _level = m.at_level(trace.len() as u64);
    if m.prog.uses_random_search {
        m.seed_state_rng(from);
    }
    let mut buf = vec![None; m.prog.hir.vars.len()];
    let mut found = false;
    for index in 0..actions {
        let mut rebuilt = Rebuilt::new(m, true);
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
            rebuilt.next(act);
            found = found || same(&t.to_list())?;
            Ok(true)
        };
        buf.fill(None);
        let taken = action_states(m, from, &mut buf, index, &mut Sink::new(&mut emit));
        if let Err(f) = taken {
            rebuilt.raised(f.split);
            return generation_result(Err(f));
        }
        rebuilt.ended();
        if found {
            break;
        }
    }
    Ok(Ok(found))
}
