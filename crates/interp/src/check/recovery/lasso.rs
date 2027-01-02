//! TLC's recovery of a temporal counterexample the check shows from states it already has,
//! walked for what it generates alone

use warpspec_abi::finalization::LassoClose;
use warpspec_sema::hir::Expr;

use crate::action::{Sink, Succ, action_states, enumerate_init};
use crate::check::failure::recovery;
use crate::check::recovery::recovered_fault;
use crate::check::search::Search;
use crate::check::witness::Evidence;
use crate::early::Known;
use crate::error::R;
use crate::eval::{Deferral, Machine};
use crate::finalize::LassoStates;
use crate::fingerprint::kept_tuple;
use crate::list::List;
use crate::regenerated::Rebuilt;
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
    let (prints, regs, rng) = (
        m.output.prints.len(),
        m.registers.values.borrow().clone(),
        m.rng_state(),
    );
    let walked = {
        let _deferred = m.defer_as(Deferral::Liveness);
        m.with_levels(0, None, || walk(m, init, trace, view))
    };
    m.set_rng_state(rng);
    m.output.prints.truncate(prints);
    *m.registers.values.borrow_mut() = regs;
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
    enumerate_init(m, init, &mut buf, &mut Sink::new(&mut emit), None)
        .map_err(|f| recovered_fault(f.fault))?;
    let actions = m
        .next_actions()
        .map_err(|_| recovery("the actions of a temporal counterexample"))?
        .len();
    let closing = back.and_then(|to| states.get(to));
    let steps = states.iter().zip(states.iter().skip(1).chain(closing));
    for (level, (from, to)) in (1..).zip(steps) {
        if m.prog.uses_trace {
            let shown = states.iter().take(level as usize);
            let prefix = shown.map(|s| m.state_record(s)).collect::<R<_>>()?;
            *m.search.trace_prefix.borrow_mut() = Some(prefix);
        }
        let kept = kept_tuple(to, m.budget())?;
        let want = view.map(|view| view(to, level + 1)).transpose()?;
        let _level = m.at_level(level);
        if m.prog.uses_random_search {
            m.seed_state_rng(from);
        }
        let mut found = false;
        for index in 0..actions {
            let mut rebuilt = Rebuilt::new(m, true);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
                rebuilt.next(act);
                if !found {
                    let t = t.to_list();
                    found = match (view, &want) {
                        (Some(view), Some(want)) => view(&t, level + 1)? == *want,
                        _ => kept_tuple(&t, m.budget())? == kept,
                    };
                }
                Ok(true)
            };
            buf.fill(None);
            action_states(m, from, &mut buf, index, &mut Sink::new(&mut emit))
                .map_err(|f| recovered_fault(f.fault))?;
            rebuilt.ended();
            if found {
                break;
            }
        }
        if !found {
            return Err(recovery(
                "a step of a temporal counterexample Next does not give again",
            ));
        }
    }
    Ok(())
}
