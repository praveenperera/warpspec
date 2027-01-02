//! TLC's revisit of a state it expanded: each new pair of it and a tableau particle steps
//! again, answered from what the graph recorded where that can only give the same

use super::atoms::{state_atom, step_atom, step_label};
use super::recorded::Kept;
use super::rows::{EdgeRows, StateRow};
use super::{PAIR_BYTES, Stop, tested};
use crate::action::Label;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::list::List;
use crate::live::formula::Plan;
use crate::live::order::{OrderRefusal, Row};
use crate::memory::BudgetedVec;
use crate::value::Value;
use warpspec_tableau::tlc_graph::Expand;
use warpspec_tableau::tlc_schedule::{Read, Solution};

/// What TLC's revisit of an expanded state asks of the search: Next on it again, and the kept
/// state each successor is
pub(crate) trait Regenerate<'p> {
    /// How many actions Next splits into (`Tool.getActions`)
    fn actions(&mut self) -> R<usize>;
    /// Every successor action `action` gives from `s`, the state at depth `level`, each with
    /// the action that gives it, generated before any is checked (`Tool.getNextStates`)
    fn next_states(
        &mut self,
        action: usize,
        s: &[Value],
        level: u64,
    ) -> R<Vec<(List<Value>, Label)>>;
    /// Takes the successors of kept state `state` from its own expansion, which met each of
    /// them, in place of every [`Self::next_states`] on it
    fn repeated(&mut self, state: u32);
    /// The kept state successor `t` of `s`, at depth `level`, is, where the CONSTRAINT and the
    /// ACTION_CONSTRAINT keep it (`isInModel`, `isInActions`, then its fingerprint)
    fn kept(&mut self, s: &[Value], t: &List<Value>, level: u64) -> R<Option<u32>>;
}

/// A search that never revisits a state, for a graph with no tableau to step through
pub(crate) struct NoRevisits;

impl<'p> Regenerate<'p> for NoRevisits {
    fn actions(&mut self) -> R<usize> {
        Err(no_revisit())
    }
    fn next_states(&mut self, _: usize, _: &[Value], _: u64) -> R<Vec<(List<Value>, Label)>> {
        Err(no_revisit())
    }
    fn repeated(&mut self, _: u32) {}
    fn kept(&mut self, _: &[Value], _: &List<Value>, _: u64) -> R<Option<u32>> {
        Err(no_revisit())
    }
}

fn no_revisit() -> Fault {
    Fault::unsupported("TLC's liveness revisit of an expanded state outside the search")
}

/// A state as TLC's liveness step evaluates it: its values and its level
#[derive(Clone)]
pub(super) struct Visit {
    pub(super) values: List<Value>,
    pub(super) level: u64,
    /// The graph state these values are, in its own representation
    pub(super) stored: Option<u32>,
}

/// Edges of completed expansions and the row still being evaluated, both sorted by target
pub(super) struct RevisitEdges<'a> {
    pub(super) off: &'a [usize],
    pub(super) dst: &'a [u32],
    pub(super) bits: &'a [u64],
    pub(super) width: usize,
    pub(super) succs: &'a [(u32, Visit)],
    pub(super) rows: &'a EdgeRows,
}

impl RevisitEdges<'_> {
    fn check(&self, from: u32, to: u32, k: usize, label: &str, value: bool) -> R<()> {
        let start = self.off[from as usize];
        let agrees = |bits: &[u64]| (bits[k / 64] >> (k % 64) & 1 != 0) == value;
        let matches = if let Some(&end) = self.off.get(from as usize + 1) {
            let targets = &self.dst[start..end];
            let first = targets.partition_point(|&v| v < to);
            let last = targets.partition_point(|&v| v <= to);
            first < last && (first..last).all(|i| agrees(&self.bits[(start + i) * self.width..]))
        } else {
            let first = self.succs.partition_point(|(v, _)| *v < to);
            let last = self.succs.partition_point(|(v, _)| *v <= to);
            first < last && (first..last).all(|i| agrees(self.rows.row(i)))
        };
        if !matches {
            return Err(Fault::unsupported(format!(
                "no consistent recorded edge for liveness atom {label} on a revisit"
            )));
        }
        Ok(())
    }
}

/// What TLC's tableau graph evaluates on a revisit, with the run's effects: atoms on the
/// states it meets, checked against what the search recorded of their own states, and Next
/// again through the search. A graph of orbits decides no PROPERTY, and the states of an orbit
/// may differ in an atom, so there nothing is checked against the record
pub(super) struct Revisits<'a, 'p> {
    pub(super) m: &'a Machine<'p>,
    pub(super) plan: &'a Plan<'p>,
    pub(super) solution: &'a Solution,
    pub(super) orbits: bool,
    pub(super) edges: Option<RevisitEdges<'a>>,
    pub(super) kept: Kept<'a>,
    pub(super) sbits: &'a mut BudgetedVec<u64>,
    pub(super) sbits_set: &'a mut BudgetedVec<u64>,
    pub(super) sw: usize,
    pub(super) regen: &'a mut dyn Regenerate<'p>,
    pub(super) row: &'a mut Row,
    pub(super) pairs: usize,
}

impl<'p> Revisits<'_, 'p> {
    /// State atom `k` on `s`, checked against the shared graph state under VIEW
    fn state(&mut self, k: usize, at: u32, s: &Visit) -> Result<bool, Stop> {
        if s.stored == Some(at)
            && self.kept.settled(at)
            && let Some(value) = tested(self.sbits, self.sbits_set, self.sw, at, k)
        {
            return Ok(value);
        }
        let atom = &self.plan.state[k];
        let _level = self.m.at_level(s.level);
        let value = state_atom(self.m, atom, &s.values).map_err(|f| Stop::at(atom, f))?;
        if !self.orbits {
            StateRow::new(at, self.sw, self.sbits, self.sbits_set).record(k, &atom.label, value)?;
        }
        Ok(value)
    }
}

impl<'p> Expand for Revisits<'_, 'p> {
    type State = Visit;
    type Err = Stop;

    fn grow(&mut self) -> Result<(), Stop> {
        self.pairs += 1;
        let pairs = self.pairs;
        self.m.limits.memory.charge(PAIR_BYTES, || {
            format!("TLC's tableau graph of {pairs} pairs")
        })?;
        Ok(())
    }

    fn full(&mut self) -> Stop {
        Fault::unsupported("TLC's tableau graph past 4294967295 particles or pairs").into()
    }

    fn consistent(&mut self, p: u32, at: u32, s: &Visit) -> Result<bool, Stop> {
        let (schedule, particle) = (&self.plan.schedule, &self.solution.particles[p as usize]);
        schedule.consistent(particle, |k| self.state(k, at, s))
    }

    fn check_state(&mut self, at: u32, s: &Visit) -> Result<(), Stop> {
        let plan = self.plan;
        for &k in &self.solution.state_checks {
            plan.schedule.check_state(k, |k| self.state(k, at, s))?;
        }
        Ok(())
    }

    fn check_action(&mut self, from: u32, to: u32, s: &Visit, t: &Visit) -> Result<(), Stop> {
        // the expansion of `from` ran these checks on this step before any revisit
        if self.kept.exact(from) && s.stored == Some(from) && t.stored == Some(to) {
            return Ok(());
        }
        let (m, plan) = (self.m, self.plan);
        let next = (t.level != s.level + 1).then_some(t.level);
        for &check in &self.solution.action_checks {
            let bit = plan.schedule.check_action(check, |read| match read {
                Read::State(k) => self.state(k, from, s),
                Read::Step(k) => {
                    let atom = &plan.step[k];
                    m.with_levels(s.level, next, || step_atom(m, atom, &s.values, &t.values))
                        .map_err(|f| Stop::at(atom, f))
                }
            })?;
            if let Some((k, value)) = bit.filter(|_| !self.orbits) {
                self.edges
                    .as_ref()
                    .expect("only expansions revisit edges")
                    .check(from, to, k, step_label(plan, k), value)?;
            }
        }
        Ok(())
    }

    fn actions(&mut self) -> Result<usize, Stop> {
        Ok(self.regen.actions()?)
    }

    fn next_states(&mut self, action: usize, s: &Visit) -> Result<Vec<Visit>, Stop> {
        let level = s.level + 1;
        if let Some(from) = s.stored
            && self.kept.exact(from)
        {
            self.m.budget().tick()?;
            if action == 0 {
                self.regen.repeated(from);
            }
            // every action's successors at the first, as none is checked again between them
            let successors = (action == 0).then(|| self.kept.successors(from));
            return Ok(successors
                .into_iter()
                .flatten()
                .map(|to| Visit {
                    values: self.kept.states[to as usize].clone(),
                    level,
                    stored: Some(to),
                })
                .collect());
        }
        Ok(self
            .regen
            .next_states(action, &s.values, s.level)?
            .into_iter()
            .map(|(values, _)| Visit {
                values,
                level,
                stored: None,
            })
            .collect())
    }

    fn kept(&mut self, s: &Visit, t: &Visit) -> Result<Option<u32>, Stop> {
        // only an exact expansion gives a successor by its number, which its checks kept
        if t.stored.is_some() {
            return Ok(t.stored);
        }
        Ok(self.regen.kept(&s.values, &t.values, t.level)?)
    }

    fn candidate(&mut self, i: usize) -> Result<(), Stop> {
        let succs = self
            .edges
            .as_ref()
            .expect("only expansions revisit edges")
            .succs;
        let id = succs[i].0;
        if (i > 0 && succs[i - 1].0 == id) || succs.get(i + 1).is_some_and(|s| s.0 == id) {
            return Err(OrderRefusal::View.fault().into());
        }
        Ok(())
    }

    fn begin_pair(&mut self, pair: u32, s: &Visit) {
        self.row.begin_pair(self.m, pair, s.level);
    }

    fn end_pair(&mut self, pair: u32) {
        self.row.end_pair(self.m, pair);
    }

    fn reorder(&mut self) {
        self.row.reorder();
    }

    fn reached(&mut self, pair: u32, s: &Visit, root: bool) -> Result<(), Stop> {
        Ok(self.row.reached(pair, s.level, root)?)
    }

    fn enter(&mut self) {
        self.row.enter(self.m);
    }
}
