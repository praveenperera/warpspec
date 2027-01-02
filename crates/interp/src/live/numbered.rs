//! TLC's revisits of the states a search expanded, over the numbers the search found them by
//!
//! [`Recorder`](super::Recorder) walks TLC's tableau graph with every effect of its atoms, for
//! the verdict. Where the verdict comes from elsewhere, from a compiled search or under a
//! SYMMETRY from a search of every state, only what TLC's coverage counts of the walk is
//! missing: the states it generates stepping a state again from each new node of a tableau.
//! That takes the numbers of a state's successors and which particles are consistent with a
//! state, which its first expansion settles

use std::collections::BTreeSet;

use warpspec_tableau::tlc_graph::{Expand, TlcGraph};
use warpspec_tableau::tlc_schedule::Read;

use super::formula::Plan;
use super::graph::{AtomFault, PAIR_BYTES, state_atom, step_atom};
use crate::error::{Fault, R};
use crate::eval::{Deferral, Machine};
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::regenerated::ActionRows;
use crate::value::Value;

/// TLC's tableau graphs over the states a search numbers in the order it finds them, which it
/// expands in the same order
pub(crate) struct NumberedWalk {
    graphs: Vec<TlcGraph>,
    /// Where each solution's particles start in a state's row of `holds`, and its words
    at: Vec<usize>,
    width: usize,
    /// The particles consistent with each state
    holds: BudgetedVec<u64>,
    /// The states a particle of a solution raised on, which ends TLC's step that reaches one
    raised: BTreeSet<(u32, usize)>,
    /// The states each expanded one steps to, ascending, and where each row starts
    targets: BudgetedVec<u32>,
    starts: BudgetedVec<usize>,
    /// Where each successor of the state being expanded went, none for one pruned
    row: Vec<Option<u32>>,
    /// TLC's step raised, so it takes no other
    ended: bool,
    pairs: u64,
}

/// A stopped expansion made again in full, as TLC makes it on a revisit
pub(crate) struct Regenerated {
    /// How many successors each action gave, by its index
    pub(crate) counts: Vec<(usize, u64)>,
    /// The kept states among them
    pub(crate) targets: Vec<u32>,
    /// An action raised, which ends TLC's step
    pub(crate) raised: bool,
}

/// Makes a stopped expansion again
pub(crate) type Regenerate<'a> = &'a dyn Fn() -> R<Regenerated>;

/// The values of states by their numbers
pub(crate) type ReadStates<'a> = &'a dyn Fn(&[u32]) -> R<Vec<List<Value>>>;

/// How the search left a state it expanded
#[derive(Clone, Copy, Default)]
pub(crate) struct RowEnd<'a> {
    /// It stopped at a failure before it met every successor
    pub(crate) stopped: Option<Regenerate<'a>>,
    /// An atom of TLC's liveness step there raised
    pub(crate) raised: Option<ReadStates<'a>>,
}

impl NumberedWalk {
    /// The walk TLC makes for `plan`, None where no check has a tableau
    pub(crate) fn of(plan: &Plan<'_>) -> Option<Self> {
        let solutions = &plan.schedule.solutions;
        let mut particles = 0;
        let at = solutions.iter().map(|s| {
            let at = particles;
            particles += s.particles.len();
            at
        });
        let at: Vec<usize> = at.collect();
        (particles > 0).then(|| Self {
            graphs: solutions.iter().map(TlcGraph::of).collect(),
            at,
            width: particles.div_ceil(64),
            holds: BudgetedVec::new(),
            raised: BTreeSet::new(),
            targets: BudgetedVec::new(),
            starts: BudgetedVec::new(),
            row: Vec::new(),
            ended: false,
            pairs: 0,
        })
    }

    /// How many states the walk knows
    pub(crate) fn found(&self) -> usize {
        self.holds.len() / self.width
    }

    /// The search found `state` at `level`, an initial one where `root`
    pub(crate) fn state<'p>(
        &mut self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        state: &[Value],
        level: u64,
        root: bool,
    ) -> R<()> {
        let id = u32::try_from(self.found())
            .map_err(|_| Fault::unsupported("TLC's tableau graph past 4294967295 states"))?;
        let base = self.holds.len();
        self.holds
            .resize(base + self.width, 0, Some(&m.limits.memory), || {
                "the particles of each state".into()
            })?;
        let _deferred = m.defer_as(Deferral::Liveness);
        let _level = m.at_level(level);
        let mut known = vec![None; plan.state.len()];
        for (si, solution) in plan.schedule.solutions.iter().enumerate() {
            for (p, particle) in solution.particles.iter().enumerate() {
                let held = plan.schedule.consistent(particle, |k| {
                    if let Some(value) = known[k] {
                        return Ok(value);
                    }
                    let value = state_atom(m, &plan.state[k], state)?;
                    known[k] = Some(value);
                    Ok(value)
                });
                match held {
                    Ok(true) => {
                        let bit = self.at[si] + p;
                        self.holds.as_mut_slice()[base + bit / 64] |= 1 << (bit % 64);
                    }
                    Ok(false) => {}
                    Err(fault) => {
                        evaluated(fault)?;
                        self.raised.insert((id, si));
                        break;
                    }
                }
            }
        }
        if root {
            self.each_graph(m, |x, graph| graph.add_init(x, id, &id).map(|()| true))?;
        }
        Ok(())
    }

    /// The state being expanded has one more successor, the state numbered `to` or one pruned
    pub(crate) fn step(&mut self, to: Option<u32>) {
        self.row.push(to);
    }

    /// The search is done with the next state, whose successors [`Self::step`] named and
    /// `counts` counts with every earlier row's, and which ended as `end` says. Counts what TLC
    /// generates again in its step there
    pub(crate) fn expanded<'p>(
        &mut self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        counts: &ActionRows,
        end: RowEnd<'_>,
    ) -> R<()> {
        let gate = Some(&*m.limits.memory);
        let label = || "the steps of each state".into();
        let from = u32::try_from(self.starts.len())
            .map_err(|_| Fault::unsupported("TLC's tableau graph past 4294967295 states"))?;
        self.starts.push(self.targets.len(), gate, label)?;
        let row = std::mem::take(&mut self.row);
        let mut succs: Vec<u32> = row.iter().copied().flatten().collect();
        succs.sort_unstable();
        succs.dedup();
        self.targets.extend_from_slice(&succs, gate, label)?;
        if self.ended {
            return Ok(());
        }
        // TLC adds the stuttering step to the successors
        if let Err(at) = succs.binary_search(&from) {
            succs.insert(at, from);
        }
        let mut again = None;
        for si in 0..self.graphs.len() {
            let raised = match end.raised {
                Some(read) => checks_raise(m, plan, si, from, &succs, read)?,
                None => false,
            };
            if raised || succs.iter().any(|&to| self.raised.contains(&(to, si))) {
                self.ended = true;
                return Ok(());
            }
            let pairs: Vec<(u32, u32)> = succs.iter().map(|&to| (to, to)).collect();
            let (width, base) = (self.width, self.at[si]);
            let holds = self.holds.as_slice();
            let consistent = |i: usize, p: u32| held(holds, width, succs[i], base + p as usize);
            let mut steps = Steps {
                m,
                walk: Known {
                    holds,
                    width,
                    base,
                    targets: self.targets.as_slice(),
                    starts: self.starts.as_slice(),
                },
                counts: Some(counts),
                stopped: end.stopped.map(|make| (from, make, &mut again)),
                pairs: &mut self.pairs,
            };
            match self.graphs[si].add_next(&mut steps, from, &pairs, consistent) {
                Ok(_) => {}
                Err(End::Raised) => {
                    self.ended = true;
                    return Ok(());
                }
                Err(End::Fault(fault)) => return Err(fault),
            }
        }
        Ok(())
    }

    /// Runs `f` on each tableau graph, with no state to revisit, while it says to go on
    fn each_graph(
        &mut self,
        m: &Machine<'_>,
        mut f: impl FnMut(&mut Steps<'_, '_>, &mut TlcGraph) -> Result<bool, End>,
    ) -> R<()> {
        for (graph, &base) in self.graphs.iter_mut().zip(&self.at) {
            let mut steps = Steps {
                m,
                walk: Known {
                    holds: self.holds.as_slice(),
                    width: self.width,
                    base,
                    targets: &[],
                    starts: &[],
                },
                counts: None,
                stopped: None,
                pairs: &mut self.pairs,
            };
            match f(&mut steps, graph) {
                Ok(true) => {}
                Ok(false) | Err(End::Raised) => break,
                Err(End::Fault(fault)) => return Err(fault),
            }
        }
        Ok(())
    }
}

/// What the walk kept of the states, as one solution reads it
struct Known<'a> {
    holds: &'a [u64],
    width: usize,
    base: usize,
    targets: &'a [u32],
    starts: &'a [usize],
}

fn held(holds: &[u64], width: usize, state: u32, bit: usize) -> bool {
    holds[state as usize * width + bit / 64] >> (bit % 64) & 1 != 0
}

/// Passes an error of an atom itself, and gives back any other
fn evaluated(fault: AtomFault) -> R<()> {
    match fault.fault() {
        fault if fault.is_tlc_error() => Ok(()),
        fault => Err(fault.clone()),
    }
}

/// Whether solution `si`'s checks raise on a step of `from` to one of `succs`, or on `from`,
/// before TLC steps its tableau
fn checks_raise<'p>(
    m: &Machine<'p>,
    plan: &Plan<'p>,
    si: usize,
    from: u32,
    succs: &[u32],
    read: ReadStates<'_>,
) -> R<bool> {
    let _deferred = m.defer_as(Deferral::Liveness);
    let solution = &plan.schedule.solutions[si];
    let source = read(&[from])?
        .pop()
        .ok_or_else(|| Fault::Internal("the log of a state graph lacks a state".into()))?;
    for to in &read(succs)? {
        for &check in &solution.action_checks {
            let bit = plan.schedule.check_action(check, |read| match read {
                Read::State(k) => state_atom(m, &plan.state[k], &source),
                Read::Step(k) => step_atom(m, &plan.step[k], &source, to),
            });
            if let Err(fault) = bit {
                return evaluated(fault).map(|()| true);
            }
        }
    }
    for &k in &solution.state_checks {
        let checked = (plan.schedule).check_state(k, |k| state_atom(m, &plan.state[k], &source));
        if let Err(fault) = checked {
            return evaluated(fault).map(|()| true);
        }
    }
    Ok(false)
}

/// Why TLC's step ended before its graph was walked
enum End {
    /// An error of its own
    Raised,
    Fault(Fault),
}

/// The state whose expansion stopped, how to make it again in full and that expansion once made
type StoppedRow<'a> = (u32, Regenerate<'a>, &'a mut Option<Regenerated>);

/// What TLC's graph asks of states known by number, each its own representative
struct Steps<'a, 'p> {
    m: &'a Machine<'p>,
    walk: Known<'a>,
    counts: Option<&'a ActionRows>,
    stopped: Option<StoppedRow<'a>>,
    pairs: &'a mut u64,
}

impl Expand for Steps<'_, '_> {
    type State = u32;
    type Err = End;

    fn grow(&mut self) -> Result<(), End> {
        *self.pairs += 1;
        let pairs = *self.pairs;
        let label = || format!("TLC's tableau graph of {pairs} pairs");
        let gate = &self.m.limits.memory;
        gate.charge(PAIR_BYTES, label).map_err(End::Fault)
    }

    fn full(&mut self) -> End {
        End::Fault(Fault::unsupported(
            "TLC's tableau graph past 4294967295 particles or pairs",
        ))
    }

    fn consistent(&mut self, p: u32, at: u32, _: &u32) -> Result<bool, End> {
        let Known {
            holds, width, base, ..
        } = self.walk;
        Ok(held(holds, width, at, base + p as usize))
    }

    fn check_state(&mut self, _: u32, _: &u32) -> Result<(), End> {
        Ok(())
    }

    fn check_action(&mut self, _: u32, _: u32, _: &u32, _: &u32) -> Result<(), End> {
        Ok(())
    }

    // a state's successors are known together, and after them comes the action that raises
    fn actions(&mut self) -> Result<usize, End> {
        Ok(if self.stopped.is_some() { 2 } else { 1 })
    }

    fn next_states(&mut self, action: usize, s: &u32) -> Result<Vec<u32>, End> {
        self.m.budget().tick().map_err(End::Fault)?;
        if action > 0 {
            return match &self.stopped {
                Some((from, _, made)) if from == s && made.as_ref().is_some_and(|a| a.raised) => {
                    Err(End::Raised)
                }
                _ => Ok(Vec::new()),
            };
        }
        if let Some((from, make, made)) = &mut self.stopped
            && from == s
        {
            let again = match &mut **made {
                Some(again) => again,
                none => none.insert(make().map_err(End::Fault)?),
            };
            let actions = self.m.actions.get().map_or(&[][..], |a| a);
            for &(action, n) in &again.counts {
                let name = &actions[action].act.name;
                self.m.output.regenerated.successors(name, n);
            }
            return Ok(again.targets.clone());
        }
        if let Some(counts) = self.counts {
            counts.again(self.m, *s);
        }
        let (starts, s) = (self.walk.starts, *s as usize);
        let end = starts.get(s + 1).copied();
        Ok(self.walk.targets[starts[s]..end.unwrap_or(self.walk.targets.len())].to_vec())
    }

    fn kept(&mut self, _: &u32, t: &u32) -> Result<Option<u32>, End> {
        Ok(Some(*t))
    }
}
