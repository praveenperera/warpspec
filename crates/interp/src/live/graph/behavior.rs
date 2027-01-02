//! The graph of one finished simulated behavior, its atoms read in the order of TLC's
//! simulator, which builds and checks the graph of one solution after another
//! (`LiveCheck1.checkTrace`)

use std::collections::HashMap;

use super::atoms::{AtomFault, state_atom, step_atom};
use super::{Pending, Recorder, StateRow, Stop, tested};
use crate::action::Label;
use crate::error::{Fault, R};
use crate::eval::{Deferral, Machine};
use crate::list::List;
use crate::live::ahead::StepRow;
use crate::value::Value;
use warpspec_tableau::tlc_schedule::BehaviorRead;

/// An atom that raised on a behavior
pub(crate) struct Raised {
    pub atom: String,
    pub fault: AtomFault,
    /// The solution that read it, which TLC checks only after every earlier one
    pub solution: usize,
}

impl<'p> Recorder<'p> {
    /// Records `path`, merging its equal states but no state of another behavior, and reads
    /// its atoms, each state at its own level. Ends at the first atom that raises, with every
    /// atom of the earlier solutions read
    pub(crate) fn behavior(
        &mut self,
        m: &Machine<'p>,
        path: &[(Vec<Value>, Option<Label>)],
    ) -> R<Option<Raised>> {
        let ids = self.record_steps(m, path)?;
        // an atom that only computes a value is read once a state or step
        let pure = self.recorded.is_some();
        let _deferred = m.defer_as(Deferral::Liveness);
        let mut steps_seen = vec![0u64; self.ebits.len()];
        let mut raised = None;
        for solution in 0..self.plan.schedule.solutions.len() {
            let read = self.read_solution(m, solution, &ids, pure, &mut steps_seen);
            match read {
                Ok(()) => {}
                Err(Stop::Refuse(f)) => return Err(f),
                Err(Stop::Atom(atom, fault)) => {
                    raised = Some(Raised {
                        atom,
                        fault,
                        solution,
                    });
                    break;
                }
            }
        }
        let read = raised
            .as_ref()
            .map_or(self.plan.schedule.solutions.len(), |r| r.solution);
        self.read_unreached(m, read, &ids)?;
        Ok(raised)
    }

    /// Admits the distinct states of `path` and its steps, each state's stuttering step among
    /// them, and gives the number of the state at each position
    fn record_steps(
        &mut self,
        m: &Machine<'p>,
        path: &[(Vec<Value>, Option<Label>)],
    ) -> R<Vec<u32>> {
        // the lazy listing flag does not participate in value equality or hashing
        #[allow(clippy::mutable_key_type)]
        let mut numbers: HashMap<&[Value], u32> = HashMap::new();
        let mut ids: Vec<u32> = Vec::with_capacity(path.len());
        let mut steps: Vec<Vec<(u32, Label)>> = Vec::new();
        for (state, label) in path {
            let id = match numbers.get(state.as_slice()) {
                Some(&id) => id,
                None => {
                    let id = u32::try_from(numbers.len())
                        .map_err(|_| Fault::unsupported("too many states in a simulation trace"))?;
                    numbers.insert(state, id);
                    self.admit_state(m, id, &state.as_slice().into(), id == 0)?;
                    steps.push(Vec::new());
                    id
                }
            };
            if let Some(&from) = ids.last() {
                let label = label.clone().expect("a simulated step has an action");
                steps[from as usize].push((id, label));
            }
            ids.push(id);
        }
        for (from, outgoing) in (0u32..).zip(steps) {
            for (to, label) in outgoing {
                self.edge(m, from, to, label, None, StepRow::default())?;
            }
            self.close_steps(m, from)?;
        }
        Ok(ids)
    }

    /// Stores the steps out of `from` with no atom read yet. TLC adds the stuttering step even
    /// at the behavior's last state
    fn close_steps(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        debug_assert!(!self.merges());
        let about = || "the graph of a simulated behavior".to_string();
        let gate = Some(&*m.limits.memory);
        let stutter = Pending {
            to: from,
            label: None,
            reached: None,
            ahead: StepRow::default(),
        };
        self.pending.push(stutter, gate, about)?;
        self.pending.sort_by_key_budgeted(gate, about, |e| e.to)?;
        self.pending.dedup_by_key(|e| e.to);
        self.room(m, 1, self.pending.len())?;
        for i in 0..self.pending.len() {
            self.dst.push_within_capacity(self.pending[i].to);
            self.labels.push(self.pending[i].label.take(), gate)?;
        }
        self.ebits
            .resize(self.dst.len() * self.ew, 0, gate, about)?;
        self.pending.clear();
        self.off.push_within_capacity(self.dst.len());
        Ok(())
    }

    fn read_solution(
        &mut self,
        m: &Machine<'p>,
        solution: usize,
        ids: &[u32],
        pure: bool,
        steps_seen: &mut [u64],
    ) -> Result<(), Stop> {
        let Recorder {
            plan,
            states,
            sbits,
            sbits_set,
            sw,
            ebits,
            ew,
            off,
            dst,
            ..
        } = self;
        let schedule = &plan.schedule;
        let (sw, ew) = (*sw, *ew);
        let level = |at: usize| at as u64 + 1;
        schedule.read_behavior(&schedule.solutions[solution], ids, |read| match read {
            BehaviorRead::State { at, atom: k } => {
                let id = ids[at];
                if pure && let Some(value) = tested(sbits, sbits_set, sw, id, k) {
                    return Ok(value);
                }
                let (atom, _level) = (&plan.state[k], m.at_level(level(at)));
                let value =
                    state_atom(m, atom, &states[id as usize]).map_err(|f| Stop::at(atom, f))?;
                StateRow::new(id, sw, sbits, sbits_set).record(k, &atom.label, value)?;
                Ok(value)
            }
            BehaviorRead::Step { from, to, atom: k } => {
                let (source, target) = (ids[from], ids[to]);
                let row = off[source as usize]..off[source as usize + 1];
                let edge = row.start
                    + dst[row]
                        .binary_search(&target)
                        .expect("every step of the behavior is recorded");
                let edge = u32::try_from(edge)
                    .map_err(|_| Fault::unsupported("too many steps in a simulation trace"))?;
                if pure && let Some(value) = tested(ebits, steps_seen, ew, edge, k) {
                    return Ok(value);
                }
                let atom = &plan.step[k];
                let (s, t): (&List<Value>, _) =
                    (&states[source as usize], &states[target as usize]);
                let value = m
                    .with_levels(level(from), Some(level(to)), || step_atom(m, atom, s, t))
                    .map_err(|f| Stop::at(atom, f))?;
                StateRow::new(edge, ew, ebits, steps_seen).record(k, &atom.label, value)?;
                Ok(value)
            }
        })
    }

    /// Reads the tableau atoms of the first `solutions` solutions on every state, past the
    /// particles the behavior reaches: the checks' own tableaux may ask one TLC never read.
    /// One that raises stays unread, which refuses only a check that asks it
    fn read_unreached(&mut self, m: &Machine<'p>, solutions: usize, ids: &[u32]) -> R<()> {
        let Recorder {
            plan,
            states,
            sbits,
            sbits_set,
            sw,
            ..
        } = self;
        for (id, state) in (0u32..).zip(states.iter()) {
            let first = ids.iter().position(|&i| i == id).unwrap_or(0);
            let _level = m.at_level(first as u64 + 1);
            for solution in &plan.schedule.solutions[..solutions] {
                for particle in &solution.particles {
                    let held = plan.schedule.test_node(&particle.lits, |k| {
                        if let Some(value) = tested(sbits, sbits_set, *sw, id, k) {
                            return Ok(value);
                        }
                        let atom = &plan.state[k];
                        let value = state_atom(m, atom, state).map_err(|f| Stop::at(atom, f))?;
                        StateRow::new(id, *sw, sbits, sbits_set).record(k, &atom.label, value)?;
                        Ok(value)
                    });
                    match held {
                        Ok(_) | Err(Stop::Atom(..)) => {}
                        Err(Stop::Refuse(f)) => return Err(f),
                    }
                }
            }
        }
        Ok(())
    }
}
