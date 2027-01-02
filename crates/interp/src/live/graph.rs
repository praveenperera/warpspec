//! The state graph the liveness checks search, recorded as the breadth-first search runs, as
//! the compiled pipeline's liveness pass records it (`host/src/liveness.rs`): a node per kept
//! state, numbered as the search keeps them, and an edge per distinct step from each expanded
//! state, the stuttering step to itself included, in the order of their targets. Successors a
//! CONSTRAINT or ACTION_CONSTRAINT prunes are not in it
//!
//! The search runs TLC's liveness step (`LiveCheck`) beside it, solution by solution in
//! `TableauLiveChecker`'s order: the initial particles on each initial state
//! (`addInitState`), and once all of a state's successors pass their safety and deadlock
//! checks (`ModelChecker.doNext`), the solution's action checks on each step, its state
//! checks on the state, every particle on every successor, then the steps of TLC's tableau
//! graph ([`TlcGraph`]), which expands again each new pair of an already expanded state:
//! its checks, its particle's successors, and Next with the CONSTRAINT, ACTION_CONSTRAINT and
//! VIEW, adding nothing to the search's counts. TLC also runs this step after an error
//! stopped expansion to decide whether to replay the state. Each evaluation runs once, with
//! the run's effects, and a row whose order TLC's fingerprints decide commits only where
//! [`order`](super::order) proves every order gives the same result. Where the spec only
//! computes values, a repeated evaluation is answered from the graph instead ([`Recorded`])
//!
//! Under a VIEW a node stands for every state of its view, the first the search kept, and a
//! step to a state of a view already kept is an edge to that view's node. TLC keeps an edge
//! per successor there, so the graph does too: each step's atoms are read on the successor
//! Next generated, as are the state atoms a tableau reads, which TLC tests on each successor
//! rather than on the state its view stands for, and only a step repeating an earlier one's
//! concrete successor is dropped

mod atoms;
mod attribute;
mod recorded;
mod revisit;
mod rows;

use std::cell::Cell;

use crate::action::Label;
use crate::error::{Fault, R};
use crate::eval::{Deferral, Machine};
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::startup::ReadAtoms;
use crate::uses::{ExecutionPlan, Repeats};
use crate::value::Value;

use warpspec_tableau::gba::Untested;
use warpspec_tableau::product::{Literal, Site};
use warpspec_tableau::tlc_graph::{Failed, TlcGraph};
use warpspec_tableau::tlc_schedule::{ActionCheck, Read};

use super::ahead::{ReadAhead, ReadPlan, StepRow};
use super::formula::{Atom, Plan};
use super::labels::EdgeLabels;
use super::order::{OrderRefusal, Row, commit};
use atoms::{check_action, check_state, eval_state, eval_step, step_label};
use recorded::{Kept, Recorded};
use revisit::{RevisitEdges, Revisits, Visit};
use rows::{EdgeRows, Pending, StateRow};

pub(crate) use atoms::AtomFault;
#[cfg(test)]
pub(crate) use atoms::eval_state_raw;
pub(super) use atoms::{state_atom, step_atom};
pub(crate) use recorded::settled;
pub(crate) use revisit::{NoRevisits, Regenerate};

/// How TLC's liveness step on one state ended: every check complete, the safety-temporal
/// violation a solution met, or the first atom that raised
#[derive(Debug)]
pub(crate) enum Expansion {
    Complete,
    SafetyHit { property: String, trace: Vec<u32> },
    AtomFault { atom: String, fault: AtomFault },
}

/// Why an evaluation of TLC's liveness step stopped
enum Stop {
    /// An atom raised an error TLC reports
    Atom(String, AtomFault),
    Refuse(Fault),
}

impl From<Fault> for Stop {
    fn from(f: Fault) -> Self {
        Self::Refuse(f)
    }
}

impl Stop {
    fn at(atom: &Atom<'_>, fault: AtomFault) -> Self {
        if fault.fault().is_tlc_error() {
            Self::Atom(atom.label.clone(), fault)
        } else {
            Self::Refuse(fault.fault().clone())
        }
    }

    /// Whether two units raised the same error, so either order reports it
    fn agrees(&self, other: &Self) -> bool {
        match (self, other) {
            // the diagnostic can name a different operand on each successor
            (Self::Atom(a, left), Self::Atom(b, right)) => {
                a == b
                    && left.fault().class() == right.fault().class()
                    && matches!(
                        (left, right),
                        (AtomFault::Raised(_), AtomFault::Raised(_))
                            | (AtomFault::AfterEval(_), AtomFault::AfterEval(_))
                            | (AtomFault::Incomparable(_), AtomFault::Incomparable(_))
                    )
            }
            (Self::Atom(..), Self::Refuse(_))
            | (Self::Refuse(_), Self::Atom(..))
            | (Self::Refuse(_), Self::Refuse(_)) => false,
        }
    }
}

/// What a node of the graph stands for
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Nodes {
    States,
    /// Every state of one VIEW
    Views,
    /// Every state of one orbit of the SYMMETRY. TLC makes its liveness step on this graph,
    /// whose paths need not be behaviors, so it only tells which error the step raises
    Orbits,
}

impl Nodes {
    /// Whether a step can reach a state other than the one its node keeps
    fn merge(self) -> bool {
        match self {
            Nodes::States => false,
            Nodes::Views | Nodes::Orbits => true,
        }
    }
}

/// The graph as far as the search has gone, and the checks it is for
pub(crate) struct Recorder<'p> {
    pub plan: Plan<'p>,
    /// The numbered registers the search reaches only as counters, whose bumps commute in a
    /// row ([`crate::uses::Registers::counters`])
    counters: Vec<i64>,
    pub states: BudgetedVec<List<Value>>,
    /// The initial states, in the order the search kept them
    pub init: BudgetedVec<u32>,
    /// Each state's atom bits, `sw` words a state
    pub sbits: BudgetedVec<u64>,
    /// A false predicate and an untested predicate must remain distinct on every graph
    pub(super) sbits_set: BudgetedVec<u64>,
    /// The first untested atom [`Self::state_bit`] read, which refuses the whole read
    untested: Cell<Option<Untested>>,
    pub sw: usize,
    /// State `s`'s edges are `dst[off[s]..off[s + 1]]`, each with `ew` words of step atom bits
    /// and the action of the first step Next generated along it
    pub off: BudgetedVec<usize>,
    pub dst: BudgetedVec<u32>,
    pub ebits: BudgetedVec<u64>,
    pub ew: usize,
    pub labels: EdgeLabels,
    nodes: Nodes,
    pub(super) agreement: warpspec_tableau::product::ViewAgreement,
    /// Where nodes merge, with a tableau reading a state atom, `dw` words per edge of the atoms of
    /// [`Plan::tableau_atoms`] on the successor the step reached; else 0 and empty
    pub dbits: BudgetedVec<u64>,
    /// Which of `dbits` the step evaluated, so an untested atom never reads as false
    pub(super) dbits_set: BudgetedVec<u64>,
    pub dw: usize,
    /// Where nodes merge, whether each edge's step reached the state its target keeps rather
    /// than another it stands for; else empty
    pub own: BudgetedVec<bool>,
    /// The steps of the expansion under way
    pending: BudgetedVec<Pending>,
    /// What a worker read of the expansion under way
    ahead: ReadAhead,
    /// The atoms evaluated on each step of the expansion under way
    rows: EdgeRows,
    /// TLC's tableau graph of each solution of the plan's schedule, in its order
    tlc: Vec<TlcGraph>,
    /// Whether each state is [`settled`], on a graph that is not one of views
    settled: BudgetedVec<bool>,
    /// What answers a repeated evaluation, where one can only repeat its value
    recorded: Option<Recorded>,
}

/// What TLC's tableau graph holds for a pair, which the search's memory admits
pub(super) const PAIR_BYTES: u64 = 64;

impl<'p> Recorder<'p> {
    /// The recorder of `plan`'s graph of `nodes`, for a check that runs as `exec`
    /// says, whose counters the row proofs take to commute
    pub fn new(plan: Plan<'p>, nodes: Nodes, exec: &ExecutionPlan) -> Self {
        let sw = plan.state.len().div_ceil(64).max(1);
        let ew = plan.schedule.step_bits(plan.step.len()).div_ceil(64).max(1);
        let dw = if nodes.merge() && !plan.tableau_atoms.is_empty() {
            sw
        } else {
            0
        };
        let tlc = plan.schedule.solutions.iter().map(TlcGraph::of).collect();
        Recorder {
            plan,
            states: BudgetedVec::new(),
            init: BudgetedVec::new(),
            sbits: BudgetedVec::new(),
            sbits_set: BudgetedVec::new(),
            untested: Cell::new(None),
            sw,
            off: BudgetedVec::from_vec(vec![0]),
            dst: BudgetedVec::new(),
            ebits: BudgetedVec::new(),
            ew,
            labels: EdgeLabels::default(),
            nodes,
            agreement: Default::default(),
            dbits: BudgetedVec::new(),
            dbits_set: BudgetedVec::new(),
            dw,
            own: BudgetedVec::new(),
            pending: BudgetedVec::new(),
            ahead: ReadAhead::default(),
            rows: EdgeRows::default(),
            tlc,
            counters: exec.counters.clone(),
            settled: BudgetedVec::new(),
            recorded: match exec.repeats() {
                Repeats::Recorded if !nodes.merge() => Some(Recorded::default()),
                Repeats::Recorded | Repeats::Evaluated => None,
            },
        }
    }

    /// Whether the graph is one of views
    pub fn view(&self) -> bool {
        self.nodes == Nodes::Views
    }

    /// Whether the graph is one of orbits
    pub fn orbits(&self) -> bool {
        self.nodes == Nodes::Orbits
    }

    /// Whether a step can reach a state other than the one its node keeps, so each step is
    /// recorded with the state it reached
    pub fn merges(&self) -> bool {
        self.nodes.merge()
    }

    /// TLC evaluates each implied temporal again to name the violated properties
    pub(super) fn replay_properties(
        &self,
        m: &Machine<'p>,
        path: &[u32],
        cycle: usize,
    ) -> R<Option<crate::check::Violated>> {
        self.plan.attribute(m, &self.states, path, cycle)
    }

    fn target(&self, ei: usize) -> &List<Value> {
        let step = &self.pending[ei];
        step.reached
            .as_ref()
            .unwrap_or_else(|| &self.states[step.to as usize])
    }

    /// Admits and fallibly reserves room across the recorder's budgeted vectors for `states`
    /// more states and `edges` more edges
    fn room(&mut self, m: &Machine<'p>, states: usize, edges: usize) -> R<()> {
        let growth = self
            .states
            .projected_growth(states)
            .saturating_add(self.init.projected_growth(states))
            .saturating_add(self.sbits.projected_growth(states * self.sw))
            .saturating_add(self.sbits_set.projected_growth(states * self.sw))
            .saturating_add(self.off.projected_growth(states))
            .saturating_add(self.dst.projected_growth(edges))
            .saturating_add(self.ebits.projected_growth(edges * self.ew))
            .saturating_add(self.labels.projected_growth(edges))
            .saturating_add(self.dbits.projected_growth(edges * self.dw))
            .saturating_add(self.dbits_set.projected_growth(edges * self.dw))
            .saturating_add(if self.merges() {
                self.own.projected_growth(edges)
            } else {
                0
            });
        let kept = self.states.len();
        if growth > 0 {
            m.limits
                .memory
                .admit_batched(growth, || format!("the liveness graph of {kept} states"))?;
        }
        let gate = &m.limits.memory;
        if self.states.try_reserve_admitted(states, gate).is_err()
            || self.init.try_reserve_admitted(states, gate).is_err()
            || self
                .sbits
                .try_reserve_admitted(states * self.sw, gate)
                .is_err()
            || self
                .sbits_set
                .try_reserve_admitted(states * self.sw, gate)
                .is_err()
            || self.off.try_reserve_admitted(states, gate).is_err()
            || self.dst.try_reserve_admitted(edges, gate).is_err()
            || self
                .ebits
                .try_reserve_admitted(edges * self.ew, gate)
                .is_err()
            || self.labels.try_reserve_admitted(edges, gate).is_err()
            || self
                .dbits
                .try_reserve_admitted(edges * self.dw, gate)
                .is_err()
            || self
                .dbits_set
                .try_reserve_admitted(edges * self.dw, gate)
                .is_err()
            || (self.merges() && self.own.try_reserve_admitted(edges, gate).is_err())
        {
            return Err(gate.refuse(format!(
                "allocating the liveness graph for {kept} states failed"
            )));
        }
        Ok(())
    }

    /// Replay only the predicates the claimed node reads. A different particle can
    /// short-circuit before reaching an atom that raises on this state
    pub fn witness_state_bits(
        m: &Machine<'p>,
        plan: &Plan<'p>,
        literals: &[u32],
        state: &[Value],
    ) -> R<Vec<u64>> {
        let required = literals.iter().filter_map(|&raw| {
            let lit = Literal::decode(raw);
            match lit.site(false, |_| false) {
                Site::State | Site::Reached => Some(lit.atom() as usize),
                Site::Step => None,
            }
        });
        Self::eval_state_atoms(
            m,
            plan,
            required.chain(plan.fair.iter().map(|f| f.enabled)),
            state,
        )
    }

    fn eval_state_atoms(
        m: &Machine<'p>,
        plan: &Plan<'p>,
        atoms: impl IntoIterator<Item = usize>,
        t: &[Value],
    ) -> R<Vec<u64>> {
        let sw = (plan.schedule.state_bits(plan.state.len()))
            .div_ceil(64)
            .max(1);
        let mut bits = vec![0u64; sw];
        for k in atoms {
            if check_state(m, plan, k, t)? {
                bits[k / 64] |= 1 << (k % 64);
            }
        }
        Ok(bits)
    }

    /// Evaluates the step bits the claimed node's `literals` and the fairness read for
    /// `(s, tv)` under `plan`, returning `ew` bit-words
    pub fn eval_step_bits(
        m: &Machine<'p>,
        plan: &Plan<'p>,
        literals: &[u32],
        s: &List<Value>,
        tv: &List<Value>,
    ) -> R<Vec<u64>> {
        let ew = (plan.schedule.step_bits(plan.step.len()))
            .div_ceil(64)
            .max(1);
        let mut bits = vec![0u64; ew];
        let required = literals.iter().filter_map(|&raw| {
            let lit = Literal::decode(raw);
            match lit.site(false, |_| false) {
                Site::Step => Some(lit.atom() as usize),
                Site::State | Site::Reached => None,
            }
        });
        for k in required.chain(plan.fair.iter().map(|f| f.step)) {
            let value = match plan.schedule.joined(k) {
                Some(_) => check_action(m, plan, ActionCheck::Step(k), s, tv)?
                    .is_some_and(|(_, value)| value),
                None => eval_step(m, plan, k, s, tv)?,
            };
            if value {
                bits[k / 64] |= 1 << (k % 64);
            }
        }
        Ok(bits)
    }

    /// Admits state `id` into the graph without evaluating any state atoms yet (`sbits` zeroed).
    pub fn admit_state(
        &mut self,
        m: &Machine<'p>,
        id: u32,
        t: &List<Value>,
        initial: bool,
    ) -> R<()> {
        debug_assert_eq!(id as usize, self.states.len());
        self.room(m, 1, 0)?;
        self.states.push_within_capacity(t.clone());
        if initial {
            self.init.push_within_capacity(id);
        }
        let at = self.sbits.len();
        self.sbits
            .resize(at + self.sw, 0, Some(&m.limits.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
        self.sbits_set
            .resize(at + self.sw, 0, Some(&m.limits.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
        self.settled.push(
            !self.merges() && settled(t.iter()),
            Some(&m.limits.memory),
            || format!("the liveness graph of {} states", self.states.len()),
        )
    }

    /// Whether no evaluation can change state `s` of a graph that is not one of views
    pub(crate) fn is_settled(&self, s: u32) -> bool {
        self.settled[s as usize]
    }

    /// `LiveCheck.addInitState` on initial state `id`: each solution's initial particles in
    /// order, stopping at the first predicate that raises
    pub fn init_state(
        &mut self,
        m: &Machine<'p>,
        id: u32,
        t: &List<Value>,
    ) -> R<Option<(String, AtomFault)>> {
        self.admit_state(m, id, t, true)?;
        let visit = Visit {
            values: t.clone(),
            level: m.level(),
            stored: Some(id),
        };
        let mut row = Row::start(m, &self.counters);
        let mut result = Ok(());
        for si in 0..self.tlc.len() {
            result = self.with_graph(m, si, &mut row, &mut NoRevisits, |x, graph| {
                graph.add_init(x, id, &visit)
            });
            if result.is_err() {
                break;
            }
        }
        row.abandon(m);
        match result {
            Ok(()) => Ok(None),
            Err(Stop::Atom(atom, fault)) => Ok(Some((atom, fault))),
            Err(Stop::Refuse(f)) => Err(f),
        }
    }

    /// Runs `f` on solution `si`'s tableau graph, with what a revisit evaluates
    fn with_graph<T>(
        &mut self,
        m: &Machine<'p>,
        si: usize,
        row: &mut Row,
        regen: &mut dyn Regenerate<'p>,
        f: impl FnOnce(&mut Revisits<'_, 'p>, &mut TlcGraph) -> Result<T, Stop>,
    ) -> Result<T, Stop> {
        let mut x = Revisits {
            m,
            plan: &self.plan,
            solution: &self.plan.schedule.solutions[si],
            orbits: self.nodes == Nodes::Orbits,
            edges: None,
            kept: Kept {
                recorded: self.recorded.as_ref(),
                settled: &self.settled,
                states: &self.states,
                off: &self.off,
                dst: &self.dst,
                pending: &self.pending,
            },
            sbits: &mut self.sbits,
            sbits_set: &mut self.sbits_set,
            sw: self.sw,
            regen,
            row,
            pairs: 0,
        };
        f(&mut x, &mut self.tlc[si])
    }

    /// TLC's liveness step on expanded state `from` at depth `level`, on every successor kept
    /// so far, `finished` unless Next stopped early, with `regen` to run Next again on a
    /// revisit
    pub fn expanded_schedule(
        &mut self,
        m: &Machine<'p>,
        from: u32,
        level: u64,
        finished: bool,
        regen: &mut dyn Regenerate<'p>,
    ) -> R<Expansion> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        if let Some(recorded) = &mut self.recorded {
            recorded.generate(m, &self.pending)?;
        }
        self.pending.push(
            Pending {
                to: from,
                label: None,
                reached: self.merges().then(|| self.states[from as usize].clone()),
                ahead: self.ahead.stutter(),
            },
            Some(&m.limits.memory),
            || "liveness stutter".into(),
        )?;
        self.pending.sort_by_key_budgeted(
            Some(&m.limits.memory),
            || "liveness successors".into(),
            |e| e.to,
        )?;
        if self.merges() {
            self.dedup_concrete();
        } else {
            self.pending.dedup_by_key(|e| e.to);
        }
        if let Some(recorded) = &mut self.recorded {
            recorded.expand(m, from, &self.pending, &self.settled, finished)?;
        }
        let mut rows = std::mem::take(&mut self.rows);
        rows.start(m, self.pending.len(), self.ew + self.dw)?;
        let mut result = Ok(Expansion::Complete);
        for si in 0..self.tlc.len() {
            result = self.run_solution(m, si, from, level, &mut rows, regen);
            // `TableauLiveChecker` throws after it reports a violation, as an atom's error does,
            // so neither leaves a later solution to run
            if !matches!(result, Ok(Expansion::Complete)) {
                break;
            }
        }
        self.store_edges(m, &rows)?;
        self.rows = rows;
        result
    }

    /// One solution of TLC's liveness step on `from`: its action checks on each step, its
    /// state checks on `from`, every particle on every successor, then the steps of its
    /// tableau graph with the revisits they reach
    fn run_solution(
        &mut self,
        m: &Machine<'p>,
        si: usize,
        from: u32,
        level: u64,
        rows: &mut EdgeRows,
        regen: &mut dyn Regenerate<'p>,
    ) -> R<Expansion> {
        let Recorder {
            plan,
            states,
            sbits,
            sbits_set,
            sw,
            ew,
            dw,
            nodes,
            pending,
            ahead,
            tlc,
            recorded,
            settled,
            off,
            dst,
            ..
        } = self;
        let kept = Kept {
            recorded: recorded.as_ref(),
            settled,
            states,
            off,
            dst,
            pending,
        };
        let (sw, ew, dw, merges) = (*sw, *ew, *dw, nodes.merge());
        let n = pending.len();
        let solution = &plan.schedule.solutions[si];
        let source = states[from as usize].clone();
        let target = |ei: usize| -> List<Value> {
            let step = &pending[ei];
            step.reached
                .clone()
                .unwrap_or_else(|| states[step.to as usize].clone())
        };
        // the implicit stutter steps to its source itself, so its next state is at the
        // source's level, where a generated successor, a self-loop too, is one deeper
        let deeper = |ei: usize| u64::from(pending[ei].label.is_some());
        let own = kept.settled(from);
        let mut source_bit = |k: usize| -> Result<bool, Stop> {
            if own && let Some(value) = tested(sbits, sbits_set, sw, from, k) {
                return Ok(value);
            }
            let atom = &plan.state[k];
            let value = match own.then(|| ahead.source(k)).flatten() {
                Some(value) => value,
                None => {
                    let _level = m.at_level(level);
                    state_atom(m, atom, &source).map_err(|f| Stop::at(atom, f))?
                }
            };
            StateRow::new(from, sw, sbits, sbits_set).record(k, &atom.label, value)?;
            Ok(value)
        };
        // `OrderOfSolution.checkAction` on each successor, edge by edge
        let mut row = Row::start(m, &self.counters);
        let mut faults = Vec::new();
        for ei in 0..n {
            row.switch(m, ei);
            let to = target(ei);
            let next = (deeper(ei) == 0).then_some(level);
            let repeats = own && pending[ei].reached.is_none() && kept.settled(pending[ei].to);
            let mut read = || -> Result<(), Stop> {
                for &check in &solution.action_checks {
                    let bit = plan.schedule.check_action(check, |read| match read {
                        Read::State(k) => source_bit(k),
                        Read::Step(k) => {
                            let a = &plan.step[k];
                            let value = rows.step(ei, k, repeats, || {
                                if repeats && let Some(value) = ahead.step(&pending[ei].ahead, k) {
                                    return Ok(value);
                                }
                                m.with_levels(level, next, || step_atom(m, a, &source, &to))
                                    .map_err(|f| Stop::at(a, f))
                            })?;
                            rows.record(ei, 0, k, &a.label, value)?;
                            Ok(value)
                        }
                    })?;
                    if let Some((k, value)) = bit {
                        rows.record(ei, 0, k, step_label(plan, k), value)?;
                    }
                }
                Ok(())
            };
            match read() {
                Ok(()) => {}
                Err(Stop::Refuse(f)) => {
                    row.abandon(m);
                    return Err(f);
                }
                Err(stop) => faults.push(stop),
            }
        }
        if let Some(stop) = settle(m, row, n, faults)? {
            return Ok(stop);
        }
        // `OrderOfSolution.checkState` on the expanded state
        for &k in &solution.state_checks {
            if let Err(stop) = plan.schedule.check_state(k, &mut source_bit) {
                return reported(stop);
            }
        }
        // `TableauLiveChecker.addNextState`: every particle on every successor, particle by
        // particle, before any step of the tableau graph
        let particles = solution.particles.len();
        let mut holds = vec![false; n * particles];
        let mut row = Row::start(m, &self.counters);
        let mut faults = Vec::new();
        for (p, particle) in solution.particles.iter().enumerate() {
            for ei in 0..n {
                row.switch(m, ei);
                let _level = m.at_level(level + deeper(ei));
                let id = pending[ei].to;
                let to = target(ei);
                let own = !merges || same_state(&to, &states[id as usize]);
                let stored = pending[ei].reached.is_none() && kept.settled(id);
                let held = plan.schedule.consistent(particle, |k| {
                    if stored && let Some(value) = tested(sbits, sbits_set, sw, id, k) {
                        return Ok(value);
                    }
                    let atom = &plan.state[k];
                    let value = state_atom(m, atom, &to).map_err(|f| Stop::at(atom, f))?;
                    if dw > 0 {
                        rows.record(ei, ew, k, &atom.label, value)?;
                    }
                    if own {
                        StateRow::new(id, sw, sbits, sbits_set).record(k, &atom.label, value)?;
                    }
                    Ok(value)
                });
                match held {
                    Ok(value) => holds[ei * particles + p] = value,
                    Err(Stop::Refuse(f)) => {
                        row.abandon(m);
                        return Err(f);
                    }
                    Err(stop) => faults.push(stop),
                }
            }
            // another order meets an error at this particle first, perhaps on another of its
            // successors, but never at a later particle
            if !faults.is_empty() {
                break;
            }
        }
        if let Some(stop) = settle(m, row, n, faults)? {
            return Ok(stop);
        }
        // the steps of TLC's tableau graph, with the revisits they reach
        let succs: Vec<(u32, Visit)> = (0..n)
            .map(|ei| {
                let visit = Visit {
                    values: target(ei),
                    level: level + deeper(ei),
                    stored: pending[ei].reached.is_none().then_some(pending[ei].to),
                };
                (pending[ei].to, visit)
            })
            .collect();
        let graph = &mut tlc[si];
        // the order of revisits follows the order of the successors and of the state's pairs
        let ordered = n == 1 && graph.pairs_of(from) <= 1;
        let mut row = Row::start(m, &self.counters);
        let stepped = {
            let mut x = Revisits {
                m,
                plan,
                solution,
                orbits: *nodes == Nodes::Orbits,
                edges: Some(RevisitEdges {
                    off,
                    dst,
                    bits: &self.ebits,
                    width: ew,
                    succs: &succs,
                    rows,
                }),
                kept,
                sbits,
                sbits_set,
                sw,
                regen,
                row: &mut row,
                pairs: 0,
            };
            graph.add_next_any_order(
                &mut x,
                from,
                &succs,
                |ei, t1| holds[ei * particles + t1 as usize],
                Stop::agrees,
            )
        };
        let trace = match stepped {
            Ok(trace) => trace,
            Err(Failed {
                met: Stop::Refuse(f),
                ..
            }) => {
                row.abandon(m);
                return Err(f);
            }
            Err(Failed { met, every_order }) => {
                let pure = row.pure(m);
                row.abandon(m);
                if !(ordered || every_order && pure) {
                    return Err(OrderRefusal::Fault.fault());
                }
                return reported(met);
            }
        };
        if trace.is_some() && !ordered && !row.pure(m) {
            row.abandon(m);
            return Err(OrderRefusal::Violation.fault());
        }
        commit(m, row, ordered)?;
        let Some(trace) = trace else {
            return Ok(Expansion::Complete);
        };
        let property = solution
            .safety_checks
            .first()
            .map(|&ci| plan.checks[ci].property.clone())
            .ok_or_else(|| Fault::unsupported("a safety-temporal violation of no check"))?;
        Ok(Expansion::SafetyHit { property, trace })
    }

    /// Where nodes merge, drops each pending step whose concrete successor an earlier one to its
    /// node already reached, as TLC's liveness step keeps its successors in a set that compares
    /// the states themselves (`SetOfStates.put0`): the first generated copy keeps its
    /// representation and level, and a generated self-loop hides the implicit stuttering step,
    /// which sorts after it. Equal states share a node, so only steps to the same node are
    /// compared
    fn dedup_concrete(&mut self) {
        let p = self.pending.as_mut_slice();
        let (mut kept, mut group) = (0, 0);
        for i in 0..p.len() {
            if kept > 0 && p[kept - 1].to != p[i].to {
                group = kept;
            }
            // every pending step of a graph that merges carries its concrete successor
            if !p[group..kept].iter().any(|e| e.reached == p[i].reached) {
                p.swap(kept, i);
                kept += 1;
            }
        }
        self.pending.drain(kept..);
    }

    /// Stores the expansion's edges, which [`Self::dedup_concrete`] left with distinct concrete
    /// successors where nodes merge, and several can still step to one graph node
    fn store_edges(&mut self, m: &Machine<'p>, rows: &EdgeRows) -> R<()> {
        self.room(m, 1, self.pending.len())?;
        for i in 0..self.pending.len() {
            let t = self.pending[i].to;
            if self.merges() {
                self.own
                    .push_within_capacity(*self.target(i) == self.states[t as usize]);
            }
            let (actions, reached) = rows.row(i).split_at(self.ew);
            self.ebits
                .extend_from_slice(actions, Some(&m.limits.memory), || "liveness steps".into())?;
            self.dbits
                .extend_from_slice(reached, Some(&m.limits.memory), || "VIEW tableau".into())?;
            self.dbits_set.extend_from_slice(
                &rows.tested(i)[self.ew..],
                Some(&m.limits.memory),
                || "VIEW tableau".into(),
            )?;
            self.dst.push_within_capacity(t);
            self.labels
                .push(self.pending[i].label.take(), Some(&m.limits.memory))?;
        }
        self.pending.clear();
        self.ahead.clear();
        self.off.push_within_capacity(self.dst.len());
        Ok(())
    }

    /// Evaluates the schedule's state checks (`OrderOfSolution.checkState`) on `from` when
    /// `from` is expanded (`LiveCheck.addNextState`)
    pub fn eval_source_state(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        let s = self.states[from as usize].clone();
        let at = from as usize * self.sw;
        let (row, set) = (&mut self.sbits[at..], &mut self.sbits_set[at..]);
        for solution in &self.plan.schedule.solutions {
            for &k in &solution.state_checks {
                (self.plan.schedule)
                    .check_state(k, |k| keep_state(m, &self.plan, k, &s, row, set))?;
            }
        }
        Ok(())
    }

    /// Evaluate each particle on the concrete successor, including a simulated state
    pub fn eval_tableau_state(&mut self, m: &Machine<'p>, id: u32) -> R<()> {
        let at = id as usize * self.sw;
        Self::tableau_row(
            m,
            &self.plan,
            &self.states[id as usize],
            &mut self.sbits[at..at + self.sw],
            &mut self.sbits_set[at..at + self.sw],
        )
    }

    fn tableau_row(
        m: &Machine<'p>,
        plan: &Plan<'p>,
        state: &[Value],
        row: &mut [u64],
        set: &mut [u64],
    ) -> R<()> {
        for solution in &plan.schedule.solutions {
            for particle in &solution.particles {
                plan.schedule.test_node(&particle.lits, |k| {
                    let value = eval_state(m, &plan.state[k], state)?;
                    if value {
                        row[k / 64] |= 1 << (k % 64);
                    }
                    set[k / 64] |= 1 << (k % 64);
                    Ok::<_, Fault>(value)
                })?;
            }
        }
        Ok(())
    }

    /// A merged state must preserve all temporal predicates, including ENABLED
    pub fn check_alias(&mut self, m: &Machine<'p>, id: u32, s: &[Value]) -> R<()> {
        if s == &self.states[id as usize][..] {
            return Ok(());
        }
        let _deferred = m.defer_as(Deferral::Liveness);
        if !self.plan.tableau_atoms.is_empty() {
            let arrival = match Self::eval_state_atoms(
                m,
                &self.plan,
                self.plan.tableau_atoms.iter().copied(),
                s,
            ) {
                Ok(bits) => bits,
                Err(f @ Fault::Internal(_)) => return Err(f),
                Err(_) => {
                    self.agreement.observe(false);
                    return Ok(());
                }
            };
            if !self.plan.checks.iter().any(|check| {
                warpspec_tableau::product::ViewAgreement::live_in(
                    check.tableau.nodes.iter().map(|node| node.lits.as_slice()),
                    |k| self.plan.tableau_atoms.binary_search(&(k as usize)).is_ok(),
                    &arrival,
                )
            }) {
                return Ok(());
            }
        }
        let agrees = self.alias_agrees(m, id, s)?;
        self.agreement.observe(agrees);
        Ok(())
    }

    fn alias_agrees(&self, m: &Machine<'p>, id: u32, s: &[Value]) -> R<bool> {
        let rep = &self.states[id as usize];
        if s != &rep[..] {
            let _deferred = m.defer_as(Deferral::Liveness);
            for &k in self
                .plan
                .source_atoms
                .iter()
                .chain(&self.plan.tableau_atoms)
            {
                let atom = &self.plan.state[k];
                let compare = || {
                    let expected = match self.tested_bit(id, k) {
                        Some(bit) => bit,
                        None => eval_state(m, atom, rep)?,
                    };
                    Ok(eval_state(m, atom, s)? == expected)
                };
                match compare() {
                    Ok(true) => {}
                    Err(f @ Fault::Internal(_)) => return Err(f),
                    Ok(false) | Err(_) => return Ok(false),
                }
            }
        }
        Ok(true)
    }

    /// Each lifted step must carry the recorded action and fairness bits
    pub(super) fn check_view_step(
        &self,
        m: &Machine<'p>,
        from: u32,
        to: u32,
        s: &[Value],
        t: &[Value],
    ) -> R<()> {
        if !self.alias_agrees(m, from, s)? {
            return Err(super::product::view_refusal(
                ": replay changes a temporal predicate",
            ));
        }
        for e in self
            .edges(from)
            .filter(|&e| self.dst[e] == to && (from != to || self.reaches_own(e)))
        {
            // a tableau can read the actual arrival rather than the view representative
            for &k in &self.plan.tableau_atoms {
                if let Some(bit) = self.tested_reached_bit(e, k)
                    && eval_state(m, &self.plan.state[k], t)? != bit
                {
                    return Err(super::product::view_refusal(
                        ": replay changes a tableau predicate",
                    ));
                }
            }
            let changes = || {
                super::product::view_refusal(
                    ": replay changes a temporal action or fairness predicate",
                )
            };
            if self.plan.schedule.joined.is_empty() {
                for &k in &self.plan.used_step {
                    if eval_step(m, &self.plan, k, s, t)? != self.step_bit(e, k) {
                        return Err(changes());
                    }
                }
            } else {
                for check in self.plan.schedule.action_checks() {
                    if let Some((k, value)) = check_action(m, &self.plan, check, s, t)?
                        && value != self.step_bit(e, k)
                    {
                        return Err(changes());
                    }
                }
            }
        }
        Ok(())
    }

    /// The atoms another machine may read ahead of [`Self::expanded_schedule`] and which of
    /// them each expansion reads, where the graph answers what an expansion repeats
    pub(crate) fn reads(&self) -> Option<(ReadPlan, ReadAtoms<'_, 'p>)> {
        let atoms = ReadAtoms {
            state: &self.plan.state,
            step: &self.plan.step,
        };
        (self.recorded.is_some()).then(|| (ReadPlan::of(&self.plan), atoms))
    }

    /// Takes what a worker read of the state expanded next, giving back the room of the last
    pub(crate) fn read_ahead(&mut self, ahead: ReadAhead) -> ReadAhead {
        std::mem::replace(&mut self.ahead, ahead)
    }

    /// Record a generated step with its optional concrete target
    pub fn edge(
        &mut self,
        m: &Machine<'p>,
        from: u32,
        to: u32,
        label: Label,
        reached: Option<List<Value>>,
        ahead: StepRow,
    ) -> R<()> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        debug_assert!(!self.merges() || reached.is_some());
        if self.view()
            && let Some(t) = &reached
        {
            self.check_alias(m, to, t)?;
        }
        let kept = self.states.len();
        let step = Pending {
            to,
            label: Some(label),
            reached,
            ahead,
        };
        self.pending.push(step, Some(&m.limits.memory), || {
            format!("the liveness graph of {kept} states")
        })
    }

    /// Ends the expansion of state `from`, whose successors are all generated: its edges, the
    /// stuttering step among them, with their step atoms evaluated
    pub fn expanded(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        debug_assert!(!self.merges());
        let kept_states = self.states.len();
        // Reuse `self.pending`'s allocation across states so bounded runs do not re-grow and
        // ask the memory gate again on every expanded state
        let stutter = Pending {
            to: from,
            label: None,
            reached: None,
            ahead: StepRow::default(),
        };
        self.pending.push(stutter, Some(&m.limits.memory), || {
            format!("the liveness graph of {kept_states} states")
        })?;
        self.pending.sort_by_key_budgeted(
            Some(&m.limits.memory),
            || format!("the liveness graph of {kept_states} states"),
            |e| e.to,
        )?;
        self.pending.dedup_by_key(|e| e.to);
        let edge_count = self.pending.len();
        self.room(m, 1, edge_count)?;
        let s = self.states[from as usize].clone();
        for i in 0..edge_count {
            let (t, label) = (self.pending[i].to, self.pending[i].label.take());
            let at = self.ebits.len();
            self.ebits
                .resize(at + self.ew, 0, Some(&m.limits.memory), || {
                    format!("the liveness graph of {} states", self.states.len())
                })?;
            let tv = self.states[t as usize].clone();
            let from_at = from as usize * self.sw;
            let (row, set) = (&mut self.sbits[from_at..], &mut self.sbits_set[from_at..]);
            let plan = &self.plan;
            for check in (plan.schedule.solutions.iter()).flat_map(|s| &s.action_checks) {
                let bit = plan.schedule.check_action(*check, |read| match read {
                    Read::State(k) => keep_state(m, plan, k, &s, row, set),
                    Read::Step(k) => eval_step(m, plan, k, &s, &tv),
                })?;
                if let Some((k, true)) = bit {
                    self.ebits[at + k / 64] |= 1 << (k % 64);
                }
            }
            self.dst.push_within_capacity(t);
            self.labels.push(label, Some(&m.limits.memory))?;
        }
        self.pending.clear();
        self.ahead.clear();
        self.off.push_within_capacity(self.dst.len());
        Ok(())
    }

    /// Atom `atom` on state `s`, or `None` where the run never evaluated it there
    pub fn tested_bit(&self, s: u32, atom: usize) -> Option<bool> {
        let read = |k| tested(&self.sbits, &self.sbits_set, self.sw, s, k);
        if self.plan.schedule.is_compound(atom) {
            return (self.plan.schedule)
                .check_state(atom, |k| read(k).ok_or(()))
                .ok();
        }
        read(atom)
    }

    /// [`Self::tested_bit`] for a reader that cannot fail: an untested atom reads false only
    /// until [`Self::take_untested`] refuses the whole read it was part of
    pub fn state_bit(&self, s: u32, atom: usize) -> bool {
        self.tested_bit(s, atom).unwrap_or_else(|| {
            self.note_untested(s, atom);
            false
        })
    }

    /// Keeps the first untested read, which [`Self::take_untested`] refuses
    fn note_untested(&self, state: u32, atom: usize) {
        let atom = u32::try_from(atom).unwrap_or(u32::MAX);
        let first = self.untested.get().or(Some(Untested { state, atom }));
        self.untested.set(first);
    }

    /// Refuses a read in which [`Self::state_bit`] or [`Self::reached_bit`] met an atom the
    /// run never evaluated
    pub fn take_untested(&self) -> R<()> {
        self.untested
            .take()
            .map_or(Ok(()), |u| Err(untested_fault(u)))
    }

    pub fn step_bit(&self, e: usize, atom: usize) -> bool {
        self.ebits[e * self.ew + atom / 64] >> (atom % 64) & 1 != 0
    }

    /// Under a VIEW whose tableau reads state atoms, tableau atom `atom` on the successor
    /// edge `e`'s step reached, or `None` where the step never evaluated it
    pub fn tested_reached_bit(&self, e: usize, atom: usize) -> Option<bool> {
        let word = e * self.dw + atom / 64;
        let mask = 1u64 << (atom % 64);
        (self.dbits_set[word] & mask != 0).then_some(self.dbits[word] & mask != 0)
    }

    /// [`Self::tested_reached_bit`] for a reader that cannot fail: an untested atom reads
    /// false only until [`Self::take_untested`] refuses the whole read it was part of
    pub fn reached_bit(&self, e: usize, atom: usize) -> bool {
        self.tested_reached_bit(e, atom).unwrap_or_else(|| {
            self.note_untested(self.dst[e], atom);
            false
        })
    }

    /// Whether edge `e`'s step reached the state its target stands for, rather than another
    /// of its view
    pub fn reaches_own(&self, e: usize) -> bool {
        self.own.get(e).is_none_or(|&o| o)
    }

    /// State `s`'s edges, as indices into `dst`
    pub fn edges(&self, s: u32) -> std::ops::Range<usize> {
        self.off[s as usize]..self.off[s as usize + 1]
    }

    /// The edge from `s` to `t`, of a graph that is not one of views
    pub fn edge_between(&self, s: u32, t: u32) -> Option<usize> {
        debug_assert!(!self.merges());
        let r = self.edges(s);
        self.dst[r.clone()]
            .binary_search(&t)
            .ok()
            .map(|i| r.start + i)
    }
}

/// Ends a row of units, one per successor: commits it where nothing raised, and otherwise
/// reports the error every order of the successors meets first, which needs the row to have
/// evaluated nothing whose order shows and every successor that raised to raise the same
fn settle(m: &Machine<'_>, mut row: Row, n: usize, faults: Vec<Stop>) -> R<Option<Expansion>> {
    let mut faults = faults.into_iter();
    let Some(first) = faults.next() else {
        commit(m, row, n == 1)?;
        return Ok(None);
    };
    let ordered = n == 1 || (row.pure(m) && faults.all(|f| first.agrees(&f)));
    row.abandon(m);
    if !ordered {
        return Err(OrderRefusal::Fault.fault());
    }
    reported(first).map(Some)
}

/// The step's end on `stop`: the error TLC reports, or the refusal
fn reported(stop: Stop) -> R<Expansion> {
    match stop {
        Stop::Atom(atom, fault) => Ok(Expansion::AtomFault { atom, fault }),
        Stop::Refuse(f) => Err(f),
    }
}

/// Whether `a` and `b` hold the same values in the same representations
fn same_state(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.identical(y))
}

/// State atom `k` on `s`, kept in the rows `row` and `set`
fn keep_state<'p>(
    m: &Machine<'p>,
    plan: &Plan<'p>,
    k: usize,
    s: &[Value],
    row: &mut [u64],
    set: &mut [u64],
) -> R<bool> {
    let value = eval_state(m, &plan.state[k], s)?;
    if value {
        row[k / 64] |= 1 << (k % 64);
    }
    set[k / 64] |= 1 << (k % 64);
    Ok(value)
}

/// Atom `atom` on state `s` of rows `sw` words wide, `None` unless `set` marks it evaluated
fn tested(sbits: &[u64], set: &[u64], sw: usize, s: u32, atom: usize) -> Option<bool> {
    let word = s as usize * sw + atom / 64;
    let mask = 1u64 << (atom % 64);
    (set[word] & mask != 0).then_some(sbits[word] & mask != 0)
}

/// A temporal check read an atom TLC never evaluated on that state, whose value it cannot know
fn untested_fault(u: Untested) -> Fault {
    Fault::unsupported(format!(
        "a temporal check read liveness atom {} on a state where it was never evaluated",
        u.atom
    ))
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::rc::Rc;

    use super::*;
    use crate::action::Called;
    use crate::eval::stack_for;
    use crate::load::{LoadMode, Options, Program, load};
    use crate::memory::{Gate, MemoryLimit};
    use crate::startup::prepare;

    /// Module `name` loaded from files only `tag` writes
    fn loaded(tag: &str, name: &str, spec: &str, cfg: &str) -> Program {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-interp-graph-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create tempdir");
        let path = |ext: &str| dir.join(format!("{name}.{ext}"));
        std::fs::write(path("tla"), spec).expect("write spec");
        std::fs::write(path("cfg"), cfg).expect("write cfg");
        let prog = load(
            &path("tla"),
            &path("cfg"),
            &Options::default(),
            LoadMode::Bfs,
        )
        .expect("load the module");
        let _ = std::fs::remove_dir_all(&dir);
        prog
    }

    /// The grid's side, for 10,201 states
    const SIDE: i64 = 101;

    /// Two counters that each step to `SIDE - 1`, under a property and a fairness condition
    fn grid(tag: &str) -> Program {
        let top = SIDE - 1;
        let spec = format!(
            "---- MODULE Grid ----\nEXTENDS Naturals\nVARIABLES x, y\n\
                 Init == x = 0 /\\ y = 0\n\
                 IncX == x < {top} /\\ x' = x + 1 /\\ y' = y\n\
                 IncY == y < {top} /\\ y' = y + 1 /\\ x' = x\n\
                 Next == IncX \\/ IncY\n\
                 Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)\n\
                 Done == <>(x = {top} /\\ y = {top})\n====\n"
        );
        loaded(
            tag,
            "Grid",
            &spec,
            "SPECIFICATION Spec\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n",
        )
    }

    /// A counter to 3 whose `Stated` a violated `Late` has evaluated again beside it
    fn counter(stated: &str) -> Program {
        let spec = format!(
            "---- MODULE Counter ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
             Next == x < 3 /\\ x' = x + 1\nIgnore(a) == TRUE\n\
             Below(n) == PrintT(x) /\\ x < n /\\ Ignore(x')\n\
             Stated == {stated}\nLate == <>(x = 9)\n====\n"
        );
        loaded(
            "counter",
            "Counter",
            &spec,
            "INIT Init\nNEXT Next\nPROPERTIES Stated Late\nCHECK_DEADLOCK FALSE\n",
        )
    }

    /// TLC reads an action with no subscript as it stands, where a subscript would evaluate
    /// its body again on each side of a step the body is false on
    #[test]
    fn a_lasso_evaluates_an_action_with_no_subscript_once_a_step() {
        for (stated, prints) in [
            ("([]Below(2)) \\/ TRUE", &["0", "1", "2"][..]),
            ("([]Below(3)) \\/ TRUE", &["0", "1", "2", "3"]),
            ("([]<>Below(9)) \\/ TRUE", &["0", "1", "2", "3"]),
            (
                "([]Below(3) /\\ FALSE) \\/ <>(x = 0)",
                &["0", "1", "2", "3"],
            ),
            ("TRUE \\/ []Below(2)", &[]),
        ] {
            let prog = counter(stated);
            let m = Machine::with_limits(
                &prog,
                crate::capability::grant(crate::capability::Recorded::default()),
                Default::default(),
                Default::default(),
                stack_for(None),
            );
            let props = prepare(&m)
                .unwrap_or_else(|_| panic!("{stated}: the props resolve"))
                .props;
            let plan = Plan::new(&m, &props.temporal)
                .unwrap_or_else(|_| panic!("{stated}: the plan"))
                .expect("a temporal property");
            let states: Vec<List<Value>> =
                (0..4).map(|x| [Value::Int(x)].as_slice().into()).collect();
            plan.attribute(&m, &states, &[0, 1, 2, 3], 3)
                .unwrap_or_else(|f| panic!("{stated}: {f}"));
            assert_eq!(
                m.output.prints.take().into_values().concat(),
                prints,
                "{stated}"
            );
        }
    }

    /// What recording the grid's liveness graph held as it ended
    struct Recorded {
        result: R<()>,
        states: usize,
        pairs: usize,
        gate: Rc<Gate>,
    }

    /// Records the grid's liveness graph breadth first, as the search does, under `gate`
    fn record(tag: &str, gate: Gate) -> Recorded {
        let prog = grid(tag);
        let mut m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        m.limits.memory = gate.into();
        let props = prepare(&m)
            .unwrap_or_else(|_| panic!("the grid's props resolve"))
            .props;
        let plan = Plan::new(&m, &props.temporal)
            .unwrap_or_else(|_| panic!("the grid's plan"))
            .expect("a temporal property");
        let mut graph = Recorder::new(plan, Nodes::States, &ExecutionPlan::default());
        let result = walk(&m, &mut graph);
        Recorded {
            result,
            states: graph.states.len(),
            pairs: graph.tlc.iter().map(TlcGraph::len).sum(),
            gate: m.limits.memory.clone(),
        }
    }

    fn walk<'p>(m: &Machine<'p>, graph: &mut Recorder<'p>) -> R<()> {
        let state = |(x, y): (i64, i64)| -> List<Value> {
            [Value::Int(x), Value::Int(y)].as_slice().into()
        };
        let mut order = vec![(0, 0)];
        let mut ids = HashMap::from([((0, 0), 0u32)]);
        let _level = m.at_level(1);
        assert!(graph.init_state(m, 0, &state((0, 0)))?.is_none());
        let mut from = 0;
        while let Some(&(x, y)) = order.get(from) {
            for (split, (name, to)) in (0..).zip([("IncX", (x + 1, y)), ("IncY", (x, y + 1))]) {
                if to.0 == SIDE || to.1 == SIDE {
                    continue;
                }
                let next = order.len() as u32;
                let id = *ids.entry(to).or_insert(next);
                if id == next {
                    order.push(to);
                    graph.admit_state(m, id, &state(to), false)?;
                }
                let label = Label::new(Called {
                    name: name.into(),
                    args: None,
                    split,
                });
                graph.edge(m, from as u32, id, label, None, StepRow::default())?;
            }
            let level = (x + y + 1) as u64;
            let end = graph.expanded_schedule(m, from as u32, level, true, &mut NoRevisits)?;
            assert!(matches!(end, Expansion::Complete), "{end:?}");
            from += 1;
        }
        Ok(())
    }

    /// Limits a test process never comes near, so that every reading happens and none stops it
    const AMPLE: MemoryLimit = MemoryLimit {
        address_space: None,
        resident_growth: Some(1 << 40),
    };

    #[test]
    fn a_liveness_graph_reads_the_process_memory_far_less_than_once_a_pair() {
        let run = record("readings", Gate::with_byte_cap(AMPLE, 1 << 40));
        run.result.expect("the grid's graph fits");
        // every state but the corner that satisfies the property has its pair
        assert_eq!((run.states, run.pairs), (10_201, 10_200));
        let readings = run.gate.readings();
        assert!((1..100).contains(&readings), "{readings} readings");
        // the byte cap counts every pair beside the graph's own vectors
        let pairs = run.pairs as u64 * PAIR_BYTES;
        let states = run.states as u64 * size_of::<List<Value>>() as u64;
        assert!(run.gate.tracked_bytes() > pairs + states);
    }

    #[test]
    fn a_liveness_graph_stops_at_a_byte_cap_between_readings() {
        let cap = 512 << 10;
        let run = record("cap", Gate::with_byte_cap(AMPLE, cap));
        let fault = run.result.expect_err("the grid's graph passes the cap");
        assert!(
            fault
                .message()
                .contains("would exceed the 524288 byte budget"),
            "{fault}"
        );
        assert!((1..10_201).contains(&run.states), "{} states", run.states);
        assert!(run.gate.tracked_bytes() <= cap);
        assert!(run.gate.stopped().is_some());
    }
}
