//! The state graph the liveness checks search, recorded as the breadth-first search runs, as
//! the compiled pipeline's liveness pass records it (`host/src/liveness.rs`): a node per kept
//! state, numbered as the search keeps them, and an edge per distinct step from each expanded
//! state, the stuttering step to itself included, in the order of their targets. Successors a
//! CONSTRAINT or ACTION_CONSTRAINT prunes are not in it
//!
//! An initial state's tableau atoms are evaluated when it is kept (`LiveCheck.addInitState`),
//! and a parent's outgoing step atoms, source-state atoms (`OrderOfSolution.checkState` and
//! fairness `ENABLED`), and newly kept successors' tableau atoms (`TableauLiveChecker`) once
//! all of the parent's successors pass their safety and deadlock checks, matching TLC
//! (`ModelChecker.addElement` / `ModelChecker.doNext`). An error in one there is declined, as
//! the search then asks [`Recorder::step_faults`] which atoms TLC's step raises in for
//! certain: those give TLC's error, and a fault behind a false tableau predicate
//! stays declined. TLC runs the same step on a state whose expansion an error stopped, which
//! decides whether it replays the state
//!
//! Under a VIEW a node stands for every state of its view, the first the search kept, and a
//! step to a state of a view already kept is an edge to that view's node. TLC keeps an edge
//! per successor there, so the graph does too: each step's atoms are read on the successor
//! Next generated, as are the state atoms a tableau reads, which TLC tests on each successor
//! rather than on the state its view stands for, and only an edge repeating an earlier one's
//! atoms to the same node (and, where a tableau reads them, its successor) is dropped

use std::rc::Rc;

use crate::action::{Label, witnesses_changed};
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Deferral, Effects, Env, Frame, Machine, Memo, St};
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::value::{self, Value};
use warpspec_sema::hir::Expr;

use warpspec_tableau::SafetyTracker;

use super::formula::{ActionCheck, Atom, AtomKind, Plan};

/// Outcome failure of [`Recorder::expanded_schedule`]: an atom evaluation fault that
/// `liveness_failed` should classify via `step_faults`, or an interpreter refusal that stops
/// directly (such as a time-varying atom or fingerprint-order-dependent effects)
pub(crate) enum ScheduleError {
    Atom(Fault),
    Refuse(Fault),
}

impl From<Fault> for ScheduleError {
    fn from(f: Fault) -> Self {
        Self::Refuse(f)
    }
}

/// The graph as far as the search has gone, and the checks it is for
pub(crate) struct Recorder<'p> {
    pub plan: Plan<'p>,
    pub states: BudgetedVec<List<Value>>,
    /// The initial states, in the order the search kept them
    pub init: BudgetedVec<u32>,
    /// Each state's atom bits, `sw` words a state
    pub sbits: BudgetedVec<u64>,
    /// Which `(state, atom)` bits have already been evaluated under `use_tlc_schedule()`, so a
    /// later evaluation returning a different truth value is refused rather than overwriting
    /// an earlier result (empty when `!use_tlc_schedule()`)
    sbits_set: BudgetedVec<u64>,
    pub sw: usize,
    /// State `s`'s edges are `dst[off[s]..off[s + 1]]`, each with `ew` words of step atom bits
    /// and the action of the first step Next generated along it
    pub off: BudgetedVec<usize>,
    pub dst: BudgetedVec<u32>,
    pub ebits: BudgetedVec<u64>,
    pub ew: usize,
    pub labels: BudgetedVec<Option<Label>>,
    /// Whether the graph is one of views
    pub view: bool,
    /// Under a VIEW with a tableau reading a state atom, `dw` words per edge of the atoms of
    /// [`Plan::tableau_atoms`] on the successor the step reached; else 0 and empty
    pub dbits: BudgetedVec<u64>,
    pub dw: usize,
    /// Under a VIEW, whether each edge's step reached the state its target stands for rather
    /// than another of its view; else empty
    pub own: BudgetedVec<bool>,
    /// The successors of the state being expanded so far, with their actions and, under a
    /// VIEW, the state each reached
    pending: BudgetedVec<(u32, Option<Label>, Option<List<Value>>)>,
    /// Mid-BFS safety-temporal trackers parallel to `plan.checks` (`Some` when `fair` is empty
    /// and `check.tableau.safety_sink.is_some()`), matching TLC's `LiveCheck.TableauLiveChecker`
    safety: Vec<Option<SafetyTracker>>,
    has_safety: bool,
}

impl<'p> Recorder<'p> {
    pub fn new(plan: Plan<'p>, view: bool) -> Self {
        let sw = plan.state.len().div_ceil(64).max(1);
        let ew = plan.step.len().div_ceil(64).max(1);
        let dw = if view && !plan.tableau_atoms.is_empty() {
            sw
        } else {
            0
        };
        let safety: Vec<Option<SafetyTracker>> = if plan.fair.is_empty() && !view {
            plan.checks
                .iter()
                .map(|c| SafetyTracker::from_tableau(&c.tableau))
                .collect()
        } else {
            Vec::new()
        };
        let has_safety = safety.iter().any(Option::is_some);
        Recorder {
            plan,
            states: BudgetedVec::new(),
            init: BudgetedVec::new(),
            sbits: BudgetedVec::new(),
            sbits_set: BudgetedVec::new(),
            sw,
            off: BudgetedVec::from_vec(vec![0]),
            dst: BudgetedVec::new(),
            ebits: BudgetedVec::new(),
            ew,
            labels: BudgetedVec::new(),
            view,
            dbits: BudgetedVec::new(),
            dw,
            own: BudgetedVec::new(),
            pending: BudgetedVec::new(),
            safety,
            has_safety,
        }
    }

    pub fn has_safety_temporal(&self) -> bool {
        self.has_safety
    }

    /// Whether this recorder evaluates liveness atoms using TLC's `OrderOfSolution` schedule
    /// with effects enabled
    pub fn use_tlc_schedule(&self) -> bool {
        self.plan.replay.is_some()
    }

    /// TLC evaluates each implied temporal again to name the violated properties
    pub(super) fn replay_properties(&self, m: &Machine<'p>, path: &[u32], cycle: usize) -> R<()> {
        let Some(replay) = &self.plan.replay else {
            return Ok(());
        };
        for f in &replay.formulas {
            // TLC emits a separate diagnostic on a failed attribution. Do not
            // publish a lasso without that diagnostic
            self.on_lasso(m, path, cycle, 0, f, &replay.atoms)
                .map_err(|fault| {
                    if fault.is_tlc_error() {
                        Fault::unsupported(format!(
                            "attributing a temporal violation raised {fault}"
                        ))
                    } else {
                        fault
                    }
                })?;
        }
        Ok(())
    }

    fn on_lasso(
        &self,
        m: &Machine<'p>,
        path: &[u32],
        cycle: usize,
        i: usize,
        f: &warpspec_tableau::Tf,
        atoms: &warpspec_tableau::frontend::Atoms<&'p Expr, Env<'p>>,
    ) -> R<bool> {
        use warpspec_tableau::Tf;
        m.budget().tick()?;
        let state = |at: usize| &self.states[path[at] as usize];
        let eval = |x, at| self.on_lasso(m, path, cycle, at, x, atoms);
        Ok(match f {
            Tf::Bool(b) => *b,
            Tf::State(k, positive) => eval_state_body(m, &atoms.state[*k], state(i))? == *positive,
            Tf::Step(k, positive) => {
                let next = if i + 1 == path.len() { cycle } else { i + 1 };
                eval_step_body(m, &atoms.step[*k], state(i), state(next))? == *positive
            }
            Tf::And(xs) | Tf::Or(xs) => {
                let all = matches!(f, Tf::And(_));
                for x in xs {
                    if eval(x, i)? != all {
                        return Ok(!all);
                    }
                }
                all
            }
            Tf::Always(x) | Tf::Eventually(x) => {
                let all = matches!(f, Tf::Always(_));
                // LNAll and LNEven visit the remaining stem then the entire cycle in order
                for at in i.min(cycle)..path.len() {
                    if eval(x, at)? != all {
                        return Ok(!all);
                    }
                }
                all
            }
        })
    }

    fn set_state_bit(&mut self, id: u32, atom: usize, val: bool) -> Result<(), ScheduleError> {
        let idx = id as usize * self.sw + atom / 64;
        let mask = 1u64 << (atom % 64);
        if self.sbits_set[idx] & mask != 0 {
            let prev = (self.sbits[idx] & mask) != 0;
            if prev != val {
                return Err(ScheduleError::Refuse(Fault::unsupported(format!(
                    "liveness atom {} changed value on the same state across evaluations, which \
                     warpspec's state-indexed liveness graph does not represent",
                    self.plan.state[atom].label
                ))));
            }
        } else {
            self.sbits_set[idx] |= mask;
            if val {
                self.sbits[idx] |= mask;
            }
        }
        Ok(())
    }

    fn set_step_bit(
        &mut self,
        edge_start: usize,
        ei: usize,
        atom: usize,
        val: bool,
        ebits_set: &mut [u64],
    ) -> Result<(), ScheduleError> {
        let local_idx = ei * self.ew + atom / 64;
        let edge_idx = (edge_start + ei) * self.ew + atom / 64;
        let mask = 1u64 << (atom % 64);
        if ebits_set[local_idx] & mask != 0 {
            let prev = (self.ebits[edge_idx] & mask) != 0;
            if prev != val {
                return Err(ScheduleError::Refuse(Fault::unsupported(format!(
                    "liveness step atom {} changed value on the same edge across evaluations",
                    self.plan.step[atom].label
                ))));
            }
        } else {
            ebits_set[local_idx] |= mask;
            if val {
                self.ebits[edge_idx] |= mask;
            }
        }
        Ok(())
    }

    /// Evaluates one tableau particle's state predicates `lits` on state `id` (`tv`) in
    /// particle order, stopping at the first FALSE literal (`TBGraphNode.isConsistent`),
    /// recording each evaluated real state atom's truth value in `self.sbits`
    fn eval_node_lits(
        &mut self,
        m: &Machine<'p>,
        id: u32,
        tv: &[Value],
        lits: &[u32],
    ) -> Result<bool, ScheduleError> {
        self.visit_node(lits, &mut |graph, atom| {
            let b = eval_state_live(&graph.plan.state[atom], m, tv).map_err(ScheduleError::Atom)?;
            graph.set_state_bit(id, atom, b)?;
            Ok(b)
        })
    }

    /// TLC stops at the first false predicate, including inside a compound literal
    fn visit_node<E>(
        &mut self,
        lits: &[u32],
        eval: &mut impl FnMut(&mut Self, usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        for &lit in lits {
            if !self.eval_schedule_lit(lit, eval)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eval_schedule_lit<E>(
        &mut self,
        lit: u32,
        eval: &mut impl FnMut(&mut Self, usize) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let atom = (lit >> 1) as usize;
        let pos = lit & 1 != 0;
        let first_compound = self.plan.schedule.first_compound;
        let val = if atom < first_compound {
            eval(self, atom)?
        } else {
            let c = self.plan.schedule.compounds[atom - first_compound];
            let lhs = self.eval_schedule_lit(c.parts[0], eval)?;
            if c.and {
                lhs && self.eval_schedule_lit(c.parts[1], eval)?
            } else {
                lhs || self.eval_schedule_lit(c.parts[1], eval)?
            }
        };
        Ok(val == pos)
    }

    /// Runs `sol_idx`'s `action_checks` on edge `edge_start + ei`
    fn run_action_checks_on_edge(
        &mut self,
        m: &Machine<'p>,
        sol_idx: usize,
        from: u32,
        s0: &[Value],
        (edge_start, ei): (usize, usize),
        ebits_set: &mut [u64],
    ) -> Result<(), ScheduleError> {
        let e = edge_start + ei;
        let t = self.dst[e];
        let tv = self.states[t as usize].clone();
        let n_act = self.plan.schedule.solutions[sol_idx].action_checks.len();
        for ai in 0..n_act {
            let ac = self.plan.schedule.solutions[sol_idx].action_checks[ai];
            match ac {
                ActionCheck::State(k) => {
                    let b =
                        eval_state_live(&self.plan.state[k], m, s0).map_err(ScheduleError::Atom)?;
                    self.set_state_bit(from, k, b)?;
                }
                ActionCheck::Step(k) => {
                    let b = eval_step_live(&self.plan.step[k], m, s0, &tv)
                        .map_err(ScheduleError::Atom)?;
                    self.set_step_bit(edge_start, ei, k, b, ebits_set)?;
                }
                ActionCheck::Wf { enabled, step } => {
                    let en = eval_state_live(&self.plan.state[enabled], m, s0)
                        .map_err(ScheduleError::Atom)?;
                    self.set_state_bit(from, enabled, en)?;
                    if en {
                        let st = eval_step_live(&self.plan.step[step], m, s0, &tv)
                            .map_err(ScheduleError::Atom)?;
                        self.set_step_bit(edge_start, ei, step, st, ebits_set)?;
                    } else {
                        self.set_step_bit(edge_start, ei, step, false, ebits_set)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Admits and fallibly reserves room across the recorder's budgeted vectors for `states`
    /// more states and `edges` more edges
    fn room(&mut self, m: &Machine<'p>, states: usize, edges: usize) -> R<()> {
        let growth = self
            .states
            .projected_growth(states)
            .saturating_add(self.init.projected_growth(states))
            .saturating_add(self.sbits.projected_growth(states * self.sw))
            .saturating_add(if self.use_tlc_schedule() {
                self.sbits_set.projected_growth(states * self.sw)
            } else {
                0
            })
            .saturating_add(self.off.projected_growth(states))
            .saturating_add(self.dst.projected_growth(edges))
            .saturating_add(self.ebits.projected_growth(edges * self.ew))
            .saturating_add(self.labels.projected_growth(edges))
            .saturating_add(self.dbits.projected_growth(edges * self.dw))
            .saturating_add(if self.view {
                self.own.projected_growth(edges)
            } else {
                0
            });
        let kept = self.states.len();
        if growth > 0 {
            m.memory
                .admit(growth, || format!("the liveness graph of {kept} states"))?;
        }
        let gate = &m.memory;
        if self.states.try_reserve_admitted(states, gate).is_err()
            || self.init.try_reserve_admitted(states, gate).is_err()
            || self
                .sbits
                .try_reserve_admitted(states * self.sw, gate)
                .is_err()
            || (self.use_tlc_schedule()
                && self
                    .sbits_set
                    .try_reserve_admitted(states * self.sw, gate)
                    .is_err())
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
            || (self.view && self.own.try_reserve_admitted(edges, gate).is_err())
        {
            return Err(gate.refuse(format!(
                "allocating the liveness graph for {kept} states failed"
            )));
        }
        Ok(())
    }

    /// Evaluates the specified subset of liveness state atoms for `t` under `plan`, returning
    /// `sw` bit-words.
    pub fn eval_state_atoms(
        m: &Machine<'p>,
        plan: &Plan<'p>,
        atoms: &[usize],
        t: &List<Value>,
    ) -> R<Vec<u64>> {
        let sw = plan.state.len().div_ceil(64).max(1);
        let mut bits = vec![0u64; sw];
        for &k in atoms {
            if eval_state(m, &plan.state[k], t)? {
                bits[k / 64] |= 1 << (k % 64);
            }
        }
        Ok(bits)
    }

    /// Evaluates the liveness step atoms for `(s, tv)` under `plan`, returning `ew` bit-words.
    pub fn eval_step_bits(
        m: &Machine<'p>,
        plan: &Plan<'p>,
        s: &List<Value>,
        tv: &List<Value>,
    ) -> R<Vec<u64>> {
        let ew = plan.step.len().div_ceil(64).max(1);
        let mut bits = vec![0u64; ew];
        for &k in &plan.used_step {
            if eval_step(m, plan, k, s, tv)? {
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
        self.sbits.resize(at + self.sw, 0, Some(&m.memory), || {
            format!("the liveness graph of {} states", self.states.len())
        })?;
        if self.use_tlc_schedule() {
            self.sbits_set
                .resize(at + self.sw, 0, Some(&m.memory), || {
                    format!("the liveness graph of {} states", self.states.len())
                })?;
        }
        Ok(())
    }

    /// ORs precomputed atom bits into state `id`'s `sbits` slot.
    pub fn or_state_bits(&mut self, id: u32, bits: &[u64]) {
        debug_assert_eq!(bits.len(), self.sw);
        let at = id as usize * self.sw;
        for (i, &w) in bits.iter().enumerate() {
            self.sbits[at + i] |= w;
        }
    }

    /// Records initial state `id`, evaluates its tableau atoms (`LiveCheck.addInitState`),
    /// and initializes any safety-temporal trackers. Returns `Some((atom, fault))` when a
    /// tableau initial-node state predicate raises a TLC error that `addInitState` is certain
    /// to reach regardless of literal order; refuses conditional errors behind false literals.
    pub fn init_state(
        &mut self,
        m: &Machine<'p>,
        id: u32,
        t: &List<Value>,
    ) -> R<Option<(String, AtomFault)>> {
        self.admit_state(m, id, t, true)?;
        if self.use_tlc_schedule() {
            let prev_level = m.level.replace(1);
            let n_sols = self.plan.schedule.solutions.len();
            let mut res = Ok(());
            'sols: for si in 0..n_sols {
                let n_init = self.plan.schedule.solutions[si].raw_init_nodes;
                for ni in 0..n_init {
                    let lits = self.plan.schedule.solutions[si].raw_nodes[ni].clone();
                    if let Err(e) = self.eval_node_lits(m, id, t, &lits) {
                        res = Err(match e {
                            ScheduleError::Atom(f) | ScheduleError::Refuse(f) => f,
                        });
                        break 'sols;
                    }
                }
            }
            m.level.set(prev_level);
            res?;
            let sw = self.sw;
            let sbits = &self.sbits;
            for tr in self.safety.iter_mut().flatten() {
                tr.add_init(id, |a| {
                    (sbits[id as usize * sw + a as usize / 64] >> (a % 64)) & 1 != 0
                });
            }
            return Ok(None);
        }
        let at = id as usize * self.sw;
        if self.plan.tableau_atoms.is_empty() {
            let sw = self.sw;
            let sbits = &self.sbits;
            for tr in self.safety.iter_mut().flatten() {
                tr.add_init(id, |a| {
                    (sbits[id as usize * sw + a as usize / 64] >> (a % 64)) & 1 != 0
                });
            }
            return Ok(None);
        }
        let mut results: Vec<Option<Result<bool, AtomFault>>> = vec![None; self.plan.state.len()];
        let mut any_err: Option<(String, AtomFault)> = None;
        for &k in &self.plan.tableau_atoms {
            let r = state_atom_raw(m, &self.plan.state[k], t);
            match &r {
                Ok(true) => self.sbits[at + k / 64] |= 1 << (k % 64),
                Ok(false) => {}
                Err(f) => {
                    if any_err.is_none() {
                        any_err = Some((self.plan.state[k].label.clone(), f.clone()));
                    }
                }
            }
            results[k] = Some(r);
        }
        if let Some((first_label, first_err)) = any_err {
            // Check which erroring atoms TLC's `TableauLiveChecker.addInitState` is certain
            // to reach: an init node with no false state literal must evaluate every state
            // literal in it, so any erroring literal on that node is certain.
            let mut certain: Vec<(usize, &AtomFault)> = Vec::new();
            for check in &self.plan.checks {
                for node in &check.tableau.nodes {
                    if !node.init {
                        continue;
                    }
                    let mut has_false = false;
                    let mut node_errs = Vec::new();
                    for &lit in &node.lits {
                        if (lit & 2) != 0 {
                            continue;
                        }
                        let atom = (lit >> 2) as usize;
                        let pos = (lit & 1) != 0;
                        match results.get(atom).and_then(Option::as_ref) {
                            Some(Ok(val)) if *val != pos => {
                                has_false = true;
                                break;
                            }
                            Some(Err(f)) => node_errs.push((atom, f)),
                            _ => {}
                        }
                    }
                    if !has_false {
                        certain.extend(node_errs);
                    }
                }
            }
            if certain.is_empty() {
                return Err(Fault::unsupported(format!(
                    "an error evaluating the liveness atom {first_label} on an initial state, \
                     which TLC raises only where its tableau node's literals before it hold: {}",
                    first_err.fault().message()
                )));
            }
            let (atom0, err0) = certain[0];
            for &(_, err) in &certain {
                if err.fault().is_refusal() {
                    return Err(err.fault().clone());
                }
            }
            let class_of = |f: &Fault| {
                (
                    matches!(f, Fault::Sourced(_)),
                    matches!(f, Fault::Undefined(_)),
                )
            };
            let class0 = class_of(err0.fault());
            if let Some(&(other, _)) = certain.iter().find(|(_, e)| class_of(e.fault()) != class0) {
                return Err(Fault::unsupported(format!(
                    "errors evaluating the liveness atoms {} and {} on an initial state, whose \
                     TLC replay behavior differs and which may be reached in either order",
                    self.plan.state[atom0].label, self.plan.state[other].label
                )));
            }
            return Ok(Some((self.plan.state[atom0].label.clone(), err0.clone())));
        }
        let sw = self.sw;
        let sbits = &self.sbits;
        for tr in self.safety.iter_mut().flatten() {
            tr.add_init(id, |a| {
                (sbits[id as usize * sw + a as usize / 64] >> (a % 64)) & 1 != 0
            });
        }
        Ok(None)
    }

    /// Ends the expansion of `from` following TLC's `LiveCheck.addNextState` schedule
    /// (`OrderOfSolution[]`) with effects enabled: for each solution, evaluates `checkAction`
    /// on every deduplicated outgoing edge (stuttering included), then `checkState` on `from`,
    /// then every tableau node's `isConsistent` on every outgoing target (at `from_level + 1`
    /// for `Next`-generated edges and `from_level` for pure stuttering, matching TLC's
    /// `SetOfStates`); refuses when any atom changes truth value on the same state or when
    /// prints/registers depend on TLC's `SetOfStates` iteration order across multiple targets;
    /// finally advances any safety-temporal trackers
    pub fn expanded_schedule(
        &mut self,
        m: &Machine<'p>,
        from: u32,
        from_level: u64,
    ) -> Result<Option<(String, Vec<u32>)>, ScheduleError> {
        debug_assert!(!self.view);
        debug_assert_eq!(from as usize + 1, self.off.len());
        let kept_states = self.states.len();
        let gen_succs = if self.has_safety {
            let n_pending = self.pending.len();
            let mut out = Vec::with_capacity(n_pending);
            for i in 0..n_pending {
                let to = self.pending[i].0;
                if !out.contains(&to) {
                    out.push(to);
                }
            }
            out
        } else {
            Vec::new()
        };
        self.pending.push((from, None, None), Some(&m.memory), || {
            format!("the liveness graph of {kept_states} states")
        })?;
        self.pending.sort_by_key_budgeted(
            Some(&m.memory),
            || format!("the liveness graph of {kept_states} states"),
            |&(t, ..)| t,
        )?;
        self.pending.dedup_by_key(|&mut (t, ..)| t);
        let edge_count = self.pending.len();
        self.room(m, 1, edge_count)?;
        let edge_start = self.dst.len();
        for i in 0..edge_count {
            let (t, label) = (self.pending[i].0, self.pending[i].1.take());
            let at = self.ebits.len();
            self.ebits.resize(at + self.ew, 0, Some(&m.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
            self.dst.push_within_capacity(t);
            self.labels.push_within_capacity(label);
        }

        let s0 = self.states[from as usize].clone();
        let prev_level = m.level.get();
        let n_sols = self.plan.schedule.solutions.len();
        let mut ebits_set = vec![0u64; edge_count * self.ew];
        let mut res: Result<(), ScheduleError> = Ok(());
        'sols: for si in 0..n_sols {
            // 1. oos.checkAction on every outgoing step (s0, s1) in nextStates
            let n_act = self.plan.schedule.solutions[si].action_checks.len();
            if n_act > 0 {
                m.level.set(from_level);
                let prints_before = m.prints.borrow().len();
                let reg_writes_before = m.reg_writes.get();
                let cache_before = m.cache.borrow().len();
                let saved_for_rev = (edge_count == 2).then(|| {
                    let fr = from as usize * self.sw..(from as usize + 1) * self.sw;
                    let er = edge_start * self.ew..(edge_start + edge_count) * self.ew;
                    (
                        m.regs.borrow().clone(),
                        self.sbits[fr.clone()].to_vec(),
                        self.sbits_set[fr].to_vec(),
                        self.ebits[er].to_vec(),
                        ebits_set.clone(),
                    )
                });
                let mut printing_edges = 0usize;
                for ei in 0..edge_count {
                    let p0 = m.prints.borrow().len();
                    if let Err(err) = self.run_action_checks_on_edge(
                        m,
                        si,
                        from,
                        &s0,
                        (edge_start, ei),
                        &mut ebits_set,
                    ) {
                        res = Err(err);
                        break 'sols;
                    }
                    if m.prints.borrow().len() > p0 {
                        printing_edges += 1;
                    }
                }
                if edge_count >= 2 {
                    if m.cache.borrow().len() != cache_before {
                        res = Err(ScheduleError::Refuse(Fault::unsupported(
                            "TLCCache in a liveness atom over multiple successors depends on \
                             TLC's fingerprint-table order",
                        )));
                        break 'sols;
                    }
                    if m.reg_writes.get() != reg_writes_before {
                        let Some((regs_before, sb0, sbs0, eb0, ebs0)) = saved_for_rev else {
                            res = Err(ScheduleError::Refuse(Fault::unsupported(
                                "liveness register writes across 3 or more successors depend on \
                                 TLC's fingerprint-table order",
                            )));
                            break 'sols;
                        };
                        let fr = from as usize * self.sw..(from as usize + 1) * self.sw;
                        let er = edge_start * self.ew..(edge_start + edge_count) * self.ew;
                        let fwd_prints = m.prints.borrow()[prints_before..].to_vec();
                        let fwd_regs = m.regs.borrow().clone();
                        let fwd_sb = self.sbits[fr.clone()].to_vec();
                        let fwd_eb = self.ebits[er.clone()].to_vec();
                        m.prints.borrow_mut().truncate(prints_before);
                        *m.regs.borrow_mut() = regs_before;
                        self.sbits[fr.clone()].copy_from_slice(&sb0);
                        self.sbits_set[fr.clone()].copy_from_slice(&sbs0);
                        self.ebits[er.clone()].copy_from_slice(&eb0);
                        ebits_set.copy_from_slice(&ebs0);
                        for ei in [1usize, 0] {
                            if let Err(err) = self.run_action_checks_on_edge(
                                m,
                                si,
                                from,
                                &s0,
                                (edge_start, ei),
                                &mut ebits_set,
                            ) {
                                res = Err(err);
                                break 'sols;
                            }
                        }
                        if m.prints.borrow()[prints_before..] != fwd_prints[..]
                            || *m.regs.borrow() != fwd_regs
                            || self.sbits[fr] != fwd_sb[..]
                            || self.ebits[er] != fwd_eb[..]
                        {
                            res = Err(ScheduleError::Refuse(Fault::unsupported(
                                "liveness register writes depend on TLC's fingerprint-table order \
                                 over multiple successors",
                            )));
                            break 'sols;
                        }
                    } else if printing_edges > 1
                        && !m.prints.borrow()[prints_before..]
                            .windows(2)
                            .all(|w| w[0] == w[1])
                    {
                        res = Err(ScheduleError::Refuse(Fault::unsupported(
                            "liveness prints depend on TLC's fingerprint-table order over \
                             multiple successors",
                        )));
                        break 'sols;
                    }
                }
            }
            // 2. oos.checkState on s0
            let n_state = self.plan.schedule.solutions[si].state.len();
            if n_state > 0 {
                m.level.set(from_level);
                for ki in 0..n_state {
                    let k = self.plan.schedule.solutions[si].state[ki] as usize;
                    match eval_state_live(&self.plan.state[k], m, &s0) {
                        Ok(b) => {
                            if let Err(err) = self.set_state_bit(from, k, b) {
                                res = Err(err);
                                break 'sols;
                            }
                        }
                        Err(err) => {
                            res = Err(ScheduleError::Atom(err));
                            break 'sols;
                        }
                    }
                }
            }
            // 3. TableauLiveChecker: every tableau node's isConsistent on every s1 in nextStates
            let n_nodes = self.plan.schedule.solutions[si].raw_nodes.len();
            for ni in 0..n_nodes {
                let lits = self.plan.schedule.solutions[si].raw_nodes[ni].clone();
                let prints_before = m.prints.borrow().len();
                let reg_writes_before = m.reg_writes.get();
                let cache_before = m.cache.borrow().len();
                let saved_for_rev = (edge_count == 2).then(|| {
                    let t0 = self.dst[edge_start] as usize;
                    let t1 = self.dst[edge_start + 1] as usize;
                    let r0 = t0 * self.sw..(t0 + 1) * self.sw;
                    let r1 = t1 * self.sw..(t1 + 1) * self.sw;
                    (
                        m.regs.borrow().clone(),
                        self.sbits[r0.clone()].to_vec(),
                        self.sbits_set[r0].to_vec(),
                        self.sbits[r1.clone()].to_vec(),
                        self.sbits_set[r1].to_vec(),
                    )
                });
                let mut printing_edges = 0usize;
                for ei in 0..edge_count {
                    let p0 = m.prints.borrow().len();
                    let e = edge_start + ei;
                    let t = self.dst[e];
                    let tv = self.states[t as usize].clone();
                    // Next-generated edges (including self-loops) carry level `from_level + 1`
                    // in TLC's `liveNextStates`; pure stuttering carries `from_level`
                    m.level.set(if self.labels[e].is_some() {
                        from_level + 1
                    } else {
                        from_level
                    });
                    if let Err(err) = self.eval_node_lits(m, t, &tv, &lits) {
                        res = Err(err);
                        break 'sols;
                    }
                    if m.prints.borrow().len() > p0 {
                        printing_edges += 1;
                    }
                }
                if edge_count >= 2 {
                    if m.cache.borrow().len() != cache_before {
                        res = Err(ScheduleError::Refuse(Fault::unsupported(
                            "TLCCache in a liveness atom over multiple successors depends on \
                             TLC's fingerprint-table order",
                        )));
                        break 'sols;
                    }
                    if m.reg_writes.get() != reg_writes_before {
                        let Some((regs_before, sb0, sbs0, sb1, sbs1)) = saved_for_rev else {
                            res = Err(ScheduleError::Refuse(Fault::unsupported(
                                "liveness register writes across 3 or more successors depend on \
                                 TLC's fingerprint-table order",
                            )));
                            break 'sols;
                        };
                        let t0 = self.dst[edge_start] as usize;
                        let t1 = self.dst[edge_start + 1] as usize;
                        let r0 = t0 * self.sw..(t0 + 1) * self.sw;
                        let r1 = t1 * self.sw..(t1 + 1) * self.sw;
                        let fwd_prints = m.prints.borrow()[prints_before..].to_vec();
                        let fwd_regs = m.regs.borrow().clone();
                        let fwd_sb0 = self.sbits[r0.clone()].to_vec();
                        let fwd_sb1 = self.sbits[r1.clone()].to_vec();
                        m.prints.borrow_mut().truncate(prints_before);
                        *m.regs.borrow_mut() = regs_before;
                        self.sbits[r0.clone()].copy_from_slice(&sb0);
                        self.sbits_set[r0.clone()].copy_from_slice(&sbs0);
                        self.sbits[r1.clone()].copy_from_slice(&sb1);
                        self.sbits_set[r1.clone()].copy_from_slice(&sbs1);
                        for ei in [1usize, 0] {
                            let e = edge_start + ei;
                            let t = self.dst[e];
                            let tv = self.states[t as usize].clone();
                            m.level.set(if self.labels[e].is_some() {
                                from_level + 1
                            } else {
                                from_level
                            });
                            if let Err(err) = self.eval_node_lits(m, t, &tv, &lits) {
                                res = Err(err);
                                break 'sols;
                            }
                        }
                        if m.prints.borrow()[prints_before..] != fwd_prints[..]
                            || *m.regs.borrow() != fwd_regs
                            || self.sbits[r0] != fwd_sb0[..]
                            || self.sbits[r1] != fwd_sb1[..]
                        {
                            res = Err(ScheduleError::Refuse(Fault::unsupported(
                                "liveness register writes depend on TLC's fingerprint-table order \
                                 over multiple successors",
                            )));
                            break 'sols;
                        }
                    } else if printing_edges > 1
                        && !m.prints.borrow()[prints_before..]
                            .windows(2)
                            .all(|w| w[0] == w[1])
                    {
                        res = Err(ScheduleError::Refuse(Fault::unsupported(
                            "liveness prints depend on TLC's fingerprint-table order over \
                             multiple successors",
                        )));
                        break 'sols;
                    }
                }
            }
        }
        m.level.set(prev_level);
        res?;
        self.pending.clear();
        self.off.push_within_capacity(self.dst.len());
        if self.has_safety {
            let sw = self.sw;
            let sbits = &self.sbits;
            for (ci, tr) in self.safety.iter_mut().enumerate() {
                if let Some(tr) = tr
                    && let Some(trace) = tr.add_next(from, &gen_succs, |st, a| {
                        (sbits[st as usize * sw + a as usize / 64] >> (a % 64)) & 1 != 0
                    })
                {
                    return Ok(Some((self.plan.checks[ci].property.clone(), trace)));
                }
            }
        }
        Ok(None)
    }

    /// Evaluates `plan.source_atoms` (`OrderOfSolution.checkState` and fairness `ENABLED`) on
    /// `from` when `from` is expanded (`LiveCheck.addNextState`).
    pub fn eval_source_state(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        if self.plan.source_atoms.is_empty() {
            return Ok(());
        }
        let s = self.states[from as usize].clone();
        let at = from as usize * self.sw;
        for &k in &self.plan.source_atoms {
            if eval_state(m, &self.plan.state[k], &s)? {
                self.sbits[at + k / 64] |= 1 << (k % 64);
            }
        }
        Ok(())
    }

    /// Evaluates `plan.tableau_atoms` on newly kept successor `id` (`TableauLiveChecker`).
    pub fn eval_tableau_state(&mut self, m: &Machine<'p>, id: u32) -> R<()> {
        if self.plan.tableau_atoms.is_empty() {
            return Ok(());
        }
        let s = self.states[id as usize].clone();
        let at = id as usize * self.sw;
        for &k in &self.plan.tableau_atoms {
            if eval_state(m, &self.plan.state[k], &s)? {
                self.sbits[at + k / 64] |= 1 << (k % 64);
            }
        }
        Ok(())
    }

    /// Ends the expansion of `from` when safety-temporal checks are active, matching TLC's
    /// per-solution `LiveCheck.addNextState` loop (`for i in 0..checker.length`):
    /// for each check in order, evaluates that check's step atoms (on `from`'s edges), its
    /// source-state atoms (on `from`), its tableau atoms (on `new_succs`), and advances its
    /// safety-temporal tracker using successors in generation order. An earlier check's
    /// safety-temporal violation therefore returns immediately before any later check's atom
    /// can raise an error.
    pub fn expanded_with_safety(
        &mut self,
        m: &Machine<'p>,
        from: u32,
        new_succs: &[u32],
    ) -> R<Option<(String, Vec<u32>)>> {
        debug_assert!(!self.view);
        debug_assert_eq!(from as usize + 1, self.off.len());
        let kept_states = self.states.len();
        // Capture distinct kept successors in exact generation order BEFORE sorting `pending`.
        let n_pending = self.pending.len();
        let mut gen_succs: Vec<u32> = Vec::with_capacity(n_pending);
        if n_pending <= 8 {
            for i in 0..n_pending {
                let to = self.pending[i].0;
                if !gen_succs.contains(&to) {
                    gen_succs.push(to);
                }
            }
        } else {
            let mut seen: crate::memory::BudgetedTable<u32> = crate::memory::BudgetedTable::new();
            let hash_u32 = |&x: &u32| (u64::from(x)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            seen.reserve(n_pending, hash_u32, Some(&m.memory), || {
                format!("the liveness graph of {kept_states} states")
            })?;
            for i in 0..n_pending {
                let to = self.pending[i].0;
                let h = hash_u32(&to);
                if seen.find(h, |&x| x == to).is_none() {
                    seen.insert_unique(h, to, hash_u32);
                    gen_succs.push(to);
                }
            }
        }
        self.pending.push((from, None, None), Some(&m.memory), || {
            format!("the liveness graph of {kept_states} states")
        })?;
        self.pending.sort_by_key_budgeted(
            Some(&m.memory),
            || format!("the liveness graph of {kept_states} states"),
            |&(t, ..)| t,
        )?;
        self.pending.dedup_by_key(|&mut (t, ..)| t);
        let edge_count = self.pending.len();
        self.room(m, 1, edge_count)?;
        let edge_start = self.dst.len();
        for i in 0..edge_count {
            let (t, label) = (self.pending[i].0, self.pending[i].1.take());
            let at = self.ebits.len();
            self.ebits.resize(at + self.ew, 0, Some(&m.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
            self.dst.push_within_capacity(t);
            self.labels.push_within_capacity(label);
        }
        self.pending.clear();
        self.off.push_within_capacity(self.dst.len());

        let s = self.states[from as usize].clone();
        let mut done_step = vec![false; self.plan.step.len()];
        let mut done_src = vec![false; self.plan.state.len()];
        let n_checks = self.plan.checks.len();
        for ci in 0..n_checks {
            // 1. Check `ci`'s step atoms on `from`'s outgoing edges
            let step_len = self.plan.checks[ci].step_atoms.len();
            if step_len > 0 {
                for ei in 0..edge_count {
                    let e = edge_start + ei;
                    let t = self.dst[e];
                    let tv = self.states[t as usize].clone();
                    for si in 0..step_len {
                        let k = self.plan.checks[ci].step_atoms[si];
                        done_step[k] = true;
                        if eval_step(m, &self.plan, k, &s, &tv)? {
                            self.ebits[e * self.ew + k / 64] |= 1 << (k % 64);
                        }
                    }
                }
            }
            // 2. Check `ci`'s source-state atoms on `from`
            let src_len = self.plan.checks[ci].source_atoms.len();
            let from_at = from as usize * self.sw;
            for si in 0..src_len {
                let k = self.plan.checks[ci].source_atoms[si];
                done_src[k] = true;
                if eval_state(m, &self.plan.state[k], &s)? {
                    self.sbits[from_at + k / 64] |= 1 << (k % 64);
                }
            }
            // 3. Check `ci`'s tableau atoms on newly discovered successors
            let tab_len = self.plan.checks[ci].tableau_atoms.len();
            if tab_len > 0 {
                for &id in new_succs {
                    let st = self.states[id as usize].clone();
                    let at = id as usize * self.sw;
                    for ti in 0..tab_len {
                        let k = self.plan.checks[ci].tableau_atoms[ti];
                        if eval_state(m, &self.plan.state[k], &st)? {
                            self.sbits[at + k / 64] |= 1 << (k % 64);
                        }
                    }
                }
            }
            // 4. Advance check `ci`'s safety-temporal tracker (if any) in generation order
            if let Some(tr) = &mut self.safety[ci] {
                let sw = self.sw;
                let sbits = &self.sbits;
                if let Some(trace) = tr.add_next(from, &gen_succs, |st, a| {
                    (sbits[st as usize * sw + a as usize / 64] >> (a % 64)) & 1 != 0
                }) {
                    return Ok(Some((self.plan.checks[ci].property.clone(), trace)));
                }
            }
        }
        // Evaluate any remaining plan-level folded/assumption atoms not attached to a check
        // (for instance from a property that folded to TRUE with no surviving check).
        for ei in 0..edge_count {
            let e = edge_start + ei;
            let t = self.dst[e];
            let tv = self.states[t as usize].clone();
            for si in 0..self.plan.used_step.len() {
                let k = self.plan.used_step[si];
                if !done_step[k] && eval_step(m, &self.plan, k, &s, &tv)? {
                    self.ebits[e * self.ew + k / 64] |= 1 << (k % 64);
                }
            }
        }
        let from_at = from as usize * self.sw;
        for si in 0..self.plan.source_atoms.len() {
            let k = self.plan.source_atoms[si];
            if !done_src[k] && eval_state(m, &self.plan.state[k], &s)? {
                self.sbits[from_at + k / 64] |= 1 << (k % 64);
            }
        }
        Ok(None)
    }

    /// Records state `from`'s deduplicated outgoing edges using precomputed step-atom bits
    /// (parallel BFS commit; non-VIEW graphs only).
    pub fn push_expanded_bits(
        &mut self,
        m: &Machine<'p>,
        from: u32,
        edges: Vec<(u32, Option<Label>, Vec<u64>)>,
    ) -> R<()> {
        debug_assert!(!self.view);
        debug_assert_eq!(from as usize + 1, self.off.len());
        let edge_count = edges.len();
        self.room(m, 1, edge_count)?;
        for (t, label, bits) in edges {
            debug_assert_eq!(bits.len(), self.ew);
            let at = self.ebits.len();
            self.ebits.resize(at + self.ew, 0, Some(&m.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
            for (i, &w) in bits.iter().enumerate() {
                self.ebits[at + i] = w;
            }
            self.dst.push_within_capacity(t);
            self.labels.push_within_capacity(label);
        }
        self.off.push_within_capacity(self.dst.len());
        Ok(())
    }

    /// Records the step Next generated from state `from` to kept state `to`, through the
    /// action `label`; under a VIEW `reached` builds the state the step reached, which may be
    /// another of `to`'s view
    pub fn edge(
        &mut self,
        m: &Machine<'p>,
        from: u32,
        to: u32,
        label: Label,
        reached: impl FnOnce() -> List<Value>,
    ) -> R<()> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        let reached = self.view.then(reached);
        let kept = self.states.len();
        self.pending
            .push((to, Some(label), reached), Some(&m.memory), || {
                format!("the liveness graph of {kept} states")
            })
    }

    /// Ends the expansion of state `from`, whose successors are all generated: its edges, the
    /// stuttering step among them, with their step atoms evaluated
    pub fn expanded(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        if self.view {
            return self.expanded_views(m, from);
        }
        let kept_states = self.states.len();
        // Reuse `self.pending`'s allocation across states so bounded runs do not re-grow and
        // re-read `/proc/self/status` on every expanded state.
        self.pending.push((from, None, None), Some(&m.memory), || {
            format!("the liveness graph of {kept_states} states")
        })?;
        self.pending.sort_by_key_budgeted(
            Some(&m.memory),
            || format!("the liveness graph of {kept_states} states"),
            |&(t, ..)| t,
        )?;
        self.pending.dedup_by_key(|&mut (t, ..)| t);
        let edge_count = self.pending.len();
        self.room(m, 1, edge_count)?;
        let s = self.states[from as usize].clone();
        for i in 0..edge_count {
            let (t, label) = (self.pending[i].0, self.pending[i].1.take());
            let at = self.ebits.len();
            self.ebits.resize(at + self.ew, 0, Some(&m.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
            let tv = self.states[t as usize].clone();
            for &k in &self.plan.used_step {
                if eval_step(m, &self.plan, k, &s, &tv)? {
                    self.ebits[at + k / 64] |= 1 << (k % 64);
                }
            }
            self.dst.push_within_capacity(t);
            self.labels.push_within_capacity(label);
        }
        self.pending.clear();
        self.off.push_within_capacity(self.dst.len());
        Ok(())
    }

    /// [`Self::expanded`] under a VIEW: an edge per successor, in the order Next generated
    /// them and the stutter after them, each with its step atoms read on the successor it
    /// reached, as is each tableau atom. Edges to one node keep that order, and one with an
    /// earlier one's atoms, and successor where a tableau reads it, adds nothing
    fn expanded_views(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        let kept_states = self.states.len();
        let s = self.states[from as usize].clone();
        self.pending
            .push((from, None, Some(s.clone())), Some(&m.memory), || {
                format!("the liveness graph of {kept_states} states")
            })?;
        self.pending.sort_by_key_budgeted(
            Some(&m.memory),
            || format!("the liveness graph of {kept_states} states"),
            |&(t, ..)| t,
        )?;
        let out_len = self.pending.len();
        let (ew, dw) = (self.ew, self.dw);
        // each successor's step and tableau atoms, every one evaluated as TLC evaluates them
        let mut bits = BudgetedVec::new();
        bits.resize(
            out_len.saturating_mul(ew + dw),
            0u64,
            Some(&m.memory),
            || format!("the liveness graph of {kept_states} states"),
        )?;
        for (i, (_, _, reached)) in self.pending.iter().enumerate() {
            let t = reached
                .as_ref()
                .expect("under a VIEW each edge keeps its successor");
            let row = &mut bits[i * (ew + dw)..(i + 1) * (ew + dw)];
            for &k in &self.plan.used_step {
                if eval_step(m, &self.plan, k, &s, t)? {
                    row[k / 64] |= 1 << (k % 64);
                }
            }
            if dw > 0 {
                for &k in &self.plan.tableau_atoms {
                    if eval_state(m, &self.plan.state[k], t)? {
                        row[ew + k / 64] |= 1 << (k % 64);
                    }
                }
            }
        }
        let row = |i: usize| &bits[i * (ew + dw)..(i + 1) * (ew + dw)];
        let mut kept: BudgetedVec<usize> =
            BudgetedVec::with_capacity(out_len, Some(&m.memory), || {
                format!("the liveness graph of {kept_states} states")
            })?;
        let mut group = 0;
        for i in 0..out_len {
            if kept
                .last()
                .is_some_and(|&j| self.pending[j].0 != self.pending[i].0)
            {
                group = kept.len();
            }
            let repeats = kept[group..]
                .iter()
                .any(|&j| row(j) == row(i) && (dw == 0 || self.pending[j].2 == self.pending[i].2));
            if !repeats {
                kept.push_within_capacity(i);
            }
        }
        self.room(m, 1, kept.len())?;
        let states_len = self.states.len();
        for i in kept {
            let (t, label, reached) = &self.pending[i];
            let reached = reached
                .as_ref()
                .expect("under a VIEW each edge keeps its successor");
            let r = row(i);
            self.ebits
                .extend_from_slice(&r[..ew], Some(&m.memory), || {
                    format!("the liveness graph of {states_len} states")
                })?;
            self.dbits
                .extend_from_slice(&r[ew..], Some(&m.memory), || {
                    format!("the liveness graph of {states_len} states")
                })?;
            self.own
                .push_within_capacity(*reached == self.states[*t as usize]);
            self.dst.push_within_capacity(*t);
            self.labels.push_within_capacity(label.clone());
        }
        self.pending.clear();
        self.off.push_within_capacity(self.dst.len());
        Ok(())
    }

    pub fn state_bit(&self, s: u32, atom: usize) -> bool {
        self.sbits[s as usize * self.sw + atom / 64] >> (atom % 64) & 1 != 0
    }

    pub fn step_bit(&self, e: usize, atom: usize) -> bool {
        self.ebits[e * self.ew + atom / 64] >> (atom % 64) & 1 != 0
    }

    /// Under a VIEW whose tableau reads state atoms, tableau atom `atom` on the successor
    /// edge `e`'s step reached
    pub fn reached_bit(&self, e: usize, atom: usize) -> bool {
        self.dbits[e * self.dw + atom / 64] >> (atom % 64) & 1 != 0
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
        debug_assert!(!self.view);
        let r = self.edges(s);
        self.dst[r.clone()]
            .binary_search(&t)
            .ok()
            .map(|i| r.start + i)
    }
}

/// The errors TLC's liveness step (`LiveCheck.addNextState`) may raise as it checks a state it
/// expanded, each with the label of the atom that raised it
#[derive(Default)]
pub(crate) struct StepFaults {
    /// Raised by an atom TLC evaluates there whatever the others give: a step atom on a step
    /// (`OrderOfSolution.checkAction`) or a source atom on the state (`checkState`, with the
    /// fairness `ENABLED`)
    pub certain: Vec<(String, AtomFault)>,
    /// Raised by a tableau atom on a new successor, which TLC evaluates only where the node's
    /// literals before it hold
    pub conditional: Vec<(String, AtomFault)>,
}

/// How a liveness atom failed to give a Boolean, which decides whether TLC's retry of its
/// liveness step under `CallStackTool` finds a call stack (`Worker.doNextCheckLiveness`)
#[derive(Clone, Debug)]
pub(crate) enum AtomFault {
    /// Evaluating it raised, inside the evaluator, which leaves a call stack
    Raised(Fault),
    /// TLC raised it once evaluation returned, leaving none: a predicate or `<<A>>_v`'s A
    /// whose value is not a Boolean (`LNStateAST.eval`, `LNAction.eval`), or `<<A>>_v`'s two
    /// values of v that cannot be compared. `[A]_v` is one action to TLC, `A \/ UNCHANGED
    /// v`, so all of its errors are raised inside the evaluator
    AfterEval(Fault),
}

impl AtomFault {
    /// The fault, whichever way the atom failed
    pub fn fault(&self) -> &Fault {
        match self {
            Self::Raised(f) | Self::AfterEval(f) => f,
        }
    }
}

impl<'p> Recorder<'p> {
    /// The successors of the state being expanded, as far as it went: each kept state with,
    /// under a VIEW, the state the step reached
    pub fn pending_steps(&self) -> Vec<(u32, Option<List<Value>>)> {
        (0..self.pending.len())
            .map(|i| (self.pending[i].0, self.pending[i].2.clone()))
            .collect()
    }

    /// [`StepFaults`] of TLC's liveness step on `s`, expanded into the kept successors
    /// `steps`, seen or new, with the stuttering step among them, of which `fresh` are new.
    /// Every atom is evaluated, as tier 0 cannot tell which TLC reaches first. A tableau atom
    /// is read on the new successors, as a seen one's were read when it was kept, except
    /// under a VIEW, where TLC reads it on each successor Next generated, which may differ
    /// from the state its view stands for
    pub fn step_faults(
        &mut self,
        m: &Machine<'p>,
        s: &List<Value>,
        steps: &[List<Value>],
        fresh: &[List<Value>],
        after_stop: bool,
    ) -> StepFaults {
        let mut out = StepFaults::default();
        let scheduled = self.use_tlc_schedule();
        let saved = scheduled.then(|| (m.prints.borrow().len(), m.regs.borrow().clone()));
        let eval_st = |a: &Atom<'p>, st: &[Value]| {
            if scheduled {
                state_atom(m, a, st)
            } else {
                state_atom_raw(m, a, st)
            }
        };
        let eval_sp = |a: &Atom<'p>, from: &[Value], to: &[Value]| {
            if scheduled {
                step_atom(m, a, from, to)
            } else {
                step_atom_raw(m, a, from, to)
            }
        };
        // a failing guard owns the error, not the step it prevented
        let mut guards = vec![None; self.plan.state.len()];
        for t in steps {
            for &k in &self.plan.used_step {
                let a = &self.plan.step[k];
                if let Some(en) = a.kind.guard() {
                    let guard = &self.plan.state[en];
                    if !*guards[en].get_or_insert_with(|| match eval_st(guard, s) {
                        Ok(value) => value,
                        Err(f) => {
                            out.certain.push((guard.label.clone(), f));
                            false
                        }
                    }) {
                        continue;
                    }
                }
                if let Err(f) = eval_sp(a, s, t) {
                    out.certain.push((a.label.clone(), f));
                }
            }
        }
        for &k in &self.plan.source_atoms {
            let a = &self.plan.state[k];
            if guards[k].is_none()
                && let Err(f) = eval_st(a, s)
            {
                out.certain.push((a.label.clone(), f));
            }
        }
        let tableau_on = if self.view { steps } else { fresh };
        if !after_stop {
            // on a completed expansion TLC checks every node on every target, but
            // it can skip a later literal even when the eager graph builder read it
            for si in 0..self.plan.schedule.solutions.len() {
                for ni in 0..self.plan.schedule.solutions[si].nodes.len() {
                    let lits = self.plan.schedule.solutions[si].nodes[ni].clone();
                    for t in tableau_on {
                        if let Err(fault) = self.visit_node(&lits, &mut |g, k| {
                            let a = &g.plan.state[k];
                            eval_st(a, t).map_err(|f| (a.label.clone(), f))
                        }) {
                            out.certain.push(fault);
                        }
                    }
                }
            }
        } else {
            // a stopped expansion has only the partial successor set for replay
            for t in tableau_on {
                for &k in &self.plan.tableau_atoms {
                    let a = &self.plan.state[k];
                    if let Err(f) = eval_st(a, t) {
                        out.conditional.push((a.label.clone(), f));
                    }
                }
            }
        }
        if let Some((prints, regs)) = saved {
            m.prints.borrow_mut().truncate(prints);
            *m.regs.borrow_mut() = regs;
        }
        out
    }
}

/// An atom's evaluation, with no effect allowed and any error the interpreter's refusal
fn guarded<T>(m: &Machine<'_>, a: &Atom<'_>, f: impl FnOnce() -> R<T>) -> R<T> {
    let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
    let r = f();
    m.effects.set(was);
    guarded_live(a, || r)
}

/// Maps a liveness atom's evaluation error to an interpreter refusal so the caller's
/// `liveness_failed` can classify it through `step_faults`
fn guarded_live<T>(a: &Atom<'_>, f: impl FnOnce() -> R<T>) -> R<T> {
    f().map_err(|e| {
        Fault::unsupported(format!(
            "an error evaluating the liveness atom {}, which TLC words its own way: {}",
            a.label,
            e.message()
        ))
    })
}

/// The value of state atom `a` on `s`, leaving `m.effects` unchanged
fn eval_state_live<'p>(a: &Atom<'p>, m: &Machine<'p>, s: &[Value]) -> R<bool> {
    guarded_live(a, || eval_state_body(m, a, s))
}

/// The value of step atom `a` on `(s, t)`, leaving `m.effects` unchanged
fn eval_step_live<'p>(a: &Atom<'p>, m: &Machine<'p>, s: &[Value], t: &[Value]) -> R<bool> {
    guarded_live(a, || eval_step_body(m, a, s, t))
}

/// The value of state atom `a` on `s`
pub(crate) fn eval_state<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    guarded(m, a, || eval_state_body(m, a, s))
}

/// The value of state atom `a` on `s`, preserving the underlying evaluation fault (for
/// conformance checking, which distinguishes ordinary property evaluation errors from
/// interpreter refusals) while still deferring side effects.
pub(crate) fn eval_state_raw<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
    let r = eval_state_body(m, a, s);
    m.effects.set(was);
    r
}

fn eval_state_body<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    state_atom(m, a, s).map_err(|f| f.fault().clone())
}

/// [`state_atom`] with no effect allowed
fn state_atom_raw<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> Result<bool, AtomFault> {
    let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
    let r = state_atom(m, a, s);
    m.effects.set(was);
    r
}

/// The value of state atom `a` on `s`, or how it failed
fn state_atom<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> Result<bool, AtomFault> {
    let env = fresh(&a.env);
    match a.kind {
        AtomKind::Pred(e) => {
            match m
                .eval(e, &env, &Ctx::succ(None, St::Full(s)))
                .map_err(AtomFault::Raised)?
            {
                Value::Bool(b) => Ok(b),
                v => Err(AtomFault::AfterEval(Fault::eval(format!(
                    "its value is a {}",
                    v.describe()
                )))),
            }
        }
        AtomKind::Enabled { act, sub } => enabled(m, act, sub, &env, s).map_err(AtomFault::Raised),
        AtomKind::Angle { .. } | AtomKind::Square { .. } | AtomKind::Implied { .. } => {
            unreachable!("a step atom among the state atoms")
        }
    }
}

/// The value of step atom `a` on the step from `s` to `t`, in TLC's order: `<<A>>_v` compares
/// v first, so a step that leaves it unchanged is false without evaluating A, while `[A]_v`
/// evaluates A first and compares v only where A is false, so an error in A is met on every
/// step
fn eval_step<'p>(m: &Machine<'p>, plan: &Plan<'p>, k: usize, s: &[Value], t: &[Value]) -> R<bool> {
    let a = &plan.step[k];
    if let Some(en) = a.kind.guard()
        && !eval_state(m, &plan.state[en], s)?
    {
        return Ok(false);
    }
    guarded(m, a, || eval_step_body(m, a, s, t))
}

/// [`step_atom`] with no effect allowed
fn step_atom_raw<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
    t: &[Value],
) -> Result<bool, AtomFault> {
    let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
    let r = step_atom(m, a, s, t);
    m.effects.set(was);
    r
}

fn eval_step_body<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value], t: &[Value]) -> R<bool> {
    step_atom(m, a, s, t).map_err(|f| f.fault().clone())
}

/// The value of step atom `a` on the step from `s` to `t`, or how it failed
fn step_atom<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
    t: &[Value],
) -> Result<bool, AtomFault> {
    let env = fresh(&a.env);
    let step = Ctx::succ(Some(s), St::Full(t));
    let value = |e| m.eval(e, &env, &step).map_err(AtomFault::Raised);
    match a.kind {
        AtomKind::Angle { act: e, sub, .. } => {
            let (u, v) =
                values(m, sub, &env, St::Full(s), St::Full(t)).map_err(AtomFault::Raised)?;
            if value::eq(&u, &v, m.budget()).map_err(AtomFault::AfterEval)? {
                return Ok(false);
            }
            value(e)?.as_bool().map_err(AtomFault::AfterEval)
        }
        AtomKind::Square { act: e, sub } => {
            if value(e)?.as_bool().map_err(AtomFault::Raised)? {
                return Ok(true);
            }
            same(m, sub, &env, St::Full(s), St::Full(t)).map_err(AtomFault::Raised)
        }
        // tier 0 checks a PROPERTY's top-level [][A]_v as an action property, never as an
        // atom
        AtomKind::Pred(_) | AtomKind::Enabled { .. } | AtomKind::Implied { .. } => {
            unreachable!("a state atom among the step atoms")
        }
    }
}

/// Whether `sub` has one value on `s` and on `t`
fn same<'p>(m: &Machine<'p>, sub: &'p Expr, env: &Env<'p>, s: St<'_>, t: St<'_>) -> R<bool> {
    let (a, b) = values(m, sub, env, s, t)?;
    value::eq(&a, &b, m.budget())
}

/// The values of `sub` on `s` and on `t`
fn values<'p>(
    m: &Machine<'p>,
    sub: &'p Expr,
    env: &Env<'p>,
    s: St<'_>,
    t: St<'_>,
) -> R<(Value, Value)> {
    let a = m.eval(sub, env, &Ctx::succ(None, s))?;
    let b = m.eval(sub, env, &Ctx::succ(None, t))?;
    Ok((a, b))
}

/// `ENABLED <<act>>_sub` on `s`, as TLC's `enabled` computes it: pushes the subscript change onto
/// `act`'s continuation so `A \cdot B` compares `sub` against `A`'s intermediate state, and
/// stops on partial-state errors where TLC reports `TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE`
fn enabled<'p>(
    m: &Machine<'p>,
    act: &'p Expr,
    sub: &'p Expr,
    env: &Env<'p>,
    s: &[Value],
) -> R<bool> {
    witnesses_changed(m, act, sub, env, St::Full(s))
}

/// `env` with every frame copied and nothing a frame keeps once computed: an atom's frames
/// were made once, and what they keep for one state is not their value on the next
fn fresh<'p>(env: &Env<'p>) -> Env<'p> {
    env.as_ref().map(fresh_frame)
}

fn fresh_frame<'p>(f: &Rc<Frame<'p>>) -> Rc<Frame<'p>> {
    let slots = f
        .slots
        .iter()
        .map(|b| match b {
            Binding::Val(v) => Binding::Val(v.clone()),
            Binding::Thunk(x, e) => Binding::Thunk(x, fresh(e)),
            Binding::Arg(x, e, _) => Binding::Arg(x, fresh(e), Memo::default()),
            Binding::Op(c) => Binding::Op(match c {
                Closure::Global(id) => Closure::Global(*id),
                Closure::Lambda(l, e) => Closure::Lambda(l, fresh(e)),
                Closure::Let(d, fr) => Closure::Let(d, fresh_frame(fr)),
            }),
            Binding::Let(d, from, _) => Binding::Let(d, *from, Memo::default()),
        })
        .collect();
    Rc::new(Frame::new(slots, fresh(&f.next)))
}
