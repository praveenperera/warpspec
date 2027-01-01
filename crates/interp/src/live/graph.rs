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

use std::cell::Cell;
use std::rc::Rc;

use crate::action::{Label, witnesses_changed};
use crate::check::Raised;
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Deferral, Env, Frame, Machine, Memo, St};
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::startup::ReadAtoms;
use crate::uses::{ExecutionPlan, Repeats};
use crate::value::{self, Value};
use warpspec_abi::RaisedKind;
use warpspec_sema::hir::Expr;

use warpspec_tableau::gba::Untested;
use warpspec_tableau::product::{Literal, Site};
use warpspec_tableau::tlc_graph::{Expand, TlcGraph};
use warpspec_tableau::tlc_schedule::Solution;
use warpspec_tlc_value::order::OrderStamp;

use super::ahead::{ReadAhead, ReadPlan, StepRow};
use super::formula::{Atom, AtomKind, Plan};
use super::labels::EdgeLabels;
use super::order::{OrderRefusal, Row, commit};

/// How TLC's liveness step on one state ended: every check complete, the safety-temporal
/// violation a solution met, or the first atom that raised
#[derive(Debug)]
pub(crate) enum Expansion {
    Complete,
    SafetyHit { property: String, trace: Vec<u32> },
    AtomFault { atom: String, fault: AtomFault },
}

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
    fn kept(&mut self, _: &[Value], _: &List<Value>, _: u64) -> R<Option<u32>> {
        Err(no_revisit())
    }
}

fn no_revisit() -> Fault {
    Fault::unsupported("TLC's liveness revisit of an expanded state outside the search")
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
                    )
            }
            (Self::Atom(..), Self::Refuse(_))
            | (Self::Refuse(_), Self::Atom(..))
            | (Self::Refuse(_), Self::Refuse(_)) => false,
        }
    }
}

/// A state as TLC's liveness step evaluates it: its values and its level
#[derive(Clone)]
struct Visit {
    values: List<Value>,
    level: u64,
    /// The graph state these values are, in its own representation
    stored: Option<u32>,
}

/// A step out of the state being expanded
struct Pending {
    to: u32,
    /// The action that gave it, none for the implicit stuttering step
    label: Option<Label>,
    /// The concrete target under a VIEW or where its representation differs from the stored
    /// state's
    reached: Option<List<Value>>,
    /// The step's atoms a worker read
    ahead: StepRow,
}

/// The order entry of an implicit stuttering step, which Next did not generate
const STUTTER: u32 = u32::MAX;

/// Whether no evaluation can change `state`: it holds no lazy value and no list TLC may still
/// normalize, so evaluating a predicate or Next on it again takes the same path to the same
/// value ([`OrderStamp`]), on this machine or on one that holds a copy
pub(crate) fn settled<'v>(state: impl IntoIterator<Item = &'v Value>) -> bool {
    let stamp = OrderStamp::of_all(state);
    !stamp.holds_lazy() && stamp.pending() == 0
}

/// What the graph already answers where the plan's evaluations compute nothing but values
/// ([`Repeats::Recorded`]) and the graph is not one of views
///
/// An expansion is exact where its state and every successor kept are [`settled`] and each
/// step reached its stored state's own representation, so Next, the successor checks and every
/// action check of the solutions that ran give on a revisit what they gave then
#[derive(Default)]
struct Recorded {
    /// By expanded state, the one expanding last
    exact: BudgetedVec<bool>,
    /// Each expansion's edges by number from its first, in the order Next first generated
    /// their targets, then [`STUTTER`] where no action gave the self-loop
    order: BudgetedVec<u32>,
    /// The targets Next generated in the expansion under way, repeats included
    generated: BudgetedVec<u32>,
}

impl Recorded {
    /// Notes the targets of `pending` in the order Next generated them
    fn generate(&mut self, m: &Machine<'_>, pending: &[Pending]) -> R<()> {
        self.generated.clear();
        for Pending { to, .. } in pending {
            self.generated.push(*to, Some(&m.limits.memory), || {
                "liveness successors in Next's order".into()
            })?;
        }
        Ok(())
    }

    /// Records the expansion of `from` into `edges`, sorted by target, whose Next finished
    /// where `finished`
    fn expand(
        &mut self,
        m: &Machine<'_>,
        from: u32,
        edges: &[Pending],
        settled: &[bool],
        finished: bool,
    ) -> R<()> {
        let gate = &m.limits.memory;
        let settled = |s: u32| settled[s as usize];
        let exact = finished
            && settled(from)
            && (edges.iter()).all(|e| e.reached.is_none() && settled(e.to));
        self.exact
            .push(exact, Some(gate), || "exact expansions".into())?;
        let first = self.order.len();
        self.order
            .resize(first + edges.len(), STUTTER, Some(gate), || {
                "liveness steps in Next's order".into()
            })?;
        if !exact {
            return Ok(());
        }
        let mut met = vec![false; edges.len()];
        let mut at = first;
        for to in self.generated.iter() {
            let edge = edges.partition_point(|e| e.to < *to);
            if !std::mem::replace(&mut met[edge], true) {
                self.order[at] = u32::try_from(edge).expect("graph states are numbered in u32");
                at += 1;
            }
        }
        Ok(())
    }
}

/// The graph as an expansion reads it back: its completed expansions and the one under way
#[derive(Clone, Copy)]
struct Kept<'a> {
    recorded: Option<&'a Recorded>,
    settled: &'a [bool],
    states: &'a [List<Value>],
    off: &'a [usize],
    dst: &'a [u32],
    pending: &'a [Pending],
}

impl Kept<'_> {
    fn settled(&self, s: u32) -> bool {
        self.recorded.is_some() && self.settled[s as usize]
    }

    fn exact(&self, s: u32) -> bool {
        self.recorded
            .is_some_and(|r| r.exact.get(s as usize).copied().unwrap_or(false))
    }

    /// The successors of `s`, whose expansion is exact, in Next's order
    fn successors(&self, s: u32) -> impl Iterator<Item = u32> {
        let start = self.off[s as usize];
        let end = self.off.get(s as usize + 1);
        let edges = end.map_or(self.pending.len(), |end| end - start);
        let order = self
            .recorded
            .map_or(&[][..], |r| &r.order[start..start + edges]);
        (order.iter().copied().take_while(|&e| e != STUTTER)).map(move |e| match end {
            Some(_) => self.dst[start + e as usize],
            None => self.pending[e as usize].to,
        })
    }
}

/// The atoms evaluated on each step of the expansion under way, in one buffer every expansion
/// reuses
#[derive(Default)]
struct EdgeRows {
    width: usize,
    values: BudgetedVec<u64>,
    seen: BudgetedVec<u64>,
    /// The step atoms evaluated, apart from those a disabled weak action leaves false unread
    evaluated: BudgetedVec<u64>,
}

impl EdgeRows {
    /// Starts an expansion of `edges` steps, with `width` words of untested atoms each
    fn start(&mut self, m: &Machine<'_>, edges: usize, width: usize) -> R<()> {
        self.width = width;
        for bits in [&mut self.values, &mut self.seen, &mut self.evaluated] {
            bits.clear();
            bits.resize(
                edges.saturating_mul(width),
                0,
                Some(&m.limits.memory),
                || "liveness edge rows".into(),
            )?;
        }
        Ok(())
    }

    fn row(&self, edge: usize) -> &[u64] {
        &self.values[edge * self.width..(edge + 1) * self.width]
    }

    /// Which of edge `edge`'s atoms were evaluated, word for word with [`Self::row`]
    fn tested(&self, edge: usize) -> &[u64] {
        &self.seen[edge * self.width..(edge + 1) * self.width]
    }

    /// The value of step atom `k` on edge `edge`, from `evaluate` unless this expansion
    /// evaluated it there and `repeats` says it can only give that value again
    fn step(
        &mut self,
        edge: usize,
        k: usize,
        repeats: bool,
        evaluate: impl FnOnce() -> Result<bool, Stop>,
    ) -> Result<bool, Stop> {
        let word = edge * self.width + k / 64;
        let mask = 1u64 << (k % 64);
        if repeats && self.evaluated[word] & mask != 0 {
            return Ok(self.values[word] & mask != 0);
        }
        let value = evaluate()?;
        self.evaluated[word] |= mask;
        Ok(value)
    }

    fn record(&mut self, edge: usize, offset: usize, k: usize, label: &str, value: bool) -> R<()> {
        let start = edge * self.width + offset;
        StateRow {
            values: &mut self.values[start..],
            seen: &mut self.seen[start..],
        }
        .record(k, label, value)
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
    /// Whether the graph is one of views
    pub view: bool,
    pub(super) agreement: warpspec_tableau::product::ViewAgreement,
    /// Under a VIEW with a tableau reading a state atom, `dw` words per edge of the atoms of
    /// [`Plan::tableau_atoms`] on the successor the step reached; else 0 and empty
    pub dbits: BudgetedVec<u64>,
    /// Which of `dbits` the step evaluated, so an untested atom never reads as false
    pub(super) dbits_set: BudgetedVec<u64>,
    pub dw: usize,
    /// Under a VIEW, whether each edge's step reached the state its target stands for rather
    /// than another of its view; else empty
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

/// Truth values already read for one state, with repeated reads checked during replay
struct StateRow<'a> {
    values: &'a mut [u64],
    seen: &'a mut [u64],
}

impl<'a> StateRow<'a> {
    fn new(id: u32, width: usize, values: &'a mut [u64], seen: &'a mut [u64]) -> Self {
        let start = id as usize * width;
        let row = start..start + width;
        Self {
            values: &mut values[row.clone()],
            seen: &mut seen[row],
        }
    }

    fn record(&mut self, atom: usize, label: &str, value: bool) -> R<()> {
        let word = atom / 64;
        let mask = 1u64 << (atom % 64);
        if self.seen[word] & mask != 0 && (self.values[word] & mask != 0) != value {
            return Err(Fault::unsupported(format!(
                "liveness atom {label} changed value on the same state across evaluations"
            )));
        }
        self.seen[word] |= mask;
        if value {
            self.values[word] |= mask;
        }
        Ok(())
    }
}

/// Edges of completed expansions and the row still being evaluated, both sorted by target
struct RevisitEdges<'a> {
    off: &'a [usize],
    dst: &'a [u32],
    bits: &'a [u64],
    width: usize,
    succs: &'a [(u32, Visit)],
    rows: &'a EdgeRows,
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
/// again through the search
struct Revisits<'a, 'p> {
    m: &'a Machine<'p>,
    plan: &'a Plan<'p>,
    solution: &'a Solution,
    edges: Option<RevisitEdges<'a>>,
    kept: Kept<'a>,
    sbits: &'a mut BudgetedVec<u64>,
    sbits_set: &'a mut BudgetedVec<u64>,
    sw: usize,
    regen: &'a mut dyn Regenerate<'p>,
    row: &'a mut Row,
    pairs: usize,
}

impl<'p> Revisits<'_, 'p> {
    /// State atom `k` on `s`, checked against the shared graph state even under VIEW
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
        StateRow::new(at, self.sw, self.sbits, self.sbits_set).record(k, &atom.label, value)?;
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
        for &k in &self.solution.state {
            self.state(k as usize, at, s)?;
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
        for check in &self.solution.action_checks {
            let bit = check.evaluate(
                |k| self.state(k, from, s),
                |k| {
                    let atom = &plan.step[k];
                    m.with_levels(s.level, next, || step_atom(m, atom, &s.values, &t.values))
                        .map_err(|f| Stop::at(atom, f))
                },
            )?;
            if let Some((k, value)) = bit {
                self.edges
                    .as_ref()
                    .expect("only expansions revisit edges")
                    .check(from, to, k, &plan.step[k].label, value)?;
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

    fn reached(&mut self, pair: u32, s: &Visit, root: bool) -> Result<(), Stop> {
        Ok(self.row.reached(pair, s.level, root)?)
    }

    fn enter(&mut self) {
        self.row.enter(self.m);
    }
}

/// What TLC's tableau graph holds for a pair, which the search's memory admits
const PAIR_BYTES: u64 = 64;

impl<'p> Plan<'p> {
    /// TLC evaluates each implied temporal again to name the violated properties
    /// on the lasso `path` over `states`, whose cycle starts at `cycle`
    pub(crate) fn attribute(
        &self,
        m: &Machine<'p>,
        states: &[List<Value>],
        path: &[u32],
        cycle: usize,
    ) -> R<()> {
        let Some(replay) = &self.replay else {
            return Ok(());
        };
        for f in &replay.formulas {
            // TLC emits a separate diagnostic on a failed attribution. Do not
            // publish a lasso without that diagnostic
            on_lasso(m, (states, path, cycle), 0, f, &replay.atoms).map_err(|fault| {
                if fault.is_tlc_error() {
                    Fault::unsupported(format!("attributing a temporal violation raised {fault}"))
                } else {
                    fault
                }
            })?;
        }
        Ok(())
    }

    /// How the temporal predicate `name` raises an error of class `kind` on the step from
    /// `from` to `to`, or None where it raises no such error
    pub(crate) fn raised(
        &self,
        m: &Machine<'p>,
        name: &str,
        kind: RaisedKind,
        from: &[Value],
        to: &[Value],
    ) -> R<Option<AtomFault>> {
        let state = (self.state.iter().filter(|a| a.label == name))
            .flat_map(|a| [from, to].map(|s| state_atom(m, a, s).err()));
        let step =
            (self.step.iter().filter(|a| a.label == name)).map(|a| step_atom(m, a, from, to).err());
        for fault in state.chain(step).flatten() {
            if Raised::of(fault.fault()).and_then(Raised::claimed) == Some(kind) {
                return Ok(Some(fault));
            }
            if !fault.fault().is_tlc_error() {
                return Err(fault.fault().clone());
            }
        }
        Ok(None)
    }

    /// Whether the behavior `states` ends where the safety part of check `index` is violated
    /// already: some run of its tableau over the states, which may stutter, reaches the
    /// accepting sink
    pub(crate) fn ends_badly(&self, m: &Machine<'p>, index: usize, states: &[&[Value]]) -> bool {
        let Some(tableau) = self.checks.get(index).map(|c| &c.tableau) else {
            return false;
        };
        let safety = (self.schedule.solutions.iter()).any(|s| s.safety_checks.contains(&index));
        let (true, Some(sink), Some((first, rest))) =
            (safety, tableau.safety_sink, states.split_first())
        else {
            return false;
        };
        // a predicate that raises gives its node no run, as TLC never got past it
        let holds = |node: usize, s: &[Value]| {
            tableau.nodes[node].lits.iter().all(|&raw| {
                raw & 2 == 0 && {
                    let lit = Literal::decode(raw);
                    let value = eval_state_raw(m, &self.state[lit.atom() as usize], s);
                    value.is_ok_and(|v| v == lit.positive())
                }
            })
        };
        let run = |start: Vec<usize>, s: &[Value]| {
            let mut met = vec![false; tableau.nodes.len()];
            let mut open = start;
            while let Some(node) = open.pop() {
                if !met[node] && holds(node, s) {
                    met[node] = true;
                    open.extend(&tableau.nodes[node].succ);
                }
            }
            met
        };
        let init = (0..tableau.nodes.len()).filter(|&n| tableau.nodes[n].init);
        let last = rest.iter().fold(run(init.collect(), first), |met, s| {
            let reached = (0..met.len()).filter(|&n| met[n]);
            run(
                reached
                    .flat_map(|n| tableau.nodes[n].succ.iter().copied())
                    .collect(),
                s,
            )
        });
        last[sink]
    }
}

/// The value of `f` at position `i` of a lasso: its states, its walk over them and where the
/// walk's cycle starts
fn on_lasso<'p>(
    m: &Machine<'p>,
    lasso: (&[List<Value>], &[u32], usize),
    i: usize,
    f: &warpspec_tableau::Tf,
    atoms: &warpspec_tableau::frontend::Atoms<&'p Expr, Env<'p>>,
) -> R<bool> {
    use warpspec_tableau::Tf;
    let (states, path, cycle) = lasso;
    m.budget().tick()?;
    let state = |at: usize| &states[path[at] as usize];
    let eval = |x, at| on_lasso(m, lasso, at, x, atoms);
    Ok(match f {
        Tf::Bool(b) => *b,
        // TLC reads each lasso state at its depth, the first at level 1, and a step's
        // next state at the depth of the state it steps to, the cycle's first on closing
        Tf::State(k, positive) => {
            let level = (i + 1) as u64;
            m.with_levels(level, None, || {
                eval_state_body(m, &atoms.state[*k], state(i))
            })? == *positive
        }
        Tf::Step(k, positive) => {
            let next = if i + 1 == path.len() { cycle } else { i + 1 };
            let levels = ((i + 1) as u64, Some((next + 1) as u64));
            m.with_levels(levels.0, levels.1, || {
                eval_step_body(m, &atoms.step[*k], state(i), state(next))
            })? == *positive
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

impl<'p> Recorder<'p> {
    /// The recorder of `plan`'s graph, of views where `view`, for a check that runs as `exec`
    /// says, whose counters the row proofs take to commute
    pub fn new(plan: Plan<'p>, view: bool, exec: &ExecutionPlan) -> Self {
        let sw = plan.state.len().div_ceil(64).max(1);
        let ew = plan.step.len().div_ceil(64).max(1);
        let dw = if view && !plan.tableau_atoms.is_empty() {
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
            view,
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
                Repeats::Recorded if !view => Some(Recorded::default()),
                Repeats::Recorded | Repeats::Evaluated => None,
            },
        }
    }

    /// TLC evaluates each implied temporal again to name the violated properties
    pub(super) fn replay_properties(&self, m: &Machine<'p>, path: &[u32], cycle: usize) -> R<()> {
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
            .saturating_add(if self.view {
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
            || (self.view && self.own.try_reserve_admitted(edges, gate).is_err())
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
        let sw = plan.state.len().div_ceil(64).max(1);
        let mut bits = vec![0u64; sw];
        for k in atoms {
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
        self.sbits
            .resize(at + self.sw, 0, Some(&m.limits.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
        self.sbits_set
            .resize(at + self.sw, 0, Some(&m.limits.memory), || {
                format!("the liveness graph of {} states", self.states.len())
            })?;
        self.settled.push(
            !self.view && settled(t.iter()),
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
                reached: self.view.then(|| self.states[from as usize].clone()),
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
        if self.view {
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
            let r = self.run_solution(m, si, from, level, &mut rows, regen);
            match (&result, r) {
                (_, Ok(Expansion::Complete)) => {}
                // TLC reports a safety-temporal violation once the step's other solutions
                // ran, so their prints and writes come first
                (Ok(Expansion::Complete), Ok(hit @ Expansion::SafetyHit { .. })) => {
                    result = Ok(hit);
                }
                // TLC reports a later solution's error beside the violation, two errors
                (Ok(Expansion::SafetyHit { .. }), Ok(_) | Err(_)) => {
                    result = Err(Fault::unsupported(
                        "a liveness step that meets a safety-temporal violation and another \
                         error, both of which TLC reports",
                    ));
                    break;
                }
                // an atom's error ends the step (`TableauLiveChecker` throws it)
                (_, r) => {
                    result = r;
                    break;
                }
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
            view,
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
        let (sw, ew, dw, view) = (*sw, *ew, *dw, *view);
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
                for check in &solution.action_checks {
                    let bit = check.evaluate(&mut source_bit, |k| {
                        rows.step(ei, k, repeats, || {
                            if repeats && let Some(value) = ahead.step(&pending[ei].ahead, k) {
                                return Ok(value);
                            }
                            let a = &plan.step[k];
                            m.with_levels(level, next, || step_atom(m, a, &source, &to))
                                .map_err(|f| Stop::at(a, f))
                        })
                    })?;
                    if let Some((k, value)) = bit {
                        rows.record(ei, 0, k, &plan.step[k].label, value)?;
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
        for &k in &solution.state {
            if let Err(stop) = source_bit(k as usize) {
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
                let own = !view || same_state(&to, &states[id as usize]);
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
            graph.add_next(&mut x, from, &succs, |ei, t1| {
                holds[ei * particles + t1 as usize]
            })
        };
        let trace = match stepped {
            Ok(trace) => trace,
            Err(Stop::Refuse(f)) => {
                row.abandon(m);
                return Err(f);
            }
            Err(stop) => {
                row.abandon(m);
                if !ordered {
                    return Err(OrderRefusal::Fault.fault());
                }
                return reported(stop);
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

    /// Under a VIEW, drops each pending step whose concrete successor an earlier one in its
    /// view already reached, as TLC's liveness step keeps its successors in a set keyed by the
    /// state's own fingerprint rather than its view's (`LiveCheck.addNextState`): the first
    /// generated copy keeps its representation and level, and a generated self-loop hides the
    /// implicit stuttering step, which sorts after it. Equal states share a view, so only steps
    /// to the same node are compared
    fn dedup_concrete(&mut self) {
        let p = self.pending.as_mut_slice();
        let (mut kept, mut group) = (0, 0);
        for i in 0..p.len() {
            if kept > 0 && p[kept - 1].to != p[i].to {
                group = kept;
            }
            // every pending step under a VIEW carries its concrete successor
            if !p[group..kept].iter().any(|e| e.reached == p[i].reached) {
                p.swap(kept, i);
                kept += 1;
            }
        }
        self.pending.drain(kept..);
    }

    /// Stores the expansion's edges, which [`Self::dedup_concrete`] left with distinct concrete
    /// successors under a VIEW, where several can still step to one graph node
    fn store_edges(&mut self, m: &Machine<'p>, rows: &EdgeRows) -> R<()> {
        self.room(m, 1, self.pending.len())?;
        for i in 0..self.pending.len() {
            let t = self.pending[i].to;
            if self.view {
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
            self.sbits_set[at + k / 64] |= 1 << (k % 64);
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
            for &k in &self.plan.used_step {
                if eval_step(m, &self.plan, k, s, t)? != self.step_bit(e, k) {
                    return Err(super::product::view_refusal(
                        ": replay changes a temporal action or fairness predicate",
                    ));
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
        debug_assert!(!self.view || reached.is_some());
        if self.view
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
        debug_assert!(!self.view);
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
            for &k in &self.plan.used_step {
                if eval_step(m, &self.plan, k, &s, &tv)? {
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
        tested(&self.sbits, &self.sbits_set, self.sw, s, atom)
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
        debug_assert!(!self.view);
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

/// An atom's evaluation, with no effect allowed and any error the interpreter's refusal
fn guarded<T>(m: &Machine<'_>, a: &Atom<'_>, f: impl FnOnce() -> R<T>) -> R<T> {
    let _deferred = m.defer_as(Deferral::Liveness);
    f().map_err(|e| {
        if matches!(e, Fault::Internal(_)) {
            return e;
        }
        Fault::unsupported(format!(
            "an error evaluating the liveness atom {}, which TLC words its own way: {}",
            a.label,
            e.message()
        ))
    })
}

/// The value of state atom `a` on `s`
pub(crate) fn eval_state<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    guarded(m, a, || eval_state_body(m, a, s))
}

/// The value of state atom `a` on `s`, preserving the underlying evaluation fault (for
/// conformance checking, which distinguishes ordinary property evaluation errors from
/// interpreter refusals) while still deferring side effects.
pub(crate) fn eval_state_raw<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    let _deferred = m.defer_as(Deferral::Liveness);
    eval_state_body(m, a, s)
}

fn eval_state_body<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    state_atom(m, a, s).map_err(|f| f.fault().clone())
}

/// The value of state atom `a` on `s`, or how it failed
pub(super) fn state_atom<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
) -> Result<bool, AtomFault> {
    m.fast_tool(|| state_value(m, a, s))
}

fn state_value<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> Result<bool, AtomFault> {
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
        AtomKind::Angle { .. }
        | AtomKind::Square { .. }
        | AtomKind::Bare(_)
        | AtomKind::Implied { .. } => {
            unreachable!("a step atom among the state atoms")
        }
    }
}

/// The value of step atom `a` on the step from `s` to `t`, in TLC's order: `<<A>>_v` compares
/// v first, so a step that leaves it unchanged is false without evaluating A, while `[A]_v`
/// evaluates A first and compares v only where A is false, so an error in A is met on every
/// step. An action with no subscript is A alone
fn eval_step<'p>(m: &Machine<'p>, plan: &Plan<'p>, k: usize, s: &[Value], t: &[Value]) -> R<bool> {
    let a = &plan.step[k];
    if let Some(en) = a.kind.guard()
        && !eval_state(m, &plan.state[en], s)?
    {
        return Ok(false);
    }
    guarded(m, a, || eval_step_body(m, a, s, t))
}

fn eval_step_body<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value], t: &[Value]) -> R<bool> {
    step_atom(m, a, s, t).map_err(|f| f.fault().clone())
}

/// The value of step atom `a` on the step from `s` to `t`, or how it failed
pub(super) fn step_atom<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
    t: &[Value],
) -> Result<bool, AtomFault> {
    m.fast_tool(|| step_value(m, a, s, t))
}

fn step_value<'p>(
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
        AtomKind::Bare(e) => value(e)?.as_bool().map_err(AtomFault::AfterEval),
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
                Closure::Undefined => Closure::Undefined,
                Closure::Lambda(l, e) => Closure::Lambda(l, fresh(e)),
                Closure::Let(d, fr) => Closure::Let(d, fresh_frame(fr)),
            }),
            Binding::Let(d, from, _) => Binding::Let(d, *from, Memo::default()),
        })
        .collect();
    Rc::new(Frame::new(slots, fresh(&f.next)))
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;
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
        let mut graph = Recorder::new(plan, false, &ExecutionPlan::default());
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
                let label = Label {
                    name: name.into(),
                    args: None,
                    split,
                };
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
