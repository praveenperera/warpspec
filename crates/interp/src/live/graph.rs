//! The state graph the liveness checks search, recorded as the breadth-first search runs, as
//! the compiled pipeline's liveness pass records it (`host/src/liveness.rs`): a node per kept
//! state, numbered as the search keeps them, and an edge per distinct step from each expanded
//! state, the stuttering step to itself included, in the order of their targets. Successors a
//! CONSTRAINT or ACTION_CONSTRAINT prunes are not in it
//!
//! A kept state's atoms are evaluated when it is kept and an expanded state's steps once its
//! successors are all generated, so no atom TLC evaluates before the search stops goes
//! unevaluated here; an error in one is TLC's, which it words its own way, so the
//! interpreter declines the spec rather than word it
//!
//! Under a VIEW a node stands for every state of its view, the first the search kept, and a
//! step to a state of a view already kept is an edge to that view's node. TLC keeps an edge
//! per successor there, so the graph does too: each step's atoms are read on the successor
//! Next generated, as are the state atoms a tableau reads, which TLC tests on each successor
//! rather than on the state its view stands for, and only an edge repeating an earlier one's
//! atoms to the same node (and, where a tableau reads them, its successor) is dropped

use std::rc::Rc;

use crate::action::{Label, witnesses};
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Deferral, Effects, Env, Frame, Machine, Memo, St};
use crate::ir::Expr;
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::value::{self, Value};

use super::formula::{Atom, AtomKind, Plan};

/// The graph as far as the search has gone, and the checks it is for
pub(crate) struct Recorder<'p> {
    pub plan: Plan<'p>,
    pub states: BudgetedVec<List<Value>>,
    /// The initial states, in the order the search kept them
    pub init: BudgetedVec<u32>,
    /// Each state's atom bits, `sw` words a state
    pub sbits: BudgetedVec<u64>,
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
        Recorder {
            plan,
            states: BudgetedVec::new(),
            init: BudgetedVec::new(),
            sbits: BudgetedVec::new(),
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
        }
    }

    /// Admits and fallibly reserves room across the recorder's budgeted vectors for `states`
    /// more states and `edges` more edges
    fn room(&mut self, m: &Machine<'p>, states: usize, edges: usize) -> R<()> {
        let growth = self
            .states
            .projected_growth(states)
            .saturating_add(self.init.projected_growth(states))
            .saturating_add(self.sbits.projected_growth(states * self.sw))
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

    /// Evaluates the liveness state atoms for `t` under `plan`, returning `sw` bit-words.
    pub fn eval_state_bits(m: &Machine<'p>, plan: &Plan<'p>, t: &List<Value>) -> R<Vec<u64>> {
        let sw = plan.state.len().div_ceil(64).max(1);
        let mut bits = vec![0u64; sw];
        for &k in &plan.used_state {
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
            if eval_step(m, &plan.step[k], s, tv)? {
                bits[k / 64] |= 1 << (k % 64);
            }
        }
        Ok(bits)
    }

    /// Records state `id` using precomputed state-atom bit words (parallel BFS commit).
    pub fn push_state_bits(
        &mut self,
        m: &Machine<'p>,
        id: u32,
        t: &List<Value>,
        initial: bool,
        bits: &[u64],
    ) -> R<()> {
        debug_assert_eq!(id as usize, self.states.len());
        debug_assert_eq!(bits.len(), self.sw);
        self.room(m, 1, 0)?;
        self.states.push_within_capacity(t.clone());
        if initial {
            self.init.push_within_capacity(id);
        }
        let at = self.sbits.len();
        self.sbits.resize(at + self.sw, 0, Some(&m.memory), || {
            format!("the liveness graph of {} states", self.states.len())
        })?;
        for (i, &w) in bits.iter().enumerate() {
            self.sbits[at + i] = w;
        }
        Ok(())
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

    /// Records state `id`, the search's newest, and evaluates its atoms
    pub fn state(&mut self, m: &Machine<'p>, id: u32, t: &List<Value>, initial: bool) -> R<()> {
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
        for &k in &self.plan.used_state {
            if eval_state(m, &self.plan.state[k], t)? {
                self.sbits[at + k / 64] |= 1 << (k % 64);
            }
        }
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
                if eval_step(m, &self.plan.step[k], &s, &tv)? {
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
                if eval_step(m, &self.plan.step[k], &s, t)? {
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

    /// The states expanded so far, `0..expanded_states()`, whose edges the graph holds: every state
    /// once the search is complete, and those before the level being queued when a periodic
    /// check runs, which skips the rest as TLC's skips a node whose successors it does not
    /// know yet
    pub fn expanded_states(&self) -> usize {
        self.off.len() - 1
    }

    /// State `s`'s edges, as indices into `dst`, of an expanded state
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

/// An atom's evaluation, with no effect allowed and any error the interpreter's refusal
fn guarded<T>(m: &Machine<'_>, a: &Atom<'_>, f: impl FnOnce() -> R<T>) -> R<T> {
    let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
    let r = f();
    m.effects.set(was);
    r.map_err(|e| {
        Fault::unsupported(format!(
            "an error evaluating the liveness atom {}, which TLC words its own way: {}",
            a.label,
            e.message()
        ))
    })
}

/// The value of state atom `a` on `s`
fn eval_state<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    guarded(m, a, || {
        let env = fresh(&a.env);
        match a.kind {
            AtomKind::Pred(e) => match m.eval(e, &env, &Ctx::succ(None, St::Full(s)))? {
                Value::Bool(b) => Ok(b),
                v => Err(Fault::eval(format!("its value is a {}", v.describe()))),
            },
            AtomKind::Enabled { act, sub } => enabled(m, act, sub, &env, s),
            AtomKind::Angle { .. } | AtomKind::Square { .. } => {
                unreachable!("a step atom among the state atoms")
            }
        }
    })
}

/// The value of step atom `a` on the step from `s` to `t`, in TLC's order: `<<A>>_v` compares
/// v first, so a step that leaves it unchanged is false without evaluating A, while `[A]_v`
/// evaluates A first and compares v only where A is false, so an error in A is met on every
/// step
fn eval_step<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value], t: &[Value]) -> R<bool> {
    guarded(m, a, || {
        let env = fresh(&a.env);
        let step = Ctx::succ(Some(s), St::Full(t));
        match a.kind {
            AtomKind::Angle { act, sub } => {
                if same(m, sub, &env, St::Full(s), St::Full(t))? {
                    return Ok(false);
                }
                m.bool(act, &env, &step)
            }
            AtomKind::Square { act, sub } => {
                if m.bool(act, &env, &step)? {
                    return Ok(true);
                }
                same(m, sub, &env, St::Full(s), St::Full(t))
            }
            AtomKind::Pred(_) | AtomKind::Enabled { .. } => {
                unreachable!("a state atom among the step atoms")
            }
        }
    })
}

/// Whether `sub` has one value on `s` and on `t`
fn same<'p>(m: &Machine<'p>, sub: &'p Expr, env: &Env<'p>, s: St<'_>, t: St<'_>) -> R<bool> {
    let a = m.eval(sub, env, &Ctx::succ(None, s))?;
    let b = m.eval(sub, env, &Ctx::succ(None, t))?;
    value::eq(&a, &b, m.budget())
}

/// `ENABLED <<act>>_sub` on `s`, as TLC's `enabled` computes it: each way `act` completes,
/// in TLC's order, whatever it left unassigned, until one changes `sub`. TLC reads `sub` on
/// that partial successor and stops with an error where it reads a variable the action left
/// unassigned (`TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE`), which tier 0 refuses rather than
/// word as TLC does
fn enabled<'p>(
    m: &Machine<'p>,
    act: &'p Expr,
    sub: &'p Expr,
    env: &Env<'p>,
    s: &[Value],
) -> R<bool> {
    let mut found = false;
    witnesses(m, act, env, s, &mut |t| {
        let partial = matches!(t, St::Partial(next) if next.iter().any(Option::is_none));
        match same(m, sub, env, St::Full(s), t) {
            Ok(true) => Ok(true),
            Ok(false) => {
                found = true;
                Ok(false)
            }
            Err(
                Fault::Eval(why)
                | Fault::Sourced(why)
                | Fault::Module(why)
                | Fault::Overflow(why)
                | Fault::Assert(why),
            ) if partial => Err(Fault::unsupported(format!(
                "ENABLED <<A>>_v of a successor A leaves partly unassigned, where reading v fails ({why}), which TLC reports in words the interpreter does not give"
            ))),
            Err(f) => Err(f),
        }
    })?;
    Ok(found)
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
    Rc::new(Frame {
        slots,
        next: fresh(&f.next),
    })
}
