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

use std::rc::Rc;

use crate::action::{Label, witnesses};
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Deferral, Effects, Env, Frame, Machine, Memo, St};
use crate::ir::Expr;
use crate::list::List;
use crate::value::{self, Value};

use super::formula::{Atom, AtomKind, Plan};

/// The graph as far as the search has gone, and the checks it is for
pub(crate) struct Recorder<'p> {
    pub plan: Plan<'p>,
    pub states: Vec<List<Value>>,
    /// The initial states, in the order the search kept them
    pub init: Vec<u32>,
    /// Each state's atom bits, `sw` words a state
    pub sbits: Vec<u64>,
    pub sw: usize,
    /// State `s`'s edges are `dst[off[s]..off[s + 1]]`, each with `ew` words of step atom bits
    /// and the action of the first step Next generated along it
    pub off: Vec<usize>,
    pub dst: Vec<u32>,
    pub ebits: Vec<u64>,
    pub ew: usize,
    pub labels: Vec<Option<Label>>,
    /// The successors of the state being expanded so far, with their actions
    pending: Vec<(u32, Option<Label>)>,
}

impl<'p> Recorder<'p> {
    pub fn new(plan: Plan<'p>) -> Self {
        let sw = plan.state.len().div_ceil(64).max(1);
        let ew = plan.step.len().div_ceil(64).max(1);
        Recorder {
            plan,
            states: Vec::new(),
            init: Vec::new(),
            sbits: Vec::new(),
            sw,
            off: vec![0],
            dst: Vec::new(),
            ebits: Vec::new(),
            ew,
            labels: Vec::new(),
            pending: Vec::new(),
        }
    }

    /// Admits against the memory gate the growth of each table about to take `n` more
    /// entries, as the search admits its own tables' growth
    fn room(&self, m: &Machine<'p>, states: usize, edges: usize) -> R<()> {
        fn grows<T>(v: &Vec<T>, n: usize) -> u64 {
            if v.len() + n <= v.capacity() {
                return 0;
            }
            (v.capacity().max(v.len() + n).max(4) * 2 * size_of::<T>()) as u64
        }
        let growth = grows(&self.states, states)
            + grows(&self.sbits, states * self.sw)
            + grows(&self.off, states)
            + grows(&self.dst, edges)
            + grows(&self.ebits, edges * self.ew)
            + grows(&self.labels, edges);
        if growth == 0 {
            return Ok(());
        }
        let kept = self.states.len();
        m.memory
            .admit(growth, || format!("the liveness graph of {kept} states"))
    }

    /// Records state `id`, the search's newest, and evaluates its atoms
    pub fn state(&mut self, m: &Machine<'p>, id: u32, t: &List<Value>, initial: bool) -> R<()> {
        debug_assert_eq!(id as usize, self.states.len());
        self.room(m, 1, 0)?;
        self.states.push(t.clone());
        if initial {
            self.init.push(id);
        }
        let at = self.sbits.len();
        self.sbits.resize(at + self.sw, 0);
        for &k in &self.plan.used_state {
            if eval_state(m, &self.plan.state[k], t)? {
                self.sbits[at + k / 64] |= 1 << (k % 64);
            }
        }
        Ok(())
    }

    /// Records the step Next generated from state `from` to kept state `to`, through the
    /// action `label`
    pub fn edge(&mut self, from: u32, to: u32, label: Label) {
        debug_assert_eq!(from as usize + 1, self.off.len());
        self.pending.push((to, Some(label)));
    }

    /// Ends the expansion of state `from`, whose successors are all generated: its edges, the
    /// stuttering step among them, with their step atoms evaluated
    pub fn expanded(&mut self, m: &Machine<'p>, from: u32) -> R<()> {
        debug_assert_eq!(from as usize + 1, self.off.len());
        let mut out = std::mem::take(&mut self.pending);
        // a step reached through several actions is one edge, named by the first; the
        // stuttering step is named by none, unless an action leaves the state as it was
        out.push((from, None));
        out.sort_by_key(|&(t, _)| t);
        out.dedup_by_key(|&mut (t, _)| t);
        self.room(m, 1, out.len())?;
        let s = self.states[from as usize].clone();
        for (t, label) in out {
            let at = self.ebits.len();
            self.ebits.resize(at + self.ew, 0);
            let tv = self.states[t as usize].clone();
            for &k in &self.plan.used_step {
                if eval_step(m, &self.plan.step[k], &s, &tv)? {
                    self.ebits[at + k / 64] |= 1 << (k % 64);
                }
            }
            self.dst.push(t);
            self.labels.push(label);
        }
        self.off.push(self.dst.len());
        Ok(())
    }

    pub fn state_bit(&self, s: u32, atom: usize) -> bool {
        self.sbits[s as usize * self.sw + atom / 64] >> (atom % 64) & 1 != 0
    }

    pub fn step_bit(&self, e: usize, atom: usize) -> bool {
        self.ebits[e * self.ew + atom / 64] >> (atom % 64) & 1 != 0
    }

    /// State `s`'s edges, as indices into `dst`
    pub fn edges(&self, s: u32) -> std::ops::Range<usize> {
        self.off[s as usize]..self.off[s as usize + 1]
    }

    /// The edge from `s` to `t`
    pub fn edge_between(&self, s: u32, t: u32) -> Option<usize> {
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
                "ENABLED <<A>>_v of a successor A leaves partly unassigned, where reading v fails ({why}), which TLC reports in words tier 0 does not give"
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
