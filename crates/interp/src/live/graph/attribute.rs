//! What a found behavior shows: which properties a lasso violates, the error a predicate
//! raises on a step, and whether a finite behavior is bad already

use std::collections::BTreeSet;

use super::atoms::{
    AtomFault, On, Raised, Retried, act_value, eval_state_body, eval_state_raw, eval_step_body,
    state_atom, step_atom,
};
use crate::check::CheckRaised;
use crate::error::{Fault, R};
use crate::eval::{Deferral, Env, Machine};
use crate::list::List;
use crate::live::formula::Plan;
use crate::value::Value;
use warpspec_abi::RaisedKind;
use warpspec_sema::hir::Expr;
use warpspec_tableau::product::Literal;

/// The state and step atoms TLC's liveness step read so far
#[derive(Clone, Default)]
struct Read {
    state: BTreeSet<usize>,
    step: BTreeSet<usize>,
}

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
            if CheckRaised::of(fault.fault()).and_then(CheckRaised::claimed) == Some(kind) {
                return Ok(Some(fault));
            }
            if !fault.fault().is_tlc_error() {
                return Err(fault.fault().clone());
            }
        }
        Ok(None)
    }

    /// What TLC's retry of its liveness step on `from` makes of the error `name` raised.
    /// `{} \cup v` gives back the value the state holds, and the retry gives that value a source,
    /// which an error of any later predicate leaves through. Which values two states or two
    /// variables share is not followed, so the check cannot tell where such a source would
    /// change what the retry makes of the error
    pub(crate) fn retried(
        &self,
        m: &Machine<'p>,
        name: &str,
        raised: &Raised,
        from: &[Value],
    ) -> Retried {
        let _deferred = m.defer(Deferral::Liveness);
        let (states, steps) = match &raised.on {
            On::State(s) => (vec![from, s], vec![(from, from), (from, s)]),
            On::Step(s, t) => (vec![from, s, t], vec![(from, from), (s, t)]),
        };
        let earlier = self.earlier(name, &raised.on, from);
        let before = || {
            for a in earlier.state.iter().map(|&k| &self.state[k]) {
                for s in &states {
                    let _ = state_atom(m, a, s);
                }
            }
            for a in earlier.step.iter().map(|&k| &self.step[k]) {
                for (s, t) in &steps {
                    let _ = act_value(m, a, s, t);
                }
            }
        };
        let again = || match &raised.on {
            On::State(s) => {
                for a in self.state.iter().filter(|a| a.label == name) {
                    let _ = state_atom(m, a, s);
                }
            }
            On::Step(s, t) => {
                for a in self.step.iter().filter(|a| a.label == name) {
                    let _ = act_value(m, a, s, t);
                }
            }
        };
        match m.retry_liveness_after(before, again).map(Retried::from) {
            Some(after) if after != raised.retried => Retried::Unknown,
            Some(_) | None => raised.retried,
        }
    }

    /// The other atoms TLC's liveness step on `from` may evaluate before `name` raises on `on`.
    /// It evaluates a state atom of `checkAction` or `checkState` on `from` whatever the others
    /// hold, so one that raises there stops the step where it first comes. Past that, the order
    /// of the successors and short circuits decide, so a whole solution may come first
    fn earlier(&self, name: &str, on: &On, from: &[Value]) -> Read {
        let state = |k: usize| self.state[k].label == name;
        let step = |k: usize| self.step[k].label == name;
        let at_source = matches!(on, On::State(s) if **s == *from);
        let mut read = Read::default();
        let mut raises = None;
        for solution in &self.schedule.solutions {
            let mut holds = false;
            let source = (solution.action_checks.iter().map(|check| check.atoms()))
                .chain(solution.state.iter().map(|&k| (Some(k as usize), None)));
            for (s, t) in source {
                if s.is_some_and(state) {
                    if at_source {
                        return read;
                    }
                    holds = true;
                }
                holds |= t.is_some_and(step);
                read.state.extend(s.filter(|&k| !state(k)));
                read.step.extend(t.filter(|&k| !step(k)));
            }
            for particle in &solution.particles {
                self.schedule
                    .atoms(&particle.lits, &mut |k| match state(k) {
                        true => holds = true,
                        false => {
                            read.state.insert(k);
                        }
                    });
            }
            if holds {
                raises = Some(read.clone());
            }
        }
        raises.unwrap_or(read)
    }

    /// Whether a check has a safety part, which a finite path violates and TLC tests as it
    /// searches, whether it looks for cycles or not
    pub(crate) fn has_safety_part(&self) -> bool {
        let mut solutions = self.schedule.solutions.iter();
        solutions.any(|s| !s.safety_checks.is_empty())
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
