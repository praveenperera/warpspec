//! What a found behavior shows: which properties a lasso violates, the error a predicate
//! raises on a step, and whether a finite behavior is bad already

use super::atoms::{
    AtomFault, eval_state_body, eval_state_raw, eval_step_body, state_atom, step_atom,
};
use crate::check::{CheckRaised, ViolatedProperties};
use crate::error::{Fault, R};
use crate::eval::{Env, Machine};
use crate::list::List;
use crate::live::formula::Plan;
use crate::value::Value;
use warpspec_abi::RaisedKind;
use warpspec_sema::hir::Expr;
use warpspec_tableau::product::Literal;

impl<'p> Plan<'p> {
    /// The properties the lasso `path` over `states` violates, whose cycle starts at `cycle`:
    /// those TLC finds false when it evaluates each implied temporal again on it. `found` is
    /// the one whose check found the lasso, named alone where the plan keeps no formulas
    pub(crate) fn violated(
        &self,
        m: &Machine<'p>,
        found: &str,
        (states, path, cycle): (&[List<Value>], &[u32], usize),
    ) -> R<ViolatedProperties> {
        let Some(replay) = &self.replay else {
            return Ok(ViolatedProperties::new(None, found));
        };
        let mut names = Vec::new();
        for (property, f) in &replay.formulas {
            // TLC emits a separate diagnostic on a failed attribution. Do not
            // publish a lasso without that diagnostic
            let holds =
                on_lasso(m, (states, path, cycle), 0, f, &replay.atoms).map_err(|fault| {
                    if fault.is_tlc_error() {
                        Fault::unsupported(format!(
                            "attributing a temporal violation raised {fault}"
                        ))
                    } else {
                        fault
                    }
                })?;
            if !holds {
                names.push(property.clone());
            }
        }
        Ok(ViolatedProperties::new(names, found))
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
