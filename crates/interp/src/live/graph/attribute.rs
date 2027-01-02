//! What a found behavior shows: which properties a lasso violates, the error a predicate
//! raises on a step, and whether a finite behavior is bad already

use super::atoms::{AtomFault, eval_state_raw, state_atom, step_atom};
use crate::check::{CheckRaised, NamingError, Violated};
use crate::error::{Fault, R, TlcError};
use crate::eval::{Env, Machine};
use crate::list::List;
use crate::live::formula::Plan;
use crate::value::Value;
use warpspec_abi::RaisedKind;
use warpspec_sema::hir::Expr;
use warpspec_tableau::product::Literal;
use warpspec_tableau::tlc_schedule::Read;

impl<'p> Plan<'p> {
    /// TLC evaluates each implied temporal again to name the violated properties
    /// on the lasso `path` over `states`, whose cycle starts at `cycle`. None where the
    /// plan keeps no formulas for it
    pub(crate) fn attribute(
        &self,
        m: &Machine<'p>,
        states: &[List<Value>],
        path: &[u32],
        cycle: usize,
    ) -> R<Option<Violated>> {
        let Some(replay) = &self.replay else {
            return Ok(None);
        };
        let mut found = Violated::default();
        for (f, name) in replay.formulas.iter().zip(&replay.names) {
            match on_lasso(m, (states, path, cycle), 0, f, &replay.atoms) {
                Ok(true) => {}
                Ok(false) => {
                    if !found.names.contains(name) {
                        found.names.push(name.clone());
                    }
                }
                Err(Unnamed::Raised(e)) => found.errors.push(e),
                Err(Unnamed::Refused(fault)) => return Err(fault),
            }
        }
        Ok(Some(found))
    }

    /// [`Self::attribute`] where the check named the PROPERTIES without it before: what the
    /// interpreter cannot evaluate there leaves the violation named after its check
    pub(crate) fn attribute_if_known(
        &self,
        m: &Machine<'p>,
        states: &[List<Value>],
        cycle: usize,
    ) -> R<Option<Violated>> {
        let path: Vec<u32> = (0u32..).take(states.len()).collect();
        let _deferred = m.defer_as(crate::eval::Deferral::Liveness);
        match self.attribute(m, states, &path, cycle) {
            Err(Fault::Unsupported(_) | Fault::MaybeEval(_) | Fault::EffectRequired)
                if !m.expired() =>
            {
                Ok(None)
            }
            named => named,
        }
    }

    /// The label and fault of the first state atom that raises on `s`, among those the
    /// tableaux read or among those the checks of an expanded state read
    pub(crate) fn first_raise(
        &self,
        m: &Machine<'p>,
        s: &[Value],
        tableau: bool,
    ) -> Option<(&str, Fault)> {
        enum Halt<'a> {
            Raised(&'a str, Fault),
            Step,
        }
        let read = |k: usize| {
            eval_state_raw(m, &self.state[k], s)
                .map_err(|f| Halt::Raised(self.state[k].label.as_str(), f))
        };
        let schedule = &self.schedule;
        let found = if tableau {
            (self.tableau_atoms.iter()).try_for_each(|&k| read(k).map(drop))
        } else {
            schedule.solutions.iter().try_for_each(|solution| {
                for &check in &solution.action_checks {
                    let checked = schedule.check_action(check, |atom| match atom {
                        Read::State(k) => read(k),
                        Read::Step(_) => Err(Halt::Step),
                    });
                    if let Err(raised @ Halt::Raised(..)) = checked {
                        return Err(raised);
                    }
                }
                (solution.state_checks.iter())
                    .try_for_each(|&k| schedule.check_state(k, read).map(drop))
            })
        };
        match found {
            Err(Halt::Raised(label, fault)) => Some((label, fault)),
            Ok(()) | Err(Halt::Step) => None,
        }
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
                    let value = (self.schedule).check_state(lit.atom() as usize, |k| {
                        eval_state_raw(m, &self.state[k], s)
                    });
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

enum Unnamed {
    Raised(NamingError),
    Refused(Fault),
}

impl Unnamed {
    fn of(fault: AtomFault, non_boolean: NamingError) -> Self {
        let fault = match fault {
            AtomFault::AfterEval(_) => return Self::Raised(non_boolean),
            AtomFault::Raised(f) | AtomFault::Incomparable(f) => f,
        };
        match TlcError::of(&fault) {
            Some(e) => Self::Raised(NamingError::Raised(e)),
            None => Self::Refused(fault),
        }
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
) -> Result<bool, Unnamed> {
    use warpspec_tableau::Tf;
    let (states, path, cycle) = lasso;
    m.budget().tick().map_err(Unnamed::Refused)?;
    let state = |at: usize| &states[path[at] as usize];
    let eval = |x, at| on_lasso(m, lasso, at, x, atoms);
    Ok(match f {
        Tf::Bool(b) => *b,
        // TLC reads each lasso state at its depth, the first at level 1, and a step's
        // next state at the depth of the state it steps to, the cycle's first on closing
        Tf::State(k, positive) => {
            let level = (i + 1) as u64;
            m.with_levels(level, None, || state_atom(m, &atoms.state[*k], state(i)))
                .map_err(|f| Unnamed::of(f, NamingError::NonBooleanState))?
                == *positive
        }
        Tf::Step(k, positive) => {
            let next = if i + 1 == path.len() { cycle } else { i + 1 };
            let levels = ((i + 1) as u64, Some((next + 1) as u64));
            m.with_levels(levels.0, levels.1, || {
                step_atom(m, &atoms.step[*k], state(i), state(next))
            })
            .map_err(|f| Unnamed::of(f, NamingError::NonBooleanAction))?
                == *positive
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
