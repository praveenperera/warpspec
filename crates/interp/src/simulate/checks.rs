//! The checks of a simulated state or step in TLC's simulator order, and the verdict and trace
//! of the one that failed

use std::iter;

use serde_json::json;

use super::WalkTrace;
use crate::action::Label;
use crate::check::{
    Breach, CheckError, InvariantErrorAt, NextCause, Permutations, PropertyKind, Pruner, Replay,
    Trace, Verdict,
};
use crate::constraints::Asked;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::fingerprint::{normalize, state_error};
use crate::list::List;
use crate::render::show_state;
use crate::startup::{ActionPart, InitialPart, Invariant, Ordinal, ResolvedChecks};
use crate::value::{self, Value};
use warpspec_abi::check_order::{InitChecks, KeepCallStack, SuccChecks};

pub(super) enum SimBreach {
    False,
    Error(CheckError),
}

/// How a `[][A]_v` conjunct failed on a simulated step
pub(super) enum PropBreach {
    False,
    /// Its value is not a Boolean
    NotBoolean(String),
    /// Evaluating it raised this error
    Raised(Fault),
}

/// Why a simulated state's checks stopped the walk
pub(super) enum SimFail<K = ActionPart, P = PropBreach> {
    /// The CONSTRAINT or ACTION_CONSTRAINT raised an error
    Constraint(Pruner, Fault),
    /// This invariant is false or raised an error
    Invariant(Ordinal<Invariant>, SimBreach),
    /// An initial or action property is false or raised an error
    Property(Ordinal<K>, P),
    /// The interpreter cannot decide the check, which stops the simulation
    Fault(Fault),
}

impl<K, P> SimFail<K, P> {
    /// A constraint's error, or the fault that stops the simulation when the interpreter
    /// cannot evaluate it
    pub(super) fn constraint(by: Pruner, f: Fault) -> Self {
        match f {
            f if f.is_refusal() => Self::Fault(f),
            f => Self::Constraint(by, f),
        }
    }
}

/// An initial state's checks, which [`walk_init`] runs in the simulator's order
pub(super) struct SimInit<'a, 'm> {
    pub(super) m: &'a Machine<'m>,
    pub(super) props: &'a ResolvedChecks<'m>,
    pub(super) state: &'a [Value],
}

impl InitChecks for SimInit<'_, '_> {
    type Fail = SimFail<InitialPart, Breach>;

    fn constraint(&mut self) -> Result<bool, Self::Fail> {
        check_constraint(self.m, self.state, 1).map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn seen(&mut self) -> Result<bool, Self::Fail> {
        unreachable!("TLC's simulator puts no state in a fingerprint set")
    }

    fn temporal_init_atoms(&mut self) -> Result<(), Self::Fail> {
        unreachable!("TLC's simulator builds no liveness tableau as it walks")
    }

    fn invariants(&mut self) -> Result<(), Self::Fail> {
        match check_invariants(self.m, self.props, self.state, 1) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Invariant(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }

    fn initial_properties(&mut self) -> Result<(), Self::Fail> {
        match self.m.init_properties(self.props, St::Full(self.state)) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Property(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }
}

/// A successor's checks, which [`walk_successor`] runs in the simulator's order; `level` is
/// the level of the state `cur` the step leaves
pub(super) struct SimStep<'a, 'm> {
    pub(super) m: &'a Machine<'m>,
    pub(super) props: &'a ResolvedChecks<'m>,
    pub(super) cur: &'a [Value],
    pub(super) next: &'a [Value],
    pub(super) level: u64,
}

impl SuccChecks for SimStep<'_, '_> {
    type Fail = SimFail;

    fn constraint(&mut self) -> Result<bool, SimFail> {
        check_constraint(self.m, self.next, self.level + 1)
            .map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn action_constraint(&mut self) -> Result<bool, SimFail> {
        check_action_constraint(self.m, self.cur, self.next, self.level)
            .map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn seen(&mut self) -> Result<bool, SimFail> {
        unreachable!("TLC's simulator puts no state in a fingerprint set")
    }

    fn invariants(&mut self) -> Result<(), SimFail> {
        match check_invariants(self.m, self.props, self.next, self.level + 1) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Invariant(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }

    fn action_properties(&mut self) -> Result<(), SimFail> {
        match check_action_props(self.m, self.props, self.cur, self.next, self.level) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Property(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }
}

/// The verdict and trace of a step whose check `fail` stopped the behavior `path`, the
/// failing successor of action `act` last
pub(super) fn step_failure(
    m: &Machine<'_>,
    props: &ResolvedChecks<'_>,
    act: &crate::action::Act,
    fail: SimFail,
    path: &[(Vec<Value>, Option<Label>)],
) -> R<(Verdict, WalkTrace)> {
    Ok(match fail {
        SimFail::Constraint(by, f) => {
            let cause = match f {
                Fault::Assert(_) => NextCause::ConstraintAssert(by),
                Fault::Module(_) | Fault::Arithmetic(_, _) | Fault::EmptySequence(_) => {
                    NextCause::ConstraintModule(by)
                }
                Fault::Overflow(_) => NextCause::ConstraintOverflow(by),
                _ => NextCause::ConstraintEval(by),
            };
            (
                Verdict::NextError {
                    action: Some(act.name.to_string()),
                    message: CheckError::raised(f.clone())?,
                    cause,
                    keep_call_stack: KeepCallStack::Kept,
                    then_deadlocked: false,
                },
                render_sim_trace(
                    m,
                    path,
                    "next evaluation",
                    Some(&act.name),
                    &format!("Error: Evaluating constraint failed: {}", f.message()),
                )?,
            )
        }
        SimFail::Invariant(k, breach) => {
            let name = props.invariants[k].name.clone();
            match breach {
                SimBreach::False => (
                    Verdict::Violated {
                        invariant: name.clone(),
                    },
                    render_sim_trace(
                        m,
                        path,
                        "invariant",
                        Some(&name),
                        &format!("Error: Invariant {name} is violated."),
                    )?,
                ),
                SimBreach::Error(message) => (
                    Verdict::InvariantError {
                        invariant: name.clone(),
                        message,
                        at: InvariantErrorAt::Successor(Replay::Quiet),
                    },
                    render_sim_trace(
                        m,
                        path,
                        "invariant evaluation error",
                        Some(&name),
                        &format!("Error: Evaluating invariant {name} failed."),
                    )?,
                ),
            }
        }
        SimFail::Property(k, breach) => {
            let name = props.action_props[k].name.clone();
            match breach {
                PropBreach::False => (
                    Verdict::PropertyViolated {
                        kind: PropertyKind::Action,
                        property: name.clone(),
                    },
                    render_sim_trace(
                        m,
                        path,
                        "action",
                        Some(&name),
                        &format!("Error: Action property {name} is violated."),
                    )?,
                ),
                PropBreach::NotBoolean(message) => {
                    action_property_error(m, path, name, CheckError::NonBoolean(message), false)?
                }
                PropBreach::Raised(f) => {
                    let assert = matches!(f, Fault::Assert(_));
                    action_property_error(m, path, name, CheckError::raised(f)?, assert)?
                }
            }
        }
        SimFail::Fault(_) => {
            unreachable!("refusal faults stop before step reporting")
        }
    })
}

/// The error TLC raises building the trace from the last state of `path` to its successor `next`,
/// which replaces the failure of `next`. `SimulationWorker.getTrace` drops stuttering steps, so it
/// compares each state with the one before it, and two values of different kinds do not compare.
/// Where an earlier step raises too, TLC raises again as it reports the first error, its worker
/// ends and TLC waits for it without end, so the failure of `next` stays
pub(super) fn untraceable_step(
    m: &Machine<'_>,
    path: &[(Vec<Value>, Option<Label>)],
    next: &[Value],
) -> R<Option<Fault>> {
    let states = || path.iter().map(|(state, _)| state.as_slice());
    let Some(last) = states().last() else {
        return Ok(None);
    };
    let last = compare_step(m, last, next)?;
    if matches!(last, Compared::Settled) {
        return Ok(None);
    }
    let mut unsettled = false;
    for (before, after) in states().zip(states().skip(1)) {
        match compare_step(m, before, after)? {
            Compared::Settled => {}
            Compared::Unsettled => unsettled = true,
            Compared::Raised(_) => return Ok(None),
        }
    }
    match last {
        Compared::Raised(f) if !unsettled => Ok(Some(f)),
        Compared::Settled | Compared::Raised(_) | Compared::Unsettled => Err(Fault::unsupported(
            "the trace of a simulated failure past a step that changes one variable to another \
             kind of value and another variable too, which TLC prints or fails on by SANY's \
             internal variable order",
        )),
    }
}

/// What TLC finds comparing the two states of a step
enum Compared {
    /// Whether they are equal
    Settled,
    /// Two values that do not compare, with every other variable equal
    Raised(Fault),
    /// Two values that do not compare beside two that differ. The first of them in SANY's
    /// `Hashtable` order of the variables ends the comparison
    Unsettled,
}

fn compare_step(m: &Machine<'_>, before: &[Value], after: &[Value]) -> R<Compared> {
    let (mut raised, mut differs) = (None, false);
    for (after, before) in after.iter().zip(before) {
        match value::eq(after, before, m.budget()) {
            Ok(equal) => differs |= !equal,
            Err(f) if f.is_tlc_error() => raised = raised.or(Some(f)),
            Err(f) => return Err(f),
        }
    }
    Ok(match raised {
        None => Compared::Settled,
        Some(_) if differs => Compared::Unsettled,
        Some(f) => Compared::Raised(f),
    })
}

/// The first error TLC raises fingerprinting the states of a finished behavior, which its
/// liveness check does to each
pub(super) fn unlisted_state(
    m: &Machine<'_>,
    path: &[(Vec<Value>, Option<Label>)],
) -> R<Option<Fault>> {
    for (k, (state, _)) in path.iter().enumerate() {
        let state = List::from(state.as_slice());
        let met = state_error(m, m.prog, &Permutations::default(), &state, k as u64 + 1)?;
        if met.is_some() {
            return Ok(met);
        }
    }
    Ok(None)
}

/// The verdict and trace where TLC raised `f` outside any check, which its worker reports with
/// the behavior `path` it had walked
pub(super) fn untraceable_failure(
    m: &Machine<'_>,
    action: Option<&str>,
    f: Fault,
    path: &[(Vec<Value>, Option<Label>)],
) -> R<(Verdict, WalkTrace)> {
    let heading = format!("Error: {}", f.message());
    let (message, cause) = CheckError::generation(f, false, false)?;
    let verdict = Verdict::NextError {
        action: action.map(str::to_owned),
        message,
        cause,
        keep_call_stack: KeepCallStack::Kept,
        then_deadlocked: false,
    };
    let trace = render_sim_trace(m, path, "next evaluation", action, &heading)?;
    Ok((verdict, trace))
}

/// The verdict and trace of a `[][A]_v` conjunct `name` whose evaluation raised `message`
/// on the last step of `path`
fn action_property_error(
    m: &Machine<'_>,
    path: &[(Vec<Value>, Option<Label>)],
    name: String,
    message: CheckError,
    assert: bool,
) -> R<(Verdict, WalkTrace)> {
    let trace = render_sim_trace(
        m,
        path,
        "action property evaluation",
        Some(&name),
        &format!("Error: Evaluating action property {name} failed."),
    )?;
    Ok((
        Verdict::ActionPropertyError {
            property: name,
            message,
            cause: if assert {
                crate::check::NextCause::Assert
            } else {
                crate::check::NextCause::Eval
            },
            keep_call_stack: warpspec_abi::check_order::KeepCallStack::Kept,
        },
        trace,
    ))
}

/// Whether the CONSTRAINT keeps `next`, read at TLC level `level`
pub(super) fn check_constraint(
    m: &Machine<'_>,
    next: &[Value],
    level: u64,
) -> Result<bool, (Pruner, Fault)> {
    let _level = m.at_level(level);
    for c in m.state_constraints() {
        match m.eval(c, &None, &Ctx::succ(None, St::Full(next))) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(false),
            Ok(v) => {
                return Err((
                    Pruner::Constraint,
                    Fault::eval(format!("CONSTRAINT evaluated to non-Boolean {v}")),
                ));
            }
            Err(f) => return Err((Pruner::Constraint, f)),
        }
    }
    Ok(true)
}

/// Whether the ACTION_CONSTRAINT keeps the step `cur -> next`, read at the level `level` of
/// the state the step leaves
pub(super) fn check_action_constraint(
    m: &Machine<'_>,
    cur: &[Value],
    next: &[Value],
    level: u64,
) -> Result<bool, (Pruner, Fault)> {
    let _level = m.at_level(level);
    let cx = Ctx::succ(Some(cur), St::Full(next));
    for c in m.action_constraints(Asked::All) {
        match m.eval(c, &None, &cx) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(false),
            Ok(v) => {
                return Err((
                    Pruner::ActionConstraint,
                    Fault::eval(format!("ACTION_CONSTRAINT evaluated to non-Boolean {v}")),
                ));
            }
            Err(f) => return Err((Pruner::ActionConstraint, f)),
        }
    }
    Ok(true)
}

fn check_invariants<'a>(
    m: &Machine<'a>,
    props: &ResolvedChecks<'a>,
    state: &[Value],
    level: u64,
) -> Result<Option<(Ordinal<Invariant>, SimBreach)>, Fault> {
    let _level = m.at_level(level);
    for (idx, inv) in props.invariants.ordered() {
        match m.invariant(inv.expr, &inv.env, &Ctx::succ(None, St::Full(state))) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some((idx, SimBreach::False))),
            Ok(v) => {
                return Ok(Some((
                    idx,
                    SimBreach::Error(CheckError::NonBoolean(format!(
                        "Invariant evaluated to non-Boolean {v}"
                    ))),
                )));
            }
            Err(f) if f.is_refusal() => return Err(f),
            Err(f) => return Ok(Some((idx, SimBreach::Error(CheckError::raised(f)?)))),
        }
    }
    Ok(None)
}

fn check_action_props<'a>(
    m: &Machine<'a>,
    props: &ResolvedChecks<'a>,
    cur: &[Value],
    next: &[Value],
    level: u64,
) -> Result<Option<(Ordinal<ActionPart>, PropBreach)>, Fault> {
    let _level = m.at_level(level);
    let cx = Ctx::succ(Some(cur), St::Full(next));
    for (idx, prop) in props.action_props.ordered() {
        match m.eval(prop.expr, &prop.env, &cx) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some((idx, PropBreach::False))),
            Ok(v) => {
                return Ok(Some((
                    idx,
                    PropBreach::NotBoolean(format!("Action property evaluated to non-Boolean {v}")),
                )));
            }
            Err(f) if f.is_refusal() => return Err(f),
            Err(f) => return Ok(Some((idx, PropBreach::Raised(f)))),
        }
    }
    Ok(None)
}

/// Sorts the fields of every record and function in `st`, as the breadth-first search's trace
/// shows them. TLC's simulator normalizes its initial states and, comparing each state with the
/// one before it, the variables it reads until two differ. Where it stops, a value nested in a
/// later variable keeps the order it was built in, which this does not follow. An ALIAS can
/// read that order, so its states keep theirs
fn sort_fields(m: &Machine<'_>, st: &[Value]) -> R<()> {
    st.iter()
        .try_for_each(|v| match normalize(iter::once(v), m.budget()) {
            // the value prints as it was built
            Err(f) if f.is_tlc_error() => Ok(()),
            sorted => sorted,
        })
}

pub(super) fn render_sim_trace(
    m: &Machine<'_>,
    path: &[(Vec<Value>, Option<Label>)],
    kind: &str,
    name: Option<&str>,
    heading: &str,
) -> R<WalkTrace> {
    let mut text = String::from(heading);
    text.push('\n');
    // TLC prints a lone initial state that fails a check as that state alone, but traces a
    // deadlock or an error computing a successor as a behavior, even of one state
    let behavior = path.len() > 1 || matches!(kind, "deadlock" | "next evaluation");
    if behavior {
        text.push_str("Error: The behavior up to this point is:\n");
    }
    let mut steps = Vec::with_capacity(path.len());
    let mut row_ends = Vec::with_capacity(path.len() + 1);
    row_ends.push(text.trim_end().len());
    for (i, (st, label)) in path.iter().enumerate() {
        let action = label.as_ref().map_or("Initial predicate", |l| &*l.name);
        if behavior {
            text.push_str(&format!("State {}: <{action}>\n", i + 1));
        }
        if behavior && m.prog.plan.alias.is_none() {
            sort_fields(m, st)?;
        }
        let (shown, vars, tla) = show_state(m.prog, m.budget(), st.iter().map(Some))?;
        text.push_str(&shown);
        row_ends.push(text.trim_end().len());
        text.push_str("\n\n");
        let mut step = json!({
            "action": action,
            "state": i + 1,
            "tla": tla,
            "vars": vars,
        });
        if let Some(call) = label.as_ref().and_then(Label::call) {
            step["call"] = json!(call);
        }
        steps.push(step);
    }
    let trace = Trace {
        recovery: None,
        held_unshown: None,
        text: text.trim_end().to_string(),
        json: json!({
            "trace": steps,
            "violation": {"kind": kind, "name": name},
        }),
    };
    Ok(WalkTrace { trace, row_ends })
}
