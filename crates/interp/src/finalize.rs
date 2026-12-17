//! What TLC does once its search is done, in its order: the ALIAS on each state of the trace
//! it prints, the ALIAS again on each state of the counterexample a POSTCONDITION reads, and
//! the POSTCONDITIONs. Each evaluation runs in the [`Context`] its phase owns here, so the
//! run-state operators read that phase's frame and refuse where it gives them nothing
//!
//! The display rows come from inside trace recovery: TLC shows each state as its walk
//! recovers it, so the registers a display reads are the walk's at that state
//! (`Worker`/`ModelChecker` trace printing over `Tool.evalAlias`). The witness pass follows
//! the walk of the counterexample (`Worker`'s `checkPostConditionWithCounterExample` over its
//! `getTraceInfo`), with the registers that walk left

use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::{self, CheckEnd, CheckMode};
use warpspec_sema::hir::OpId;

use crate::check::{Raised, Stats, Stop, Verdict, stop};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::execution::{Context, Counterexample, Final, Frame, Totals};
use crate::list::List;
use crate::render::{ShownState, show_record};
use crate::value::{Atom, Value};

/// One state of a printed trace as TLC shows it under the ALIAS
#[derive(Clone, Debug, PartialEq)]
pub struct DisplayRow {
    /// The ALIAS's record, printed in place of the state
    pub shown: ShownState,
    /// How many of the run's prints precede this state's: TLC prints a state as soon as its
    /// ALIAS is evaluated, after whatever the walk and the ALIAS printed
    pub prints_before: usize,
}

/// The states of the trace a search printed, as the finalizers read them
#[derive(Clone, Debug)]
pub(crate) enum Behavior {
    /// A failure on an initial state, which TLC's counterexample holds as the raw state
    /// (`ModelChecker.doInit`'s `new CounterExample(errState)`)
    Initial(List<Value>),
    /// A finite behavior from an initial state, each state complete
    Finite(Vec<List<Value>>),
    /// A temporal property's lasso, whose last state's successor is the state at `back_to`
    Lasso {
        states: Vec<List<Value>>,
        back_to: usize,
    },
    /// A behavior whose last state has a variable unassigned
    Partial,
}

/// The ALIAS shown on each state of a printed trace, as TLC's walk over it reaches the state
pub(crate) struct Display<'s> {
    op: OpId,
    states: &'s [List<Value>],
    back_to: Option<usize>,
    rows: Vec<DisplayRow>,
}

impl<'s> Display<'s> {
    /// A display of `states` under the ALIAS `op`, none shown yet; `back_to` is the state a
    /// lasso's last state steps to
    pub(crate) fn new(op: OpId, states: &'s [List<Value>], back_to: Option<usize>) -> Self {
        Display {
            op,
            states,
            back_to,
            rows: Vec::with_capacity(states.len()),
        }
    }

    /// Shows every state up to the `k`th, once TLC's walk recovered it
    pub(crate) fn reached(&mut self, m: &Machine<'_>, k: usize) -> R<()> {
        while self.rows.len() <= k && self.rows.len() < self.states.len() {
            let i = self.rows.len();
            let frame = frame(m, self.states, i, self.back_to)?;
            let value = alias_on(
                m,
                self.op,
                Context::DisplayAlias(frame),
                self.states,
                i,
                self.back_to,
            )?;
            let shown = show_record(m.prog, &fields(value)?)?;
            self.rows.push(DisplayRow {
                shown,
                prints_before: m.prints.borrow().len(),
            });
        }
        Ok(())
    }

    /// Every state shown, those the walk did not reach with the registers as they are
    pub(crate) fn finish(mut self, m: &Machine<'_>) -> R<Vec<DisplayRow>> {
        if let Some(last) = self.states.len().checked_sub(1) {
            self.reached(m, last)?;
        }
        Ok(self.rows)
    }
}

/// The state TLC pairs the `k`th state of `states` with: the next, or at the end the state
/// a lasso goes back to, or the last state itself
fn successor_of(states: &[List<Value>], k: usize, back_to: Option<usize>) -> usize {
    if k + 1 < states.len() {
        k + 1
    } else {
        back_to.unwrap_or(k)
    }
}

/// The frame of the `k`th state of `states`: the trace's records up to it and its levels
fn frame(m: &Machine<'_>, states: &[List<Value>], k: usize, back_to: Option<usize>) -> R<Frame> {
    let prefix = states[..=k]
        .iter()
        .map(|s| m.state_record(s))
        .collect::<R<Vec<_>>>()?;
    let successor = successor_of(states, k, back_to);
    Ok(Frame {
        prefix,
        level: k as u64 + 1,
        successor_level: successor as u64 + 1,
    })
}

/// The ALIAS `op` on the `k`th state of `states` in `context`. An error TLC would show in
/// the state's `_ALIASEvalError` field is refused rather than shown
fn alias_on(
    m: &Machine<'_>,
    op: OpId,
    context: Context,
    states: &[List<Value>],
    k: usize,
    back_to: Option<usize>,
) -> R<Value> {
    let successor = successor_of(states, k, back_to);
    let cx = Ctx {
        cur: St::Full(&states[k]),
        next: St::Full(&states[successor]),
        primed: false,
        enabled: false,
    };
    match m.in_context(context, || m.call_global(op, &[], &None, &cx)) {
        Ok(v) => Ok(v),
        Err(f) if f.is_refusal() => Err(f),
        Err(f) => Err(Fault::unsupported(format!(
            "an ALIAS that fails on a trace state, which TLC shows in its _ALIASEvalError \
             field: {}",
            f.message()
        ))),
    }
}

/// The fields of the record an ALIAS gave; TLC shows any other value as the state itself
/// (`IValue.toState` gives none), which is refused rather than guessed
fn fields(v: Value) -> R<Vec<(Atom, Value)>> {
    match v {
        Value::Rec(items, _) => Ok(items.iter().cloned().collect()),
        _ => Err(Fault::unsupported("an ALIAS whose value is not a record")),
    }
}

/// How one POSTCONDITION ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PostconditionOutcome {
    /// It held
    Held { name: String },
    /// It was false: TLC's `Postcondition P ... is false.`
    False { name: String },
    /// Evaluating it raised an error TLC raises too: TLC's `Evaluating postcondition P ...
    /// failed.`, then the message
    Failed {
        name: String,
        message: String,
        raised: RaisedKind,
    },
    /// Startup kept its definition as a value, which TLC refuses: `The post condition P
    /// cannot be a constant.`
    Constant { name: String },
}

/// Whether and how TLC ran the POSTCONDITIONs
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Postconditions {
    /// The cfg names none
    None,
    /// TLC does not run them after a check that ended so
    NotRun,
    /// Those TLC evaluated, in the cfg's order, up to the first that did not hold
    Ran(Vec<PostconditionOutcome>),
}

/// What TLC's finalizers did once the search was done
#[derive(Clone, Debug, PartialEq)]
pub struct Finalized {
    /// The ALIAS on each state of the printed trace; none without an ALIAS or a trace
    pub alias: Option<Vec<DisplayRow>>,
    pub postconditions: Postconditions,
}

/// How the interpreter's search ended, as the finalizer rule reads it
fn check_end(verdict: &Verdict) -> CheckEnd {
    match verdict {
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. } => CheckEnd::Answered,
        Verdict::LivenessViolated { .. } => CheckEnd::LivenessViolated,
        Verdict::InitError {
            at: crate::check::InitStep::Incomplete,
            ..
        } => CheckEnd::InitIncomplete,
        Verdict::NextError {
            cause,
            then_deadlocked,
            ..
        } => CheckEnd::Raised {
            before_deadlock: cause.raised_before_deadlock(),
            then_deadlocked: *then_deadlocked,
        },
        Verdict::InvariantError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::InitError { .. }
        | Verdict::Assumption { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => CheckEnd::Raised {
            before_deadlock: false,
            then_deadlocked: false,
        },
        // a continued search is refused before it finalizes
        Verdict::Continued(_) => CheckEnd::Unanswered,
    }
}

/// The finalizers on `m` once its breadth-first search ended with `verdict` and `stats`,
/// printing `behavior` with `display`, the ALIAS rows recovery showed
pub(crate) fn finalize(
    m: &Machine<'_>,
    verdict: &Verdict,
    stats: &Stats,
    behavior: Option<&Behavior>,
    display: Option<Vec<DisplayRow>>,
) -> Result<Finalized, Stop> {
    let prog = m.prog;
    let alias = match (&prog.plan.alias, behavior) {
        (None, _) | (Some(_), None) => None,
        (Some(cfg), Some(behavior)) => {
            let op = cfg.op.ok_or_else(|| {
                Stop::Unsupported(format!(
                    "an ALIAS {} that names no parameterless definition",
                    cfg.name
                ))
            })?;
            Some(match (display, behavior) {
                (Some(rows), _) => rows,
                // the liveness checker prints its lasso once the search is done
                (None, Behavior::Lasso { states, back_to }) => {
                    Display::new(op, states, Some(*back_to))
                        .finish(m)
                        .map_err(stop)?
                }
                (None, Behavior::Initial(_) | Behavior::Finite(_) | Behavior::Partial) => {
                    return Err(Stop::Unsupported(
                        "a trace TLC shows under the ALIAS that recovery did not show".into(),
                    ));
                }
            })
        }
    };
    let postconditions = if prog.plan.postconditions.is_empty() {
        Postconditions::None
    } else if !check_order::finalizers_follow(CheckMode::Bfs, check_end(verdict)) {
        Postconditions::NotRun
    } else {
        let counterexample = match (behavior, verdict) {
            (None, Verdict::Passed) => Counterexample::Empty,
            (None, _) => {
                return Err(Stop::Unsupported(
                    "POSTCONDITIONs after a failure that printed no trace".into(),
                ));
            }
            (Some(b), _) => witness(m, b).map_err(stop)?,
        };
        let totals = Totals {
            generated: stats.generated,
            distinct: stats.distinct,
            queue: stats.queue,
            diameter: stats.depth,
        };
        Postconditions::Ran(postconditions(
            m,
            &Final {
                counterexample,
                totals,
            },
        )?)
    };
    Ok(Finalized {
        alias,
        postconditions,
    })
}

/// The counterexample TLC's worker builds for the POSTCONDITIONs: the ALIAS on each state of
/// its walk's trace, with the registers that walk left, or the raw state of an initial one
fn witness(m: &Machine<'_>, behavior: &Behavior) -> R<Counterexample> {
    let states = match behavior {
        Behavior::Initial(s) => return Ok(Counterexample::States(vec![m.state_record(s)?])),
        Behavior::Finite(states) => states,
        Behavior::Lasso { .. } => {
            return Err(Fault::unsupported(
                "POSTCONDITIONs over a temporal property's lasso",
            ));
        }
        Behavior::Partial => {
            return Err(Fault::unsupported(
                "POSTCONDITIONs over a trace whose last state is incomplete",
            ));
        }
    };
    if states.len() == 1 {
        return Err(Fault::unsupported(
            "a POSTCONDITION's counterexample of one state that no initial check failed",
        ));
    }
    let Some(op) = m.prog.plan.alias.as_ref().map(|a| a.op) else {
        return Ok(Counterexample::States(
            states.iter().map(|s| m.state_record(s)).collect::<R<_>>()?,
        ));
    };
    let op =
        op.ok_or_else(|| Fault::unsupported("an ALIAS that names no parameterless definition"))?;
    let mut out = Vec::with_capacity(states.len());
    for k in 0..states.len() {
        let frame = frame(m, states, k, None)?;
        out.push(alias_on(
            m,
            op,
            Context::WitnessAlias(frame),
            states,
            k,
            None,
        )?);
    }
    Ok(Counterexample::States(out))
}

/// TLC's `Tool.checkPostCondition`: each POSTCONDITION in the cfg's order, on no state, up
/// to the first that does not hold
fn postconditions(m: &Machine<'_>, last: &Final) -> Result<Vec<PostconditionOutcome>, Stop> {
    let prog = m.prog;
    let mut ops = Vec::with_capacity(prog.plan.postconditions.len());
    for cfg in &prog.plan.postconditions {
        let op = cfg.op.ok_or_else(|| {
            Stop::Unsupported(format!(
                "a POSTCONDITION {} that names no parameterless definition",
                cfg.name
            ))
        })?;
        ops.push((cfg.name.clone(), op));
    }
    // TLC refuses a definition startup replaced by its value as it collects them (one that
    // failed to fold stays a definition); where that
    // comes after another POSTCONDITION, whether TLC evaluates that one first is unconfirmed
    let constant = |op: OpId| m.kept(op);
    if let Some(at) = ops.iter().position(|(_, op)| constant(*op)) {
        if at > 0 {
            return Err(Stop::Unsupported(
                "a constant POSTCONDITION after another one".into(),
            ));
        }
        return Ok(vec![PostconditionOutcome::Constant {
            name: ops[at].0.clone(),
        }]);
    }
    let mut out = Vec::with_capacity(ops.len());
    for (name, op) in ops {
        let context = Context::Postcondition(last.clone());
        let r = m.in_context(context, || m.call_global(op, &[], &None, &Ctx::CONSTANT));
        match r {
            Ok(Value::Bool(true)) => out.push(PostconditionOutcome::Held { name }),
            Ok(Value::Bool(false)) => {
                out.push(PostconditionOutcome::False { name });
                break;
            }
            Ok(_) => {
                return Err(Stop::Unsupported(format!(
                    "a POSTCONDITION {name} whose value is not a Boolean"
                )));
            }
            Err(f) if f.is_refusal() => return Err(stop(f)),
            Err(f) => {
                let raised = Raised::of(&f)
                    .and_then(Raised::kind)
                    .ok_or_else(|| stop(f.clone()))?;
                out.push(PostconditionOutcome::Failed {
                    name,
                    message: f.message().to_string(),
                    raised,
                });
                break;
            }
        }
    }
    Ok(out)
}
