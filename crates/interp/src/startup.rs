//! TLC's startup, owned in one place: the constant definitions and cfg substitutions in
//! SpecProcessor order, the constant checks, the PROPERTIES and their tableau, the action
//! split, the ASSUMEs once the checker exists, and the SYMMETRY's permutations. Every check,
//! simulation and conformance run starts here, so what a later phase reads of startup is what
//! the check itself computed

use std::collections::HashMap;

use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::Expr;
use warpspec_sema::plan::{StartupKind, SubstituteFailure};
use warpspec_tableau::frontend::TableauError;

use crate::check::{Stop, UnderSymmetry, Verdict, permutations, stop};
use crate::error::Fault;
use crate::eval::{Ctx, Machine};
use crate::live::{Plan, PlanError, ResolvedProps, resolve_props};
use crate::load::{CheckKind, ConstantTarget, Program, SpecConstant};
use crate::value::{Atom, Value};

/// Inputs to checker construction after TLC has processed the configuration
pub(crate) struct Prepared<'p> {
    pub init: &'p Expr,
    pub props: ResolvedProps<'p>,
}

/// Configuration and checker construction can stop the interpreter or settle a TLC error
pub(crate) enum StartupFail {
    Stop(Stop),
    SubscriptCycle,
    ActionSplit(String),
    Temporal {
        property: String,
        error: TableauError,
    },
}

impl From<Stop> for StartupFail {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

impl From<PlanError> for StartupFail {
    fn from(error: PlanError) -> Self {
        match error {
            PlanError::Fault(f) => Self::Stop(stop(f)),
            PlanError::Temporal { property, error } => Self::Temporal { property, error },
        }
    }
}

impl StartupFail {
    pub(crate) fn into_verdict(self) -> Result<Verdict, Stop> {
        match self {
            Self::Stop(s) => Err(s),
            Self::ActionSplit(message) => Ok(Verdict::SpecError { message }),
            Self::SubscriptCycle => Ok(Verdict::SpecError {
                message: TableauError::STACK_OVERFLOW.into(),
            }),
            Self::Temporal { property, error } => Ok(Verdict::TemporalError {
                property,
                failure: error,
            }),
        }
    }
}

/// Processes constants and the cfg in SpecProcessor order before any checker exists
pub(crate) fn prepare<'p>(m: &Machine<'p>) -> Result<Prepared<'p>, StartupFail> {
    let prog = m.prog;
    // definitions run in module order so their prints and string ranks precede ASSUME
    let startup = prog.plan.startup.steps.iter().try_for_each(|step| {
        m.startup_at.set(Some(step.at));
        match &step.kind {
            // TLC drops an error computing a definition and keeps no value for it, so each
            // use computes it again and raises the error there
            StartupKind::Define(id, slot) => match m.compute_startup(*id, *slot) {
                Err(f) if f.is_refusal() => Err(stop(f)),
                Ok(()) | Err(_) => Ok(()),
            },
            StartupKind::Substitute {
                constant,
                by,
                op,
                on_failure,
            } => match (
                m.compute_startup(*op, DefinitionSlot::Replacement),
                on_failure,
            ) {
                (Err(f), _) if f.is_refusal() => Err(stop(f)),
                (Ok(()), _) | (Err(_), SubstituteFailure::Dropped) => Ok(()),
                (Err(f), SubstituteFailure::StopsCfg) => Err(Stop::Unsupported(format!(
                    "the cfg substitutes {by}, above constant level, for the constant {constant}, and computing {by} fails, which TLC reports as it reads the cfg: {}",
                    f.message()
                ))),
            },
        }
    });
    m.startup_at.set(None);
    startup?;
    constant_checks(m, prog, CheckKind::Invariant)?;
    for c in &prog.spec_checks {
        let name = match c {
            SpecConstant::False(n) => n,
            SpecConstant::Def(n, op) => match m.constant_value(*op) {
                Ok(Some(Value::Bool(true))) => continue,
                Ok(Some(Value::Bool(false))) => n,
                Ok(Some(v)) => {
                    return Err(Stop::Config(format!(
                        "The operator {n}, which equals {v}, cannot be used as a spec"
                    ))
                    .into());
                }
                Ok(None)
                | Err(
                    Fault::Eval(_)
                    | Fault::Method(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_)
                    | Fault::Module(_)
                    | Fault::Arithmetic(_, _)
                    | Fault::Overflow(_)
                    | Fault::Assert(_),
                ) => {
                    return Err(Stop::Unsupported(format!(
                        "the SPECIFICATION's conjunct {n}, a constant TLC does not read as \
                         TRUE or FALSE"
                    ))
                    .into());
                }
                Err(u) => return Err(stop(u).into()),
            },
            SpecConstant::Equals(n, v) => {
                return Err(Stop::Config(format!(
                    "The operator {n}, which equals {v}, cannot be used as a spec"
                ))
                .into());
            }
            SpecConstant::CannotHandleFormula { spec, loc } => {
                return Err(StartupFail::Temporal {
                    property: spec.clone(),
                    error: TableauError::CannotHandleFormula(loc.clone()),
                });
            }
            SpecConstant::SubscriptCycle => return Err(StartupFail::SubscriptCycle),
        };
        return Err(Stop::Config(format!(
            "The spec is trivially false because {name} is false."
        ))
        .into());
    }
    constant_checks(m, prog, CheckKind::Property)?;
    let props = resolve_props(m)?;
    let init = prog.plan.init.as_ref().ok_or_else(|| {
        Stop::Config("The configuration file did not specify the initial state predicate.".into())
    })?;
    constant_checks(m, prog, CheckKind::Constraint)?;
    constant_checks(m, prog, CheckKind::ActionConstraint)?;
    use crate::action::split::SplitFailure;
    m.next_actions().map_err(|e| match e {
        SplitFailure::Startup(message) => StartupFail::ActionSplit(message),
        SplitFailure::Refused(f) => StartupFail::Stop(stop(f)),
    })?;
    Ok(Prepared { init, props })
}

/// Evaluates ASSUMEs once the checker has finished temporal setup
pub(crate) fn check_assumptions(m: &Machine<'_>) -> Result<Option<String>, Stop> {
    for (at, e) in &m.prog.plan.assumes {
        let message = match m.eval(e, &None, &Ctx::CONSTANT) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) => format!("Assumption {at} is false"),
            Ok(v) => {
                let mut s = String::new();
                v.write_tla(&mut s);
                format!("ASSUME at {at}: its value {s} is not a Boolean")
            }
            Err(
                Fault::Eval(why)
                | Fault::Method(why)
                | Fault::Sourced(why)
                | Fault::Undefined(why)
                | Fault::Module(why)
                | Fault::Arithmetic(_, why)
                | Fault::Overflow(why)
                | Fault::Assert(why),
            ) => {
                format!("ASSUME at {at}: {why}")
            }
            Err(u) => return Err(stop(u)),
        };
        return Ok(Some(message));
    }
    Ok(None)
}

/// Stops as TLC does on a constant INVARIANT, PROPERTY, CONSTRAINT or ACTION_CONSTRAINT of
/// `kind` whose cfg value is not TRUE or whose constant definition computed to anything but
/// TRUE; a definition that failed to compute is checked on each state instead
fn constant_checks(m: &Machine<'_>, prog: &Program, kind: CheckKind) -> Result<(), Stop> {
    for c in prog.constant_checks.iter().filter(|c| c.kind == kind) {
        match &c.target {
            ConstantTarget::Valued(shown) => {
                return Err(Stop::Config(format!(
                    "The {} of {} is equal to {shown}",
                    kind.word(),
                    c.name
                )));
            }
            ConstantTarget::Undefined => {
                return Err(Stop::Config(format!(
                    "the {} {} named in the cfg is not defined in the spec",
                    kind.cfg_word(),
                    c.name
                )));
            }
            ConstantTarget::Op(op) => match m.constant_value(*op) {
                Ok(None | Some(Value::Bool(true))) => {}
                // TLC holds the value it computed in place of the definition and refuses any
                // that is not TRUE, one that is no Boolean too
                Ok(Some(v)) => {
                    let mut shown = String::new();
                    v.write_tla(&mut shown);
                    return Err(Stop::Config(format!(
                        "The {} of {} is equal to {shown}",
                        kind.word(),
                        c.name
                    )));
                }
                Err(
                    Fault::Eval(_)
                    | Fault::Method(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_)
                    | Fault::Module(_)
                    | Fault::Arithmetic(_, _)
                    | Fault::Overflow(_)
                    | Fault::Assert(_),
                ) => {
                    continue;
                }
                Err(u) => return Err(stop(u)),
            },
        }
    }
    Ok(())
}

/// What TLC's startup leaves the search: Init, the PROPERTIES resolved, the liveness plan,
/// the SYMMETRY's permutations and what the report says of the symmetry
pub(crate) struct Started<'p> {
    pub init: &'p Expr,
    pub props: ResolvedProps<'p>,
    pub plan: Option<Plan<'p>>,
    pub under_symmetry: Option<UnderSymmetry>,
    pub perms: Vec<HashMap<Atom, Value>>,
}

/// How TLC's startup ended: ready to search, or with the check settled before any state
pub(crate) enum Begun<'p> {
    Searching(Box<Started<'p>>),
    Settled {
        verdict: Verdict,
        under_symmetry: Option<UnderSymmetry>,
    },
}

/// TLC's startup in its order: the constants and the cfg ([`prepare`]), the checker's
/// tableau, the ASSUMEs once the checker exists, and the SYMMETRY's permutations. Every
/// caller that runs startup runs it here, so a snapshot of it is the check's own
pub(crate) fn run_startup<'a>(m: &Machine<'a>, notes: &mut Vec<String>) -> Result<Begun<'a>, Stop> {
    let prog = m.prog;
    let Prepared { init, props } = match prepare(m) {
        Ok(prepared) => prepared,
        Err(e) => {
            return Ok(Begun::Settled {
                verdict: e.into_verdict()?,
                under_symmetry: None,
            });
        }
    };
    notes.extend(props.notes.iter().cloned());
    // TLC builds the tableau, where it finds a tautology or a failing constant part, before
    // it checks the ASSUMEs
    if prog.continue_search && !props.temporal.is_empty() {
        return Err(Stop::Unsupported(
            "--continue does not check temporal liveness PROPERTIES; rerun with --skip-liveness"
                .into(),
        ));
    }
    // TLC's -continue reports a false [][A]_v on a successor and searches on
    // (`Worker.doNextCheckImplied`), and reports the false invariants it met before a false
    // initial PROPERTY predicate, where this search would stop at the property and drop
    // them, so it refuses any PROPERTY as the compiled engines do rather than answer
    // otherwise than TLC
    if prog.continue_search && !(props.action_props.is_empty() && props.init_props.is_empty()) {
        return Err(Stop::Unsupported(
            "--continue does not check PROPERTIES as TLC's -continue does; rerun with \
             --skip-liveness"
                .into(),
        ));
    }
    let plan = match Plan::new(m, &props.temporal) {
        Ok(p) => p,
        Err(e) => {
            return Ok(Begun::Settled {
                verdict: StartupFail::from(e).into_verdict()?,
                under_symmetry: None,
            });
        }
    };
    let under_symmetry = prog
        .plan
        .symmetry
        .as_ref()
        .and(plan.as_ref())
        .map(|p| UnderSymmetry {
            tableau: p.tableau_props.clone(),
        });
    // once TLC's ModelChecker exists (before ASSUMEs), TLCGet("diameter") starts at 1 and
    // TLCGet("distinct") starts at 0
    m.diameter.set(Some(1));
    m.queue.set(crate::eval::Queue::Running);
    m.distinct.set(Some(0));
    if let Some(message) = check_assumptions(m)? {
        return Ok(Begun::Settled {
            verdict: Verdict::Assumption { message },
            under_symmetry,
        });
    }
    let perms = match &prog.plan.symmetry {
        Some(e) => permutations(m, e).map_err(stop)?,
        None => Vec::new(),
    };
    // under a SYMMETRY without VIEW a cycle of orbits need not be one of any behavior, so
    Ok(Begun::Searching(Box::new(Started {
        init,
        props,
        plan,
        under_symmetry,
        perms,
    })))
}
