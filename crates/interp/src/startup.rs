//! TLC's startup, owned in one place: the constant definitions and cfg substitutions in
//! SpecProcessor order, the constant checks, the PROPERTIES and their tableau, the action
//! split, the SYMMETRY's permutations and then the ASSUMEs. Every check,
//! simulation and conformance run starts here, so what a later phase reads of startup is what
//! the check itself computed

use std::collections::HashMap;
use std::ops::Range;
use std::sync::{Arc, LazyLock};

use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, LetGroup};
use warpspec_sema::level::Level;
use warpspec_sema::plan::{
    BehaviorSelection, ConfigError, ConfigFault, ConfigReference, DefinitionRefusal, Destination,
    GeneratedModule, StartupError, StartupStep, SubstituteFailure,
};
use warpspec_sema::startup::{
    ActionArgs, ActionCheck, ActiveCheck, ActiveChecks, CapturedBinding, CapturedScope,
    CheckSource, Compound, DeferredBinding, Fairness, StartupAction, TemporalAtom, TemporalCheck,
    TemporalFormula, TemporalNode, TemporalPlan, TemporalReplay, TemporalSchedule,
    TemporalSolution, TemporalTest,
};
use warpspec_tableau::Tf;
use warpspec_tableau::frontend::{self, AtomKind, TableauError};
use warpspec_tableau::tlc_schedule;
use warpspec_value::canon::{AdmissionError, CanonValue, Decline};
use warpspec_value::error::TlcException;

use crate::action::LabelArgs;
use crate::check::PrintPhase;
use crate::check::{
    CheckError, Permutations, SpecError, Stop, UnderSymmetry, Verdict, permutations, stop,
};
use crate::constraints::ActiveConstraints;
use crate::error::Fault;
use crate::eval::{Binding, Ctx, Deferral, Env, Machine, Queue, RootEntry, Stage};
use crate::live::{Plan, PlanError, ResolvedProps};
use crate::load::{FrozenProgram, PropPart, SpecConstant};
use crate::par::encode_value;
use crate::snapshot::CompileDecline;
use crate::value::Value;

/// Inputs to checker construction after TLC has processed the configuration
pub(crate) struct Prepared<'p> {
    pub init: Option<&'p Expr>,
    pub perms: Permutations,
    pub props: ResolvedProps<'p>,
}

/// Configuration and checker construction can stop the interpreter or settle a TLC error
pub(crate) enum StartupFail {
    Stop(Stop),
    SubscriptCycle,
    /// A TLC error outside any search
    SpecError(String),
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
            PlanError::Tautology => Self::Stop(Stop::Tautology),
            PlanError::Temporal { property, error } => Self::Temporal { property, error },
        }
    }
}

impl StartupFail {
    pub(crate) fn into_verdict(self) -> Result<Verdict, Stop> {
        match self {
            Self::Stop(s) => Err(s),
            Self::SpecError(message) => Ok(Verdict::SpecError { message }),
            Self::SubscriptCycle => Err(Stop::Unsupported(
                "cyclic action subscript in the specification".into(),
            )),
            Self::Temporal { property, error } => Ok(Verdict::TemporalError {
                property,
                failure: error,
            }),
        }
    }
}

/// Read a root-table entry, never a declaration memo or an estimate of what might fold
pub(crate) fn predicate(m: &Machine<'_>, r: &ConfigReference, field: &str) -> Result<bool, Stop> {
    let shown = match m.root_entry(r.op) {
        RootEntry::Definition => return Ok(true),
        RootEntry::Value(Value::Bool(true)) => return Ok(false),
        RootEntry::Value(v) => {
            let mut shown = String::new();
            v.write_tla(&mut shown);
            shown
        }
        RootEntry::Function => "a function".to_owned(),
        RootEntry::Withheld => return Err(withheld(r)),
    };
    Err(Stop::ConstantCheck {
        message: format!("The {field} of {} is equal to {shown}", r.name),
    })
}

/// Startup runs on the machine that computed the root table, so it is given every entry
fn withheld(r: &ConfigReference) -> Stop {
    stop(Fault::Internal(format!(
        "startup read {} on a search worker",
        r.name
    )))
}

fn record_once(names: &mut Vec<String>, name: &String) {
    if !names.contains(name) {
        names.push(name.clone());
    }
}

fn require_definition(m: &Machine<'_>, r: &ConfigReference, field: &str) -> Result<(), Stop> {
    if m.root_written(r.op) {
        return Err(Stop::Config(ConfigError::new(
            ConfigFault::IsConstant,
            format!("The {field} {} cannot be a constant.", r.name),
        )));
    }
    Ok(())
}

/// The failure a loading error schedules at its place in startup
fn scheduled(e: &StartupError) -> StartupFail {
    let stop = match e {
        StartupError::Config(s) => Stop::Config(s.clone()),
        StartupError::ConstantCheck(message) => Stop::ConstantCheck {
            message: message.clone(),
        },
        StartupError::GeneratedModule(s) => Stop::Spec(SpecError::Generated(s.clone())),
        StartupError::Raised(message) => return StartupFail::SpecError(message.clone()),
        StartupError::Unsupported(s) => Stop::Unsupported(s.clone()),
    };
    StartupFail::Stop(stop)
}

#[derive(Clone, Copy)]
pub(crate) enum StartupSite {
    Substitution(usize),
    Definition(usize),
}

impl StartupSite {
    pub(crate) fn position(self) -> usize {
        match self {
            Self::Substitution(at) | Self::Definition(at) => at,
        }
    }
}

/// Execute the ordered program once, before any checker exists. It leaves the actions and the
/// active constraints on the machine, where every enumeration reads them
pub(crate) fn prepare<'p>(m: &Machine<'p>) -> Result<Prepared<'p>, StartupFail> {
    let prog = m.prog;
    let mut props = ResolvedProps::default();
    let mut invariants = prog.plan.invariants.iter();
    let mut perms = Permutations::default();
    let (mut state, mut action) = (Vec::new(), Vec::new());
    for step in &prog.plan.startup.steps {
        match step {
            StartupStep::Substitute(c) => {
                m.startup.at.set(Some(StartupSite::Substitution(c.at)));
                let result =
                    m.compute_startup(c.op, DefinitionSlot::Replacement, Destination::Declaration);
                m.startup.at.set(None);
                match (result, c.on_failure) {
                    (Err(f), _) if f.is_refusal() => return Err(stop(f).into()),
                    (Ok(()), _) | (Err(_), SubstituteFailure::Dropped) => {}
                    (Err(f), SubstituteFailure::StopsCfg) => {
                        // SpecProcessor omits the detail for an EvalException
                        let mut message = format!(
                            "The configuration file substitutes constant {} with non-constant {}",
                            c.constant, c.by
                        );
                        if f.class().tlc_exception() != Some(TlcException::Eval) {
                            message.push_str(" - specifically: ");
                            message.push_str(f.message());
                        }
                        return Err(Stop::Config(ConfigError::new(
                            ConfigFault::NonConstantReplacement,
                            message,
                        ))
                        .into());
                    }
                }
            }
            StartupStep::Define(d, on_refusal) => {
                m.startup.at.set(Some(StartupSite::Definition(d.at)));
                let result = m.compute_startup(d.op, d.slot, d.destination);
                m.startup.at.set(None);
                if let Err(f) = result
                    && f.is_refusal()
                    && *on_refusal == DefinitionRefusal::Stops
                {
                    return Err(stop(f).into());
                }
            }
            StartupStep::Invariant(r) => {
                let (name, expr) = invariants.next().expect("one expression per invariant");
                if predicate(m, r, "invariant")? {
                    if r.level > Level::State {
                        return Err(Stop::InvariantLevel {
                            name: r.name.clone(),
                            message: format!(
                                "The invariant {} is not a state predicate (one with no primes \
                                 or temporal operators).",
                                r.name
                            ),
                        }
                        .into());
                    }
                    props.invariant(name, expr);
                } else {
                    record_once(
                        &mut m.output.messages.borrow_mut().constant_invariants,
                        &r.name,
                    );
                }
            }
            StartupStep::ConstantInvariant(name) => {
                record_once(
                    &mut m.output.messages.borrow_mut().constant_invariants,
                    name,
                );
            }
            StartupStep::Behavior(selection) => match selection {
                BehaviorSelection::Specification(r) => {
                    let value = match m.root_entry(r.op) {
                        RootEntry::Definition => None,
                        RootEntry::Value(v) => Some(v.to_string()),
                        RootEntry::Function => Some("a function".to_owned()),
                        RootEntry::Withheld => return Err(withheld(r).into()),
                    };
                    if let Some(value) = value {
                        return Err(Stop::Config(ConfigError::new(
                            ConfigFault::HasValue,
                            format!("The value of {} is equal to {value}", r.name),
                        ))
                        .into());
                    }
                    specification(m)?;
                }
                BehaviorSelection::Init(r) => require_definition(m, r, "initial predicate")?,
                BehaviorSelection::Next(r) => require_definition(m, r, "next state action")?,
                BehaviorSelection::Absent => {}
            },
            StartupStep::Property(r, range) => {
                if predicate(m, r, "property")? {
                    if r.level == Level::State {
                        record_once(
                            &mut m.output.messages.borrow_mut().state_properties,
                            &r.name,
                        );
                    }
                    props.property(m, range.clone())?;
                }
            }
            StartupStep::RequireBehavior => {
                let needs_next = !(props.invariants.is_empty()
                    && props.action_props.is_empty()
                    && props.temporal.is_empty());
                if prog.plan.init.is_none()
                    && (needs_next || !props.init_props.is_empty() || !prog.hir.vars.is_empty())
                {
                    return Err(Stop::Config(ConfigError::new(
                        ConfigFault::MissingInit,
                        "The configuration file did not specify the initial state predicate.",
                    ))
                    .into());
                }
                if prog.plan.next.is_none() && needs_next {
                    return Err(Stop::MissingNext.into());
                }
            }
            StartupStep::Constraint(r, kept) => {
                if predicate(m, r, "constraint")? {
                    state.push(*kept.as_ref().map_err(scheduled)?);
                }
            }
            StartupStep::ActionConstraint(r, kept) => {
                if predicate(m, r, "action constraint")? {
                    action.push(*kept.as_ref().map_err(scheduled)?);
                }
            }
            // these two fields use TLC's saved pre-fold table
            StartupStep::Reward(_) => {}
            StartupStep::Periodic(r) => {
                return Err(Stop::Unsupported(format!("_PERIODIC {}", r.name)).into());
            }
            StartupStep::ValidatePossible(names) => {
                for r in names {
                    require_definition(m, r, "possible")?;
                }
            }
            StartupStep::InstallPossible(GeneratedModule::Refused(why)) => {
                return Err(Stop::Unsupported(why.to_string()).into());
            }
            StartupStep::InstallPossible(GeneratedModule::Installed) => {}
            StartupStep::View(r) => require_definition(m, r, "view function")?,
            StartupStep::Symmetry(r) => {
                // TLC evaluates the original expression even if startup already stored its value
                perms = permutations(m, &prog.hir.ops[r.op]).map_err(stop)?;
            }
            StartupStep::Fail(e) => return Err(scheduled(e)),
        }
    }
    m.activate_constraints(Arc::new(ActiveConstraints::new(
        prog.hir.ops.defs(),
        &prog.written_constraints,
        state,
        action,
    )));
    split_actions(m)?;
    configure(prog);
    Ok(Prepared {
        init: prog.plan.init.as_ref(),
        props,
        perms,
    })
}

/// Makes the string TLC's checker holds its mode in as it is constructed, before the first
/// `ASSUME`, where the spec can read it (`AbstractChecker.createConfig`): the order TLC made its
/// strings in is the order it sorts them in
fn configure(prog: &crate::load::Program) {
    if !prog.simulate_mode {
        prog.interner.atom("bfs");
    }
}

/// Splits Next into TLC's actions, and checks that TLC finds the ones the loader split a call of
/// the SPECIFICATION's into
fn split_actions(m: &Machine<'_>) -> Result<(), StartupFail> {
    use crate::action::split::SplitFailure;
    let failed = match m.next_actions() {
        Ok(_) => None,
        Err(SplitFailure::Startup(message)) => Some(message),
        Err(SplitFailure::Refused(f)) => return Err(stop(f).into()),
    };
    // the split made its strings already, in TLC's order, and this only makes them again. it
    // decides and TLC does not compute it, so an effect it would have fails it. a limit that
    // passed here is reported as one (`settle_result`)
    if let Some(reached) = &m.prog.spec_split {
        let found = {
            let _deferred = m.defer_as(Deferral::Verification);
            m.bool(reached, &None, &Ctx::CONSTANT)
        };
        match found {
            Ok(true) => {}
            Err(f @ Fault::Internal(_)) => return Err(stop(f).into()),
            Ok(false) | Err(_) => {
                return Err(Stop::Unsupported(
                    "a next-state action of the SPECIFICATION TLC splits in part, with an \
                     argument or a domain that fails to evaluate, varies or has an effect"
                        .into(),
                )
                .into());
            }
        }
    }
    failed.map_or(Ok(()), |message| Err(StartupFail::SpecError(message)))
}

/// The conjunct or definition `name` that TLC finds FALSE
pub(crate) fn trivially_false(name: &str) -> ConfigError {
    ConfigError::new(
        ConfigFault::TriviallyFalse,
        format!("The spec is trivially false because {name} is false."),
    )
}

/// A conjunct of the SPECIFICATION that names `value`, which is no predicate
fn not_a_spec(name: &str, value: &dyn std::fmt::Display) -> StartupFail {
    Stop::Config(ConfigError::new(
        ConfigFault::NotBoolean,
        format!("The operator {name}, which equals {value},\ncannot be used as a spec"),
    ))
    .into()
}

fn specification(m: &Machine<'_>) -> Result<(), StartupFail> {
    let prog = m.prog;
    for c in &prog.spec_checks {
        let name = match c {
            SpecConstant::False(n) => n,
            SpecConstant::Def(n, op) => match m.folded(*op) {
                Ok(Some(Value::Bool(true))) => continue,
                Ok(Some(Value::Bool(false))) => n,
                Ok(Some(v)) => {
                    return Err(not_a_spec(n, &v));
                }
                Ok(None) => {
                    return Err(Stop::Unsupported(format!(
                        "the SPECIFICATION's conjunct {n}, a constant TLC does not read as \
                         TRUE or FALSE"
                    ))
                    .into());
                }
                Err(u) => return Err(stop(u).into()),
            },
            SpecConstant::Equals(n, v) => {
                return Err(not_a_spec(n, v));
            }
            SpecConstant::Declaration(n, at) => {
                return Err(not_a_spec(n, at));
            }
            SpecConstant::CannotHandleFormula { spec, loc } => {
                return Err(StartupFail::Temporal {
                    property: spec.clone(),
                    error: TableauError::CannotHandleFormula(loc.clone()),
                });
            }
            SpecConstant::ActionConjunct(at) => {
                return Err(Stop::Config(ConfigError::new(
                    ConfigFault::ActionConjunct,
                    format!("TLC cannot handle this conjunct of the spec:\n{at}"),
                ))
                .into());
            }
            SpecConstant::SubscriptCycle => return Err(StartupFail::SubscriptCycle),
        };
        return Err(Stop::Config(trivially_false(name)).into());
    }

    Ok(())
}

type AssumptionFailure = (String, Option<(String, CheckError)>);

impl Machine<'_> {
    /// DFID installs its worker only when it starts expanding the initial states
    pub(crate) fn require_register_worker(&self) -> crate::error::R<()> {
        if self.prog.dfid.is_some()
            && self.search.queue.get() != Queue::Absent
            && self.registers.after_init.borrow().is_none()
        {
            return Err(self.dfid_method_error(
                "TLC cannot access worker registers before the DFID worker starts",
            ));
        }
        Ok(())
    }

    /// Starts the worker of one DFID iteration. TLC creates its workers anew at every depth,
    /// and a worker owns its numbered and named registers, so none it set at an earlier depth
    /// is left. The last worker stays for the call-stack replay, which reads its registers
    pub(crate) fn start_dfid_worker(&self) {
        let registers = &self.registers;
        registers.values.borrow_mut().clear();
        registers.writes.set(registers.writes.get().wrapping_add(1));
    }

    /// A failed DFID Init batch would require repeating Init, including its effects
    pub(crate) fn dfid_method_error(&self, message: &str) -> Fault {
        if self.stage.get() != Stage::Startup && self.registers.after_init.borrow().is_none() {
            Fault::unsupported(format!("DFID Init replay: {message}"))
        } else {
            Fault::Method(message.into())
        }
    }
}

/// Evaluates ASSUMEs once the checker has finished temporal setup
pub(crate) fn check_assumptions(m: &Machine<'_>) -> Result<Option<AssumptionFailure>, Stop> {
    for (at, e) in &m.prog.plan.assumes {
        let (expression, error) = match m.eval(e, &None, &Ctx::CONSTANT) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) => return Ok(Some((format!("Assumption {at} is false"), None))),
            Ok(v) => {
                // SANY prints a bare literal directly and other expressions by location
                let expression = if e.is_bare_literal() {
                    v.to_string()
                } else {
                    at.clone()
                };
                let error = CheckError::non_boolean(&expression);
                (expression, error)
            }
            Err(f) => (at.clone(), CheckError::raised(f).map_err(stop)?),
        };
        return Ok(Some((
            format!("ASSUME at {at}: {error}"),
            Some((expression, error)),
        )));
    }
    Ok(None)
}

/// What TLC's startup leaves the search: Init, the PROPERTIES resolved, the liveness plan,
/// the SYMMETRY's permutations and what the report says of the symmetry
pub(crate) struct Started<'p> {
    pub init: &'p Expr,
    pub props: ResolvedProps<'p>,
    pub plan: Option<Plan<'p>>,
    /// What each phase of the check may do, over the PROPERTIES as startup resolved them
    pub exec: crate::uses::ExecutionPlan,
    pub under_symmetry: Option<UnderSymmetry>,
    pub perms: Permutations,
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
/// tableau and the ASSUMEs once the checker exists. Every
/// caller that runs startup runs it here, so a snapshot of it is the check's own
pub(crate) fn run_startup<'a>(m: &Machine<'a>, notes: &mut Vec<String>) -> Result<Begun<'a>, Stop> {
    let prog = m.prog;
    m.output
        .messages
        .borrow_mut()
        .modules
        .clone_from(&prog.modules);
    let Prepared { init, props, perms } = match prepare(m) {
        Ok(prepared) => prepared,
        Err(e) => {
            return Ok(Begun::Settled {
                verdict: e.into_verdict()?,
                under_symmetry: None,
            });
        }
    };
    notes.extend(props.notes.iter().cloned());
    // TLC's -continue reports a false [][A]_v on a successor and searches on
    // (`Worker.doNextCheckImplied`), and reports the false invariants it met before a false
    // initial PROPERTY predicate, where this search would stop at the property and drop
    // them, so it refuses any PROPERTY as the compiled engines do rather than answer
    // otherwise than TLC
    if prog.continue_search.is_some()
        && !(props.action_props.is_empty() && props.init_props.is_empty())
    {
        return Err(Stop::Unsupported(
            "--continue does not check PROPERTIES as TLC's -continue does; rerun with \
             --skip-liveness"
                .into(),
        ));
    }
    // TLC builds the tableau before checking the ASSUMEs
    let plan = match Plan::new(m, &props.temporal) {
        Ok(p) => p,
        Err(e) => {
            return Ok(Begun::Settled {
                verdict: StartupFail::from(e).into_verdict()?,
                under_symmetry: None,
            });
        }
    };
    m.output.messages.borrow_mut().temporal = plan.as_ref().map(|p| p.schedule.solutions.len());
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
    m.search.diameter.set(Some(1));
    m.search.queue.set(Queue::Running);
    m.search.distinct.set(Some(0));
    m.output.prints.enter(PrintPhase::Assumptions);
    if let Some((message, error)) = check_assumptions(m)? {
        return Ok(Begun::Settled {
            verdict: Verdict::Assumption { message, error },
            under_symmetry,
        });
    }
    let init = match init {
        Some(init) => init,
        // after RequireBehavior, a missing Init with Next means zero initial states,
        // not a completed check: TLC still runs the search's finalizers
        None if prog.plan.next.is_some() => {
            static EMPTY_INIT: LazyLock<Expr> = LazyLock::new(|| Expr::bool(false));
            &EMPTY_INIT
        }
        None => {
            return Ok(Begun::Settled {
                verdict: Verdict::Passed,
                under_symmetry,
            });
        }
    };
    crate::finalize::admit_view(m)?;
    let exec = crate::uses::ExecutionPlan::new(m, &props);
    Ok(Begun::Searching(Box::new(Started {
        init,
        props,
        plan,
        exec,
        under_symmetry,
        perms,
    })))
}

/// One slot of a scope frozen for another thread: a value encoded in the frozen checks'
/// buffer, a value that lives in one machine, or a binding that is no value
enum FrozenBinding {
    Value(Range<usize>),
    Opaque,
    Deferred(DeferredBinding),
}

/// A captured scope frozen for another thread, frames innermost first
struct FrozenScope(Vec<Vec<FrozenBinding>>);

/// An active check frozen for another thread: its source, its expression by id in the frozen
/// program, and its scope
struct FrozenCheck {
    source: CheckSource,
    expr: ExprId,
    scope: FrozenScope,
}

/// The arguments of a frozen action's label
enum FrozenArgs {
    None,
    Values(Vec<Option<Range<usize>>>),
    Operator(String),
}

/// One action of Next's split frozen for another thread
struct FrozenAction {
    name: String,
    args: FrozenArgs,
    split: u64,
    expr: ExprId,
    scope: FrozenScope,
}

/// The checks startup made active and the actions it split Next into, frozen once with the
/// startup snapshot so a compiler reads exactly what the check itself resolved
pub(crate) struct FrozenChecks {
    buf: Vec<u8>,
    invariants: Vec<FrozenCheck>,
    init: Vec<FrozenCheck>,
    action: Vec<FrozenCheck>,
    temporal: Vec<FrozenCheck>,
    constraints: Arc<ActiveConstraints>,
    actions: Vec<FrozenAction>,
    plan: Option<FrozenTemporal>,
}

type Projection<'s> = (
    ActiveChecks<'s>,
    Vec<StartupAction<'s>>,
    Option<TemporalPlan<'s>>,
);

impl FrozenChecks {
    /// Freezes the checks `started` resolved and the actions `m` split Next into, encoding
    /// their values against the `base_ranked` strings the startup store ranks
    pub(crate) fn freeze(
        m: &Machine<'_>,
        started: &Started<'_>,
        base_ranked: usize,
    ) -> Result<Self, CompileDecline> {
        let mut f = Freezer {
            buf: Vec::new(),
            fresh: false,
            base_ranked,
        };
        let props = &started.props;
        let invariants = (props.invariants.iter())
            .map(|p| f.check(&p.property, &p.name, p.expr, &p.env))
            .collect();
        let init = (props.init_props.iter())
            .map(|p| f.check(&p.property, &p.name, p.expr, &p.env))
            .collect();
        let action = (props.action_props.iter())
            .map(|p| f.check(&p.property, &p.name, p.expr, &p.env))
            .collect();
        let temporal = (props.temporal.iter())
            .map(|t| f.check(&t.property, &t.property, t.expr, &t.env))
            .collect();
        // only read the split that prepare completed, never ask for another split
        let planned = m.actions.get().ok_or(CompileDecline::ActionSplit)?;
        // a compiled deadlock cannot stand in for TLC's missing-action error
        if planned.is_empty() && !m.prog.hir.vars.is_empty() {
            return Err(CompileDecline::ActionSplit);
        }
        let mut actions = Vec::with_capacity(planned.len());
        for p in planned {
            let (pred, env) = p.predicate();
            let label = p.act.label();
            let args = match &label.args {
                None => FrozenArgs::None,
                Some(LabelArgs::Values(xs)) => {
                    FrozenArgs::Values(xs.iter().map(|v| f.value(v)).collect())
                }
                Some(LabelArgs::WithOperator(s)) => FrozenArgs::Operator(s.to_string()),
            };
            actions.push(FrozenAction {
                name: label.name.to_string(),
                args,
                split: p.act.split(),
                expr: pred.id(),
                scope: f.scope(env),
            });
        }
        let plan = started.plan.as_ref().map(|p| f.temporal(p));
        Ok(FrozenChecks {
            buf: f.buf,
            invariants,
            init,
            action,
            temporal,
            constraints: Arc::clone(m.constraints()),
            actions,
            plan,
        })
    }

    /// The checks and actions as a compiler reads them: each expression found in `exprs`, the
    /// frozen program's own, and each value admitted by `admit`
    pub(crate) fn thaw<'s>(
        &'s self,
        program: &'s FrozenProgram,
        exprs: &HashMap<ExprId, &'s Expr>,
        admit: &dyn Fn(&[u8]) -> Result<CanonValue, AdmissionError>,
    ) -> Result<Projection<'s>, CompileDecline> {
        let expr = |id: ExprId| {
            exprs
                .get(&id)
                .copied()
                .ok_or(CompileDecline::UnresolvedCheck)
        };
        let value = |r: &Option<Range<usize>>| match r {
            Some(r) => admit(&self.buf[r.clone()]),
            None => Err(opaque()),
        };
        let scope = |s: &FrozenScope| CapturedScope {
            frames: s
                .0
                .iter()
                .map(|f| {
                    f.iter()
                        .map(|b| match b {
                            FrozenBinding::Value(r) => {
                                CapturedBinding::Value(admit(&self.buf[r.clone()]))
                            }
                            FrozenBinding::Opaque => CapturedBinding::Value(Err(opaque())),
                            FrozenBinding::Deferred(d) => CapturedBinding::Deferred(*d),
                        })
                        .collect()
                })
                .collect(),
        };
        let checks = |cs: &[FrozenCheck]| -> Result<Vec<ActiveCheck<'s>>, CompileDecline> {
            cs.iter()
                .map(|c| {
                    Ok(ActiveCheck {
                        source: c.source.clone(),
                        expr: expr(c.expr)?,
                        scope: scope(&c.scope),
                    })
                })
                .collect()
        };
        let (constraints, action_constraints) =
            self.constraints.project(&program.written_constraints);
        let active = ActiveChecks {
            invariants: checks(&self.invariants)?,
            init: checks(&self.init)?,
            action: checks(&self.action)?,
            temporal: checks(&self.temporal)?,
            constraints,
            action_constraints,
        };
        let actions = self
            .actions
            .iter()
            .map(|a| {
                Ok(StartupAction {
                    name: a.name.clone(),
                    args: match &a.args {
                        FrozenArgs::None => ActionArgs::None,
                        FrozenArgs::Values(xs) => {
                            ActionArgs::Values(xs.iter().map(value).collect())
                        }
                        FrozenArgs::Operator(s) => ActionArgs::Operator(s.clone()),
                    },
                    split: a.split,
                    expr: expr(a.expr)?,
                    scope: scope(&a.scope),
                })
            })
            .collect::<Result<_, CompileDecline>>()?;
        let plan = self
            .plan
            .as_ref()
            .map(|p| p.thaw(&expr, &scope))
            .transpose()?;
        Ok((active, actions, plan))
    }
}

/// Why a value that lives in one machine has no canonical form
fn opaque() -> AdmissionError {
    AdmissionError::Decline(Decline::Identity(
        "a lazy function or filter startup bound, which lives in one machine".into(),
    ))
}

/// Index expressions in operator bodies, checked plan roots and property parts by ID
/// and nonempty LET groups by the ID of their first definition body
pub(crate) fn program_nodes(
    program: &FrozenProgram,
) -> (HashMap<ExprId, &Expr>, HashMap<ExprId, &LetGroup>) {
    let (hir, plan) = (&program.hir, &program.plan);
    fn walk<'s>(
        e: &'s Expr,
        exprs: &mut HashMap<ExprId, &'s Expr>,
        lets: &mut HashMap<ExprId, &'s LetGroup>,
    ) {
        exprs.insert(e.id(), e);
        if let ExprKind::Let(group, _) = &e.kind
            && let Some(first) = group.defs.first()
        {
            lets.insert(first.body.id(), group);
        }
        e.each_child(&mut |c| walk(c, exprs, lets));
    }
    let mut exprs = HashMap::new();
    let mut lets = HashMap::new();
    for (_, op) in hir.ops.iter() {
        walk(&op.body, &mut exprs, &mut lets);
    }
    // an active constraint is found by its place, so none is looked up here
    let roots = plan
        .checked_exprs()
        .chain(program.prop_parts.iter().map(PropPart::expr));
    for e in roots {
        walk(e, &mut exprs, &mut lets);
    }
    (exprs, lets)
}

/// Encodes the values of checks and actions into one buffer against the strings startup
/// ranked
struct Freezer {
    buf: Vec<u8>,
    fresh: bool,
    base_ranked: usize,
}

impl Freezer {
    /// The range `v` is encoded in, none for a value that lives in one machine
    fn value(&mut self, v: &Value) -> Option<Range<usize>> {
        if v.has_opaque_lazy() {
            return None;
        }
        let s = self.buf.len();
        encode_value(&mut self.buf, v, self.base_ranked, &mut self.fresh);
        Some(s..self.buf.len())
    }

    /// The scope `env`, frames innermost first
    fn scope(&mut self, env: &Env<'_>) -> FrozenScope {
        let mut frames = Vec::new();
        let mut at = env.clone();
        while let Some(frame) = at {
            let slots = (frame.slots.iter())
                .map(|b| match b {
                    Binding::Val(v) => match self.value(v) {
                        Some(r) => FrozenBinding::Value(r),
                        None => FrozenBinding::Opaque,
                    },
                    Binding::Thunk(..) | Binding::Arg(..) => {
                        FrozenBinding::Deferred(DeferredBinding::Argument)
                    }
                    Binding::Op(_) => FrozenBinding::Deferred(DeferredBinding::Operator),
                    Binding::Let(d, ..) => {
                        FrozenBinding::Deferred(DeferredBinding::Definition(d.body.id()))
                    }
                })
                .collect();
            frames.push(slots);
            at = frame.next.clone();
        }
        FrozenScope(frames)
    }

    /// The check of the cfg's `property`, reported as `name`, resolved as `expr` in `env`
    fn check(&mut self, property: &str, name: &str, expr: &Expr, env: &Env<'_>) -> FrozenCheck {
        FrozenCheck {
            source: CheckSource {
                property: property.to_owned(),
                name: name.to_owned(),
            },
            expr: expr.id(),
            scope: self.scope(env),
        }
    }
}

/// Atom numbers in the schedule refer to these arrays, not the original replay arrays
struct FrozenTemporal {
    state: Vec<FrozenAtom>,
    step: Vec<FrozenAtom>,
    schedule: TemporalSchedule,
    replay: Option<FrozenReplay>,
}

struct FrozenReplay {
    state: Vec<FrozenAtom>,
    step: Vec<FrozenAtom>,
    formulas: Vec<TemporalFormula>,
}

struct FrozenAtom {
    test: TemporalTest<ExprId>,
    scope: FrozenScope,
    label: String,
}

impl Freezer {
    fn atoms(&mut self, atoms: &[frontend::Atom<&Expr, Env<'_>>]) -> Vec<FrozenAtom> {
        atoms
            .iter()
            .map(|a| {
                let test = match a.kind {
                    AtomKind::Pred(e) => TemporalTest::Pred(e.id()),
                    AtomKind::Enabled { act, sub } => TemporalTest::Enabled {
                        act: act.id(),
                        sub: sub.id(),
                    },
                    AtomKind::Angle { act, sub, enabled } => TemporalTest::Angle {
                        act: act.id(),
                        sub: sub.id(),
                        enabled,
                    },
                    AtomKind::Square { act, sub } => TemporalTest::Square {
                        act: act.id(),
                        sub: sub.id(),
                    },
                    AtomKind::Bare(act) => TemporalTest::Bare(act.id()),
                    AtomKind::Implied { act, sub } => TemporalTest::Implied {
                        act: act.id(),
                        sub: sub.id(),
                    },
                };
                FrozenAtom {
                    test,
                    scope: self.scope(&a.env),
                    label: a.label.clone(),
                }
            })
            .collect()
    }

    fn temporal(&mut self, p: &Plan<'_>) -> FrozenTemporal {
        let schedule = TemporalSchedule {
            used_step: p.used_step.clone(),
            fair: p
                .fair
                .iter()
                .map(|f| Fairness {
                    strong: f.strong,
                    enabled: f.enabled,
                    step: f.step,
                })
                .collect(),
            checks: p
                .checks
                .iter()
                .map(|c| TemporalCheck {
                    property: c.property.clone(),
                    formula: formula(&c.formula),
                    tableau_free: c.tableau_free,
                    tableau_atoms: c.tableau_atoms.clone(),
                    source_atoms: c.source_atoms.clone(),
                    step_atoms: c.step_atoms.clone(),
                    nodes: c
                        .tableau
                        .nodes
                        .iter()
                        .map(|n| TemporalNode {
                            init: n.init,
                            lits: n.lits.clone(),
                            succ: n.succ.clone(),
                        })
                        .collect(),
                    accept: c.tableau.accept.clone(),
                    safety_sink: c.tableau.safety_sink,
                })
                .collect(),
            tableau_props: p.tableau_props.clone(),
            tableau_atoms: p.tableau_atoms.clone(),
            source_atoms: p.source_atoms.clone(),
            solutions: p.schedule.solutions.iter().map(solution).collect(),
            first_compound: p.schedule.first_compound,
            compounds: p
                .schedule
                .compounds
                .iter()
                .map(|c| Compound {
                    and: c.and,
                    parts: c.parts,
                })
                .collect(),
        };
        FrozenTemporal {
            state: self.atoms(&p.state),
            step: self.atoms(&p.step),
            schedule,
            replay: p.replay.as_ref().map(|r| FrozenReplay {
                state: self.atoms(&r.atoms.state),
                step: self.atoms(&r.atoms.step),
                formulas: r.formulas.iter().map(formula).collect(),
            }),
        }
    }
}

/// Keep the ordered formula tree intact, including repeated leaves that can print
fn formula(f: &Tf) -> TemporalFormula {
    match f {
        Tf::Bool(b) => TemporalFormula::Bool(*b),
        Tf::State(i, pos) => TemporalFormula::State(*i, *pos),
        Tf::Step(i, pos) => TemporalFormula::Step(*i, *pos),
        Tf::And(xs) => TemporalFormula::And(xs.iter().map(formula).collect()),
        Tf::Or(xs) => TemporalFormula::Or(xs.iter().map(formula).collect()),
        Tf::Always(x) => TemporalFormula::Always(Box::new(formula(x))),
        Tf::Eventually(x) => TemporalFormula::Eventually(Box::new(formula(x))),
    }
}

fn solution(s: &tlc_schedule::Solution) -> TemporalSolution {
    use tlc_schedule::ActionCheck as Check;

    TemporalSolution {
        action: s.action.clone(),
        action_checks: s
            .action_checks
            .iter()
            .map(|&c| match c {
                Check::State(i) => ActionCheck::State(i),
                Check::Step(i) => ActionCheck::Step(i),
                Check::Wf { enabled, step } => ActionCheck::Wf { enabled, step },
            })
            .collect(),
        state: s.state.clone(),
        init_nodes: s.init_nodes,
        nodes: s.nodes.clone(),
    }
}

impl FrozenTemporal {
    fn thaw<'s>(
        &'s self,
        expr: &impl Fn(ExprId) -> Result<&'s Expr, CompileDecline>,
        scope: &impl Fn(&FrozenScope) -> CapturedScope,
    ) -> Result<TemporalPlan<'s>, CompileDecline> {
        use TemporalTest::{Angle, Bare, Enabled, Implied, Pred, Square};

        let atoms = |xs: &'s [FrozenAtom]| -> Result<Vec<_>, CompileDecline> {
            xs.iter()
                .map(|a| {
                    let test = match a.test {
                        Pred(e) => Pred(expr(e)?),
                        Enabled { act, sub } => Enabled {
                            act: expr(act)?,
                            sub: expr(sub)?,
                        },
                        Angle { act, sub, enabled } => Angle {
                            act: expr(act)?,
                            sub: expr(sub)?,
                            enabled,
                        },
                        Square { act, sub } => Square {
                            act: expr(act)?,
                            sub: expr(sub)?,
                        },
                        Bare(act) => Bare(expr(act)?),
                        Implied { act, sub } => Implied {
                            act: expr(act)?,
                            sub: expr(sub)?,
                        },
                    };
                    Ok(TemporalAtom {
                        test,
                        scope: scope(&a.scope),
                        label: &a.label,
                    })
                })
                .collect()
        };
        let replay = self
            .replay
            .as_ref()
            .map(|r| -> Result<_, CompileDecline> {
                Ok(TemporalReplay {
                    state: atoms(&r.state)?,
                    step: atoms(&r.step)?,
                    formulas: &r.formulas,
                })
            })
            .transpose()?;
        Ok(TemporalPlan {
            state: atoms(&self.state)?,
            step: atoms(&self.step)?,
            schedule: &self.schedule,
            replay,
        })
    }
}
