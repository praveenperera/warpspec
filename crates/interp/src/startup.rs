//! TLC's startup, owned in one place: the constant definitions and cfg substitutions in
//! SpecProcessor order, the constant checks, the PROPERTIES and their tableau, the action
//! split, the SYMMETRY's permutations and then the ASSUMEs. Every check,
//! simulation and conformance run starts here, so what a later phase reads of startup is what
//! the check itself computed

mod checks;
mod frozen;
mod transport;

use std::sync::{Arc, LazyLock};

use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::Expr;
use warpspec_sema::level::Level;
use warpspec_sema::plan::{
    BehaviorSelection, ConfigError, ConfigFault, ConfigField, ConfigReference, DefinitionRefusal,
    Destination, GeneratedModule, Scheduled, StartupError, StartupStep, SubstituteFailure,
    Uncounted,
};
use warpspec_tableau::frontend::TableauError;
use warpspec_value::error::TlcException;

use crate::check::PrintPhase;
use crate::check::{
    CheckError, InitialAction, Permutations, SpecError, Stop, UnderSymmetry, Verdict, permutations,
    stop, too_large,
};
use crate::constraints::ActiveConstraints;
use crate::error::Fault;
use crate::eval::{Ctx, Deferral, Machine, Queue, RootEntry, Stage};
use crate::live::{Plan, PlanError};
use crate::load::SpecConstant;
use crate::simulate::WalkKind;
use crate::value::Value;

pub(crate) use checks::{
    ActionPart, InitialPart, Invariant, Ordinal, ResolvedChecks, ScopedTemporal,
};
use checks::{ActiveId, Decision};
pub(crate) use checks::{DomainPhase, constant_error};
pub(crate) use frozen::{FrozenChecks, program_nodes};
pub(crate) use transport::{Installed, ReadAtoms, TransportRefusal, WorkerPlan};

/// Inputs to checker construction after TLC has processed the configuration
pub(crate) struct Prepared<'p> {
    pub init: Option<&'p Expr>,
    pub perms: Permutations,
    pub props: ResolvedChecks<'p>,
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
fn predicate(m: &Machine<'_>, r: &ConfigReference, field: ConfigField) -> Result<bool, Stop> {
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
        message: format!(
            "The {} of {} is equal to {shown}",
            field.description(),
            r.name
        ),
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

fn require_definition(
    m: &Machine<'_>,
    r: &ConfigReference,
    field: ConfigField,
) -> Result<(), Stop> {
    if m.root_written(r.op) {
        return Err(Stop::Config(ConfigError::new(
            ConfigFault::IsConstant,
            format!(
                "The {} {} cannot be a constant.",
                field.description(),
                r.name
            ),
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
        StartupError::UncountedPossible(by) => Stop::UncountedPossible(*by),
    };
    StartupFail::Stop(stop)
}

/// The place of a constraint's lowered body, none where TLC holds the constraint as TRUE
fn constraint(
    m: &Machine<'_>,
    r: &ConfigReference,
    field: ConfigField,
    kept: &Result<usize, StartupError>,
) -> Result<Option<usize>, StartupFail> {
    match predicate(m, r, field)? {
        true => Ok(Some(*kept.as_ref().map_err(scheduled)?)),
        false => Ok(None),
    }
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
    let mut props = ResolvedChecks::default();
    let mut perms = Permutations::default();
    let (mut state, mut action) = (Vec::new(), Vec::new());
    let scheduled_steps =
        (prog.plan.scheduled()).map_err(|unpaired| stop(Fault::Internal(unpaired.to_string())))?;
    for Scheduled {
        step,
        source,
        invariant,
    } in scheduled_steps
    {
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
                    let mut steps = prog.plan.scheduled().into_iter().flatten();
                    let symmetry = steps.find_map(|s| match s.step {
                        StartupStep::Symmetry(r) => Some(r.op),
                        _ => None,
                    });
                    let f = symmetry.and_then(|op| too_large(m, op, d.op)).unwrap_or(f);
                    return Err(stop(f).into());
                }
            }
            StartupStep::Invariant(r) => {
                let (name, expr) = invariant.ok_or_else(|| {
                    stop(Fault::Internal(format!(
                        "no expression for the invariant {}",
                        r.name
                    )))
                })?;
                if predicate(m, r, ConfigField::Invariant)? {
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
                    props.invariant(source, name, expr);
                } else {
                    props.decide(source, &r.name, Decision::Constant);
                    record_once(
                        &mut m.output.messages.borrow_mut().constant_invariants,
                        &r.name,
                    );
                }
            }
            StartupStep::ConstantInvariant(name) => {
                props.decide(source, name, Decision::Constant);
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
                BehaviorSelection::Init(r) => require_definition(m, r, ConfigField::Init)?,
                BehaviorSelection::Next(r) => require_definition(m, r, ConfigField::Next)?,
                BehaviorSelection::Absent => {}
            },
            StartupStep::Property(r, range) => {
                if predicate(m, r, ConfigField::Property)? {
                    if r.level == Level::State {
                        record_once(
                            &mut m.output.messages.borrow_mut().state_properties,
                            &r.name,
                        );
                    }
                    props.property(m, source, range.clone())?;
                } else {
                    props.decide(source, &r.name, Decision::Constant);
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
                let kept = constraint(m, r, ConfigField::Constraint, kept)?;
                state.extend(kept);
                let id = kept.map(ActiveId::Constraint);
                props.decide(
                    source,
                    &r.name,
                    id.map_or(Decision::Constant, Decision::Active),
                );
            }
            StartupStep::ActionConstraint(r, kept) => {
                let kept = constraint(m, r, ConfigField::ActionConstraint, kept)?;
                action.extend(kept);
                let id = kept.map(ActiveId::ActionConstraint);
                props.decide(
                    source,
                    &r.name,
                    id.map_or(Decision::Constant, Decision::Active),
                );
            }
            // these two fields use TLC's saved pre-fold table
            StartupStep::Reward(_) => {}
            StartupStep::Periodic(r) => {
                return Err(Stop::Unsupported(format!("_PERIODIC {}", r.name)).into());
            }
            StartupStep::ValidatePossible(names) => {
                for r in names {
                    require_definition(m, r, ConfigField::Possible)?;
                }
            }
            StartupStep::InstallPossible(GeneratedModule::Refused(why)) => {
                return Err(Stop::Unsupported(why.to_string()).into());
            }
            StartupStep::InstallPossible(GeneratedModule::Installed) => {}
            StartupStep::View(r) => require_definition(m, r, ConfigField::View)?,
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
    if prog.walk.is_none() {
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
    pub props: ResolvedChecks<'p>,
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

/// The checker TLC constructs once startup resolved the cfg, which decides what it asks of the
/// PROPERTIES and what `TLCGet` reads before the first state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StartupMode {
    /// `ModelChecker` or `DFIDModelChecker`, which search every state
    Search,
    /// `Simulator`, which walks behaviors
    RandomWalk,
}

impl StartupMode {
    /// Refuses what the checker answers otherwise than this one would
    fn admit(self, m: &Machine<'_>, props: &ResolvedChecks<'_>) -> Result<(), Stop> {
        match self {
            // TLC's -continue reports a false [][A]_v on a successor and searches on
            // (`Worker.doNextCheckImplied`), and reports the false invariants it met before a
            // false initial PROPERTY predicate, where this search would stop at the property
            // and drop them, so it refuses any PROPERTY as the compiled engines do rather
            // than answer otherwise than TLC
            Self::Search
                if m.prog.continue_search.is_some()
                    && !(props.action_props.is_empty() && props.init_props.is_empty()) =>
            {
                Err(Stop::Unsupported(
                    "--continue does not check PROPERTIES as TLC's -continue does; rerun with \
                     --skip-liveness"
                        .into(),
                ))
            }
            Self::RandomWalk if m.prog.possible => Err(Stop::UncountedPossible(
                m.prog.walk.map_or(Uncounted::Simulate, WalkKind::uncounted),
            )),
            Self::Search | Self::RandomWalk => Ok(()),
        }
    }

    /// The temporal checks. Only TLC's model checker refuses PROPERTIES that simplify to TRUE
    fn plan<'p>(
        self,
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
    ) -> Result<Option<Plan<'p>>, PlanError> {
        match self {
            Self::Search => Plan::new(m, temporal),
            Self::RandomWalk => Plan::build(m, temporal),
        }
    }

    /// What `TLCGet` reads from the constructed checker on
    fn construct(self, m: &Machine<'_>) {
        match self {
            Self::Search => {
                m.search.diameter.set(Some(1));
                m.search.queue.set(Queue::Running);
                m.search.distinct.set(Some(0));
            }
            Self::RandomWalk => m.search.diameter.set(Some(0)),
        }
    }
}

/// TLC's startup in its order: the constants and the cfg ([`prepare`]), the checker's tableau
/// and the ASSUMEs once the checker exists. Every caller that runs startup runs it here, so a
/// snapshot of it is the check's own
pub(crate) fn run_startup<'a>(
    m: &Machine<'a>,
    mode: StartupMode,
    notes: &mut Vec<String>,
) -> Result<Begun<'a>, Stop> {
    let prog = m.prog;
    m.output
        .messages
        .borrow_mut()
        .modules
        .clone_from(&prog.modules);
    let settled = |e: StartupFail| {
        Ok(Begun::Settled {
            verdict: e.into_verdict()?,
            under_symmetry: None,
        })
    };
    let Prepared { init, props, perms } = match prepare(m) {
        Ok(prepared) => prepared,
        Err(e) => return settled(e),
    };
    mode.admit(m, &props)?;
    notes.extend(props.notes.iter().cloned());
    // TLC builds the tableau before checking the ASSUMEs
    let plan = match mode.plan(m, &props.temporal) {
        Ok(plan) => plan,
        Err(e) => return settled(e.into()),
    };
    {
        let mut messages = m.output.messages.borrow_mut();
        messages.temporal = plan.as_ref().map(|p| p.schedule.solutions.len());
        messages.cycle_search = m.prog.cycle_search;
    }
    let under_symmetry = match mode {
        StartupMode::Search if prog.cycle_search == warpspec_abi::check_order::CycleSearch::Run => {
            prog.plan.symmetry.as_ref().and(plan.as_ref())
        }
        StartupMode::Search | StartupMode::RandomWalk => None,
    }
    .map(|p| UnderSymmetry {
        tableau: p.tableau_props.clone(),
    });
    mode.construct(m);
    m.output.prints.enter(PrintPhase::Assumptions);
    if let Some((message, error)) = check_assumptions(m)? {
        return Ok(Begun::Settled {
            verdict: Verdict::Assumption { message, error },
            under_symmetry,
        });
    }
    let init = match (mode, init) {
        (StartupMode::Search, Some(init)) => init,
        // after RequireBehavior, a missing Init with Next means zero initial states,
        // not a completed check: TLC still runs the search's finalizers
        (StartupMode::Search, None) if prog.plan.next.is_some() => {
            static EMPTY_INIT: LazyLock<Expr> = LazyLock::new(|| Expr::bool(false));
            &EMPTY_INIT
        }
        (StartupMode::Search, None) => {
            return Ok(Begun::Settled {
                verdict: Verdict::Passed,
                under_symmetry,
            });
        }
        (StartupMode::RandomWalk, Some(init)) if !prog.hir.vars.is_empty() => init,
        // the exhaustive search passes with zero states, but TLC's simulator stops here
        // (exit 255)
        (StartupMode::RandomWalk, Some(_) | None) => {
            return Err(Stop::NoBehavior);
        }
    };
    if mode == StartupMode::RandomWalk {
        // TLC's simulator keeps each state's action, so its traces name where the spec
        // writes it
        m.output.messages.borrow_mut().initial_action =
            prog.last_init.as_ref().map(|init| InitialAction {
                name: init.name.clone(),
                at: init.loc.location(),
            });
        if let Some(actions) = m.actions.get() {
            m.name_actions(actions);
        }
    }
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
