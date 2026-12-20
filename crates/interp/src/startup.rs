//! TLC's startup, owned in one place: the constant definitions and cfg substitutions in
//! SpecProcessor order, the constant checks, the PROPERTIES and their tableau, the action
//! split, the ASSUMEs once the checker exists, and the SYMMETRY's permutations. Every check,
//! simulation and conformance run starts here, so what a later phase reads of startup is what
//! the check itself computed

use std::collections::HashMap;
use std::ops::Range;

use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, LetGroup};
use warpspec_sema::plan::{StartupKind, SubstituteFailure};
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

use crate::action::LabelArgs;
use crate::check::{CheckError, Stop, UnderSymmetry, Verdict, permutations, stop};
use crate::error::Fault;
use crate::eval::{Binding, Ctx, Env, Machine};
use crate::live::{Plan, PlanError, ResolvedProps, resolve_props};
use crate::load::{CheckKind, ConstantTarget, FrozenProgram, Program, PropPart, SpecConstant};
use crate::par::{encode_value, value_holds_opaque};
use crate::snapshot::CompileDecline;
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
    let constant_invariants = constant_checks(m, prog, CheckKind::Invariant, &[])?;
    m.messages.borrow_mut().constant_invariants = constant_invariants.clone();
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
    let constant_properties = constant_checks(m, prog, CheckKind::Property, &constant_invariants)?;
    m.messages.borrow_mut().state_properties = prog
        .state_properties
        .iter()
        .filter(|name| !constant_properties.contains(name))
        .cloned()
        .collect();
    let mut props = resolve_props(m)?;
    props
        .init_props
        .retain(|p| !constant_properties.contains(&p.property));
    if !constant_invariants.is_empty() {
        // TLC replaces a constant-level TRUE invariant with its value and drops it before
        // deciding whether missing Next rejects the spec
        let cfg_invariants = prog.plan.invariants.len();
        let mut idx = 0usize;
        props.invariants.retain(|inv| {
            let at = idx;
            idx += 1;
            !(at < cfg_invariants && constant_invariants.contains(&inv.name))
        });
    }
    let init = prog.plan.init.as_ref().ok_or_else(|| {
        Stop::Config("The configuration file did not specify the initial state predicate.".into())
    })?;
    // SpecProcessor permits an initial property alone without Next
    if !prog.has_next
        && !(props.action_props.is_empty()
            && props.invariants.is_empty()
            && props.temporal.is_empty())
    {
        return Err(Stop::MissingNext {
            warned: constant_invariants,
        }
        .into());
    }
    constant_checks(m, prog, CheckKind::Constraint, &constant_invariants)?;
    constant_checks(m, prog, CheckKind::ActionConstraint, &constant_invariants)?;
    use crate::action::split::SplitFailure;
    m.next_actions().map_err(|e| match e {
        SplitFailure::Startup(message) => StartupFail::ActionSplit(message),
        SplitFailure::Refused(f) => StartupFail::Stop(stop(f)),
    })?;
    Ok(Prepared { init, props })
}

type AssumptionFailure = (String, Option<(String, CheckError)>);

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

/// Stops as TLC does on a constant INVARIANT, PROPERTY, CONSTRAINT or ACTION_CONSTRAINT of
/// `kind` whose cfg value is not TRUE or whose constant definition computed to anything but
/// TRUE, after the warnings TLC printed: `warned` for the checks before this kind, and for
/// the invariants each one equal to TRUE before the one refused. Returns names of constant
/// definitions that computed to TRUE, each once, as TLC's `MP.printWarning` prints a warning
/// it has printed before no more, while a definition that failed to compute is checked on
/// each state instead
fn constant_checks(
    m: &Machine<'_>,
    prog: &Program,
    kind: CheckKind,
    warned: &[String],
) -> Result<Vec<String>, Stop> {
    let mut true_defs: Vec<String> = Vec::new();
    for c in prog.constant_checks.iter().filter(|c| c.kind == kind) {
        let shown = match &c.target {
            ConstantTarget::True => None,
            ConstantTarget::Valued(shown) => Some(shown.clone()),
            ConstantTarget::Undefined => {
                return Err(Stop::Config(format!(
                    "the {} {} named in the cfg is not defined in the spec",
                    kind.cfg_word(),
                    c.name
                )));
            }
            ConstantTarget::Op(op) => match m.constant_value(*op) {
                Ok(None) => continue,
                Ok(Some(Value::Bool(true))) => None,
                // TLC holds the value it computed in place of the definition and refuses any
                // that is not TRUE, one that is no Boolean too
                Ok(Some(v)) => {
                    let mut shown = String::new();
                    v.write_tla(&mut shown);
                    Some(shown)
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
                ) => continue,
                Err(u) => return Err(stop(u)),
            },
        };
        let Some(shown) = shown else {
            if !true_defs.contains(&c.name) {
                true_defs.push(c.name.clone());
            }
            continue;
        };
        let warned = match kind {
            CheckKind::Invariant => true_defs,
            CheckKind::Property | CheckKind::Constraint | CheckKind::ActionConstraint => {
                warned.to_vec()
            }
        };
        return Err(Stop::ConstantCheck {
            message: format!("The {} of {} is equal to {shown}", kind.word(), c.name),
            warned,
        });
    }
    Ok(true_defs)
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
    m.messages.borrow_mut().modules.clone_from(&prog.modules);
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
    m.messages.borrow_mut().temporal = plan.as_ref().map(|p| p.schedule.solutions.len());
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
    if let Some((message, error)) = check_assumptions(m)? {
        return Ok(Begun::Settled {
            verdict: Verdict::Assumption { message, error },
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
            actions,
            plan,
        })
    }

    /// The checks and actions as a compiler reads them: each expression found in `exprs`, the
    /// frozen program's own, and each value admitted by `admit`
    pub(crate) fn thaw<'s>(
        &'s self,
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
        let active = ActiveChecks {
            invariants: checks(&self.invariants)?,
            init: checks(&self.init)?,
            action: checks(&self.action)?,
            temporal: checks(&self.temporal)?,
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
        if value_holds_opaque(v) {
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
        tableau_size: s.tableau_size,
        raw_init_nodes: s.raw_init_nodes,
        raw_nodes: s.raw_nodes.clone(),
    }
}

impl FrozenTemporal {
    fn thaw<'s>(
        &'s self,
        expr: &impl Fn(ExprId) -> Result<&'s Expr, CompileDecline>,
        scope: &impl Fn(&FrozenScope) -> CapturedScope,
    ) -> Result<TemporalPlan<'s>, CompileDecline> {
        use TemporalTest::{Angle, Enabled, Implied, Pred, Square};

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
