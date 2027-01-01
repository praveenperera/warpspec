//! The liveness checks of a program: each temporal PROPERTY conjunct and the SPECIFICATION's
//! fairness, translated by the property front end every engine shares
//! ([`warpspec_tableau::frontend`]) over tier 0's compiled expressions
//!
//! This module only says what an expression is to that translation ([`Host`]): its shape, its
//! level, what a name or call stands for, what a constant domain holds and what a constant
//! part evaluates to. Which part becomes an atom, which folds, how an IF guard is read and
//! how the checks and their tableaux are built are the front end's, so the checks are the
//! generator's, atom for atom and node for node

use std::rc::Rc;

use warpspec_sema::level::LevelSemantics;
use warpspec_sema::liveness::{self, Property, PropertyScope, Setup};
use warpspec_tableau::Tf;
use warpspec_tableau::frontend::{
    self, AssembleError, Atoms, ConstValue, PlanInput, PropertyHost, Scoped, Shape, TableauError,
    TemporalCheck, Translator,
};
use warpspec_value::ArithmeticFault;

use crate::check::{Stop, stop_without_verdict};
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Deferral, Env, LetFrom, Machine, let_frame, lookup, push,
};
use crate::level::{Level, Outer};
use crate::load::PropPart;
use crate::startup::StartupFail;
use crate::startup::trivially_false;
use crate::value::Value;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpId, Temporal};
use warpspec_sema::plan::{ConfigError, ConfigFault};

pub(crate) use warpspec_tableau::tlc_schedule::{Fair, Schedule};

/// What an atom tests
pub(crate) type AtomKind<'p> = frontend::AtomKind<&'p Expr>;

/// An atom: what it tests, the frames it is evaluated in, and a name for a refusal
pub(crate) type Atom<'p> = frontend::Atom<&'p Expr, Env<'p>>;

/// One liveness check: a disjunct of a temporal conjunct's negation, with the SPECIFICATION's
/// conjuncts that are neither WF nor SF
pub(crate) type Check = TemporalCheck;

/// The liveness checks of a program, ready for the search to record its graph for
pub(crate) struct Plan<'p> {
    /// The state atoms the checks and the fairness read, in the front end's order
    pub state: Vec<Atom<'p>>,
    /// The step atoms the checks and the fairness read, in the front end's order
    pub step: Vec<Atom<'p>>,
    /// The number the translation gave each of [`Self::state`]
    pub(super) state_order: Vec<usize>,
    /// The number the translation gave each of [`Self::step`]
    pub(super) step_order: Vec<usize>,
    /// Every step atom, each read on every step the search records
    pub used_step: Vec<usize>,
    pub fair: Vec<Fair>,
    /// Each check, in the order they are checked
    pub checks: Vec<Check>,
    /// The PROPERTIES with a check that needs a tableau, in the cfg's order, as the generator
    /// lists them for a SYMMETRY (`UnderSymmetry`)
    pub tableau_props: Vec<String>,
    /// The state atoms the checks' tableaux read, ascending, which TLC tests on initial
    /// states (`LiveCheck.addInitState`) and on newly kept successors (`TableauLiveChecker`)
    pub tableau_atoms: Vec<usize>,
    /// The state atoms evaluated only when a state is expanded (`OrderOfSolution.checkState`
    /// and fairness `ENABLED`): those the checks and the fairness read, less
    /// [`Self::tableau_atoms`], matching TLC's `LiveCheck.addNextState` order
    pub source_atoms: Vec<usize>,
    /// TLC's evaluation order, shared by graph recording and fault recovery
    pub schedule: Schedule,
    /// Original formulas for TLC's counterexample replay on a directly recorded graph
    pub replay: Option<LassoProperties<'p>>,
}

pub(crate) struct LassoProperties<'p> {
    pub atoms: Atoms<&'p Expr, Env<'p>>,
    pub formulas: Vec<Tf>,
}

/// How deep a PROPERTY's conjunctions and definitions may nest, as TLC's stack allows
const MAX_DEPTH: u32 = warpspec_sema::MAX_SPLIT_DEPTH;

/// The refusal of what the liveness pass does not check as TLC does
fn refuse(why: impl std::fmt::Display) -> Fault {
    Fault::unsupported(format!("liveness: {why}"))
}

/// A safety check (invariant, initial predicate, or `[A]_v` action property) with its
/// captured lexical environment from `SpecProcessor.processConfigProps`
#[derive(Clone)]
pub(crate) struct ScopedProp<'p> {
    pub name: String,
    pub property: String,
    pub expr: &'p Expr,
    pub env: Env<'p>,
}

impl ScopedProp<'_> {
    /// The liveness atom an error evaluating an initial predicate names, as the compiled
    /// pipeline labels it
    pub(crate) fn atom(&self) -> String {
        format!("{}: initial predicate", self.property)
    }
}

/// A temporal PROPERTY conjunct ready for `Liveness.parseLiveness`, with its captured
/// lexical environment from `SpecProcessor.processConfigProps`
#[derive(Clone)]
pub(crate) struct ScopedTemporal<'p> {
    pub property: String,
    pub expr: &'p Expr,
    pub env: Env<'p>,
}

/// All cfg INVARIANTs and PROPERTYs resolved in TLC's `SpecProcessor.processConfigProps`
/// order, once startup definitions have run
#[derive(Default)]
pub(crate) struct ResolvedProps<'p> {
    /// The cfg's INVARIANTs, then each `[]P` of a PROPERTY (including inside `\A`, `LET`,
    /// or operator calls), in exact TLC order
    pub invariants: Vec<ScopedProp<'p>>,
    /// State-level PROPERTY conjuncts checked on initial states
    pub init_props: Vec<ScopedProp<'p>>,
    /// `[][A]_v` PROPERTY conjuncts checked on every transition
    pub action_props: Vec<ScopedProp<'p>>,
    /// Temporal PROPERTY conjuncts checked over the state graph
    pub temporal: Vec<ScopedTemporal<'p>>,
    /// Additional notes generated for opaque PROPERTYs resolved at startup
    pub notes: Vec<String>,
}

/// Why building the liveness plan failed
pub(crate) enum PlanError {
    /// Interpreter fault (refusal, limit, memory, etc.)
    Fault(Fault),
    /// The PROPERTYs simplify to TRUE, which only TLC's model checker refuses (exit 77)
    Tautology,
    /// A TLC temporal/tableau error (exit 255)
    Temporal {
        property: String,
        error: TableauError,
    },
}

impl From<Fault> for PlanError {
    fn from(f: Fault) -> Self {
        Self::Fault(f)
    }
}

/// Resolves all cfg INVARIANTs and PROPERTYs in TLC's `SpecProcessor.processConfigProps`
/// order after startup definitions have been evaluated
pub(crate) fn resolve_props<'p>(m: &Machine<'p>) -> Result<ResolvedProps<'p>, StartupFail> {
    let mut out = ResolvedProps::default();
    let mut invariants = m.prog.plan.invariants.iter();
    for step in &m.prog.plan.startup.steps {
        if let warpspec_sema::plan::StartupStep::Invariant(r) = step {
            let (name, expr) = invariants.next().expect("one expression per invariant");
            if crate::startup::predicate(m, r, "invariant")? {
                out.invariant(name, expr);
            }
        } else if let warpspec_sema::plan::StartupStep::Property(r, range) = step
            && !m.root_written(r.op)
        {
            out.property(m, range.clone())?;
        }
    }
    Ok(out)
}

impl<'p> ResolvedProps<'p> {
    /// Whether a fixed fingerprint table (`--slots`) bounds the search. It does not when an
    /// initial-state or `[][A]_v` PROPERTY is checked: a full table would stop the run before
    /// the step that fails
    pub(crate) fn bounded_by_slots(&self) -> bool {
        self.init_props.is_empty() && self.action_props.is_empty()
    }

    pub(crate) fn invariant(&mut self, name: &str, expr: &'p Expr) {
        self.invariants.push(ScopedProp {
            name: name.into(),
            property: name.into(),
            expr,
            env: None,
        });
    }

    pub(crate) fn property(
        &mut self,
        m: &Machine<'p>,
        range: std::ops::Range<usize>,
    ) -> Result<(), StartupFail> {
        let _deferred = m.defer_as(Deferral::Liveness);
        resolve_props_inner(m, range, self)
    }
}

fn resolve_props_inner<'p>(
    m: &Machine<'p>,
    range: std::ops::Range<usize>,
    out: &mut ResolvedProps<'p>,
) -> Result<(), StartupFail> {
    let prog = m.prog;
    let skip = prog.skip_liveness;
    let mut skipped_opaque: Vec<String> = Vec::new();
    for part in &prog.prop_parts[range] {
        // the loader has already classified unscoped leaves. Only expand the deferred scopes
        let (property, name, target) = match part {
            PropPart::Always { name, expr } => (name, name, Property::Invariant(expr)),
            PropPart::Init {
                property,
                name,
                expr,
            } => (property, name, Property::Initial(expr)),
            PropPart::Action { name, expr } => (name, name, Property::Step(expr)),
            PropPart::Live { property, expr } => (property, property, Property::Temporal(expr)),
            PropPart::Opaque {
                property,
                name,
                expr,
            } => {
                let (b_inv, b_init, b_act, b_temp) = (
                    out.invariants.len(),
                    out.init_props.len(),
                    out.action_props.len(),
                    out.temporal.len(),
                );
                let mut skipped_here = false;
                split_prop(
                    m,
                    property,
                    name,
                    expr,
                    &None,
                    skip,
                    out,
                    &mut skipped_here,
                    PropertyScope::default(),
                    0,
                )?;
                if skipped_here && !skipped_opaque.iter().any(|p| p == property) {
                    skipped_opaque.push(property.clone());
                }
                let mut how = Vec::new();
                if out.invariants.len() > b_inv {
                    how.push("[]P checked as an invariant");
                }
                if out.init_props.len() > b_init {
                    how.push("state predicate checked on the initial states");
                }
                if out.action_props.len() > b_act {
                    how.push("[][A]_v checked on every step");
                }
                if out.temporal.len() > b_temp {
                    how.push("temporal formula checked over the state graph");
                }
                if !how.is_empty() {
                    out.notes
                        .push(format!("PROPERTY {property}: {}", how.join(", ")));
                }
                continue;
            }
        };
        out.schedule(property, name, target, &None, skip)?;
    }
    if !skipped_opaque.is_empty() {
        out.notes.push(format!(
            "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
            skipped_opaque.join(", ")
        ));
    }
    Ok(())
}

fn action_level_error(name: &str) -> Stop {
    // TLC's own text goes on to suggest a rewrite, so this keeps the general code
    Stop::Config(ConfigError::new(
        ConfigFault::General,
        format!(
            "The formula {name} is an action-level formula (i.e., it contains no temporal operators). \
         Only temporal-level (or state-level) formulas are allowed under PROPERTY or PROPERTIES."
        ),
    ))
}

fn always_expr_name<'p>(
    prog: &'p crate::load::Program,
    fallback: &str,
    p: &'p Expr,
    env: &Env<'p>,
) -> String {
    if let Some(n) = prog.prop_call_names.get(&p.id()) {
        return n.clone();
    }
    match &p.kind {
        ExprKind::Lit(_) | ExprKind::Const(_)
            if let Some(Value::Bool(b)) = prog.literal_value(p) =>
        {
            if b { "TRUE" } else { "FALSE" }.to_string()
        }
        ExprKind::Var(i) => prog.hir.vars[i.index()].clone(),
        ExprKind::Call(id, args) if args.is_empty() => prog.hir.ops[*id].name.clone(),
        ExprKind::Local(s) => match lookup(env, *s).0 {
            Binding::Let(d, ..) => d.name.clone(),
            _ => fallback.to_string(),
        },
        _ => fallback.to_string(),
    }
}

/// The error `f` TLC raised evaluating a constant part or domain of a PROPERTY
fn constant_error(f: &Fault) -> TableauError {
    match f {
        Fault::Arithmetic(ArithmeticFault::DivisionByZero, _) => TableauError::DivisionByZero,
        f => TableauError::Eval(f.message().to_owned()),
    }
}

enum DomainPhase {
    PropertySplit,
    Tableau,
}

impl DomainPhase {
    // SpecProcessor catches only TLCRuntimeException. Liveness catches any TLC
    // exception and falls back to the unexpanded expression
    fn contexts<'p>(
        self,
        m: &Machine<'p>,
        binds: &'p [warpspec_sema::hir::Bind],
        env: &Env<'p>,
    ) -> R<Option<Vec<Env<'p>>>> {
        let instances = match self {
            // SpecProcessor evaluates each domain exactly once here, so its effects run. The
            // tableau reads the instances and not the domain
            Self::PropertySplit => {
                let _run = m.run_effects();
                m.splitting(|| quant_instances(m, binds, env))
            }
            // Liveness may evaluate the domain again, once its body turns out to be no
            // temporal formula
            Self::Tableau => quant_instances(m, binds, env),
        };
        match instances {
            Ok(all) => Ok(Some(all)),
            Err(f) if !f.is_tlc_error() => Err(f),
            Err(f) if matches!(self, Self::PropertySplit) && liveness::domain_raises(&f) => Err(f),
            Err(_) => Ok(None),
        }
    }
}

/// Try every domain on the empty state before enumerating any binding
fn quant_instances<'p>(
    m: &Machine<'p>,
    binds: &'p [warpspec_sema::hir::Bind],
    env: &Env<'p>,
) -> R<Vec<Env<'p>>> {
    let mut sets: Vec<Value> = Vec::with_capacity(binds.len());
    for b in binds {
        let set = if b.shares_set {
            sets.last()
                .expect("shared bound follows its domain")
                .clone()
        } else {
            m.eval(&b.set, env, &Ctx::CONSTANT)?
        };
        sets.push(set);
    }
    let mut out = Vec::new();
    m.each_binding_keys(binds, &sets, env, &mut Vec::new(), &mut |e, _| {
        out.push(e.clone());
        Ok(true)
    })?;
    Ok(out)
}

/// A value already held by TLC is not an expression to check on initial states
fn held_property(name: &str, v: &Value) -> Result<(), StartupFail> {
    let error = match v {
        Value::Bool(true) => return Ok(()),
        Value::Bool(false) => trivially_false(name),
        other => {
            let mut shown = String::new();
            other.write_tla(&mut shown);
            ConfigError::new(
                ConfigFault::NotBoolean,
                format!("The operator {name}, which equals {shown},\ncannot be used as a property"),
            )
        }
    };
    Err(Stop::Config(error).into())
}

#[allow(clippy::too_many_arguments)]
fn split_prop<'p>(
    m: &Machine<'p>,
    property: &str,
    name: &str,
    e: &'p Expr,
    env: &Env<'p>,
    skip: bool,
    out: &mut ResolvedProps<'p>,
    skipped: &mut bool,
    scope: PropertyScope<'p>,
    depth: u32,
) -> Result<(), StartupFail> {
    if depth > MAX_DEPTH {
        return Err(Stop::Unsupported(format!(
            "liveness: PROPERTY {property}: its definitions name each other more than {MAX_DEPTH} deep"
        )).into());
    }
    let prog = m.prog;
    let d = depth + 1;
    let global = |n: &'p str| scope.enter(n, prog.action_source.is_wrapped(n));
    let local =
        |ld: &'p warpspec_sema::hir::LetDef| scope.enter(&ld.name, ld.instance.is_wrapped());
    let loc_of = |x: &'p Expr| -> &str {
        prog.prop_locs
            .get(&x.id())
            .map(String::as_str)
            .unwrap_or(name)
    };
    let call_site_name = |x: &'p Expr| -> &str {
        prog.prop_call_names
            .get(&x.id())
            .map(String::as_str)
            .unwrap_or(name)
    };
    match &e.kind {
        ExprKind::Let(g, body) => {
            // as in its walk of an action, TLC keeps the definitions out of its context here
            let next = let_frame(g, env, LetFrom::Action);
            return split_prop(m, property, name, body, &next, skip, out, skipped, scope, d);
        }
        ExprKind::And(xs) => {
            for x in xs {
                let by = loc_of(x);
                split_prop(m, property, by, x, env, skip, out, skipped, scope, d)?;
            }
            return Ok(());
        }
        ExprKind::Quant(true, binds, body) => {
            let contexts = match DomainPhase::PropertySplit.contexts(m, binds, env) {
                Ok(all) => all,
                Err(f) if f.is_tlc_error() => {
                    return Err(StartupFail::Temporal {
                        property: property.to_owned(),
                        error: constant_error(&f),
                    });
                }
                Err(f) => return Err(stop_without_verdict(f).into()),
            };
            if let Some(all) = contexts {
                if all.is_empty() {
                    return Err(Stop::Tautology.into());
                }
                let by = loc_of(body);
                for en in all {
                    split_prop(m, property, by, body, &en, skip, out, skipped, scope, d)?;
                }
                return Ok(());
            }
        }
        ExprKind::Call(id, args) if scope.unfolds(args.len()) => {
            let op = &prog.hir.ops[*id];
            if !op.recursive && op.params.len() == args.len() {
                if op.library {
                    return Err(Stop::Unsupported(format!(
                        "the PROPERTY {property} unfolds library operator {}, which TLC may compute in Java",
                        op.name
                    )).into());
                }
                if args.is_empty() {
                    // pure startup values can still be pending when the cfg first reads them
                    match m.folded(*id) {
                        Ok(Some(v)) => return held_property(&op.name, &v),
                        Ok(None) => {}
                        Err(f) => return Err(stop_without_verdict(f).into()),
                    }
                    if let ExprKind::Lit(l) = &op.body.kind {
                        return held_property(&op.name, &prog.literal(l));
                    }
                    return split_prop(
                        m,
                        property,
                        scope.symbol(&op.name),
                        &op.body,
                        &m.definition_env(*id, env),
                        skip,
                        out,
                        skipped,
                        global(&op.name),
                        d,
                    );
                }
                let bindings: Vec<Binding<'p>> = args
                    .iter()
                    .zip(&op.params)
                    .map(|(a, &k)| m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::Once))
                    .collect::<R<_>>()
                    .map_err(stop_without_verdict)?;
                let call_env = push(&None, bindings);
                return split_prop(
                    m,
                    property,
                    scope.symbol(&op.name),
                    &op.body,
                    &call_env,
                    skip,
                    out,
                    skipped,
                    global(&op.name),
                    d,
                );
            }
        }
        ExprKind::Local(s) => {
            let (b, frame) = lookup(env, *s);
            match b {
                Binding::Val(v) => return held_property(name, v),
                Binding::Arg(x, aenv, _) | Binding::Thunk(x, aenv) => {
                    return split_prop(m, property, name, x, aenv, skip, out, skipped, scope, d);
                }
                Binding::Let(ld, from, _) if ld.params.is_empty() && !ld.recursive => {
                    return split_prop(
                        m,
                        property,
                        &ld.name,
                        &ld.body,
                        &m.let_env(ld, *from, frame),
                        skip,
                        out,
                        skipped,
                        local(ld),
                        d,
                    );
                }
                Binding::Op(c) => {
                    // TLC names an operator-parameter unfolding by the formal parameter name at
                    // the call site (`SpecProcessor.processConfigProps`), not the target op name
                    let by = call_site_name(e);
                    match c.clone() {
                        Closure::Global(id) => {
                            let op = &prog.hir.ops[id];
                            if op.params.is_empty() && !op.recursive {
                                if op.library {
                                    return Err(Stop::Unsupported(format!(
                                        "the PROPERTY {property} unfolds library operator {}, which TLC may compute in Java",
                                        op.name
                                    )).into());
                                }
                                return split_prop(
                                    m,
                                    property,
                                    by,
                                    &op.body,
                                    &m.definition_env(id, env),
                                    skip,
                                    out,
                                    skipped,
                                    global(&op.name),
                                    d,
                                );
                            }
                        }
                        Closure::Let(ld, f) if ld.params.is_empty() && !ld.recursive => {
                            return split_prop(
                                m,
                                property,
                                by,
                                &ld.body,
                                &Some(f),
                                skip,
                                out,
                                skipped,
                                local(ld),
                                d,
                            );
                        }
                        Closure::Lambda(lam, f) if lam.params == 0 => {
                            return split_prop(
                                m, property, by, &lam.body, &f, skip, out, skipped, scope, d,
                            );
                        }
                        _ => {}
                    }
                }
                Binding::Let(..) => {}
            }
        }
        ExprKind::CallLocal(s, args) if scope.unfolds(args.len()) => {
            let (b, frame) = lookup(env, *s);
            match b {
                Binding::Let(ld, ..) if !ld.recursive && ld.params.len() == args.len() => {
                    let fenv = Some(frame.clone());
                    let call_env = if ld.params.is_empty() {
                        fenv
                    } else {
                        let bindings: Vec<Binding<'p>> = args
                            .iter()
                            .zip(&ld.params)
                            .map(|(a, &k)| m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::Once))
                            .collect::<R<_>>()
                            .map_err(stop_without_verdict)?;
                        push(&fenv, bindings)
                    };
                    return split_prop(
                        m,
                        property,
                        &ld.name,
                        &ld.body,
                        &call_env,
                        skip,
                        out,
                        skipped,
                        local(ld),
                        d,
                    );
                }
                Binding::Op(c) => {
                    let by = call_site_name(e);
                    match c.clone() {
                        Closure::Global(id) => {
                            let op = &prog.hir.ops[id];
                            if !op.recursive && op.params.len() == args.len() {
                                if op.library {
                                    return Err(Stop::Unsupported(format!(
                                        "the PROPERTY {property} unfolds library operator {}, which TLC may compute in Java",
                                        op.name
                                    )).into());
                                }
                                let call_env = if op.params.is_empty() {
                                    None
                                } else {
                                    let bindings: Vec<Binding<'p>> = args
                                        .iter()
                                        .zip(&op.params)
                                        .map(|(a, &k)| {
                                            m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::Once)
                                        })
                                        .collect::<R<_>>()
                                        .map_err(stop_without_verdict)?;
                                    push(&None, bindings)
                                };
                                return split_prop(
                                    m,
                                    property,
                                    by,
                                    &op.body,
                                    &call_env,
                                    skip,
                                    out,
                                    skipped,
                                    global(&op.name),
                                    d,
                                );
                            }
                        }
                        Closure::Let(ld, f) if !ld.recursive && ld.params.len() == args.len() => {
                            let fenv = Some(f);
                            let call_env = if ld.params.is_empty() {
                                fenv
                            } else {
                                let bindings: Vec<Binding<'p>> = args
                                    .iter()
                                    .zip(&ld.params)
                                    .map(|(a, &k)| {
                                        m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::Once)
                                    })
                                    .collect::<R<_>>()
                                    .map_err(stop_without_verdict)?;
                                push(&fenv, bindings)
                            };
                            return split_prop(
                                m,
                                property,
                                by,
                                &ld.body,
                                &call_env,
                                skip,
                                out,
                                skipped,
                                local(ld),
                                d,
                            );
                        }
                        Closure::Lambda(lam, f) if lam.params as usize == args.len() => {
                            let call_env = if lam.params == 0 {
                                f
                            } else {
                                let bindings: Vec<Binding<'p>> = args
                                    .iter()
                                    .map(|a| m.arg_binding(a, 0, env, &Ctx::CONSTANT, Defer::Once))
                                    .collect::<R<_>>()
                                    .map_err(stop_without_verdict)?;
                                push(&f, bindings)
                            };
                            return split_prop(
                                m, property, by, &lam.body, &call_env, skip, out, skipped, scope, d,
                            );
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        ExprKind::Const(c) => return held_property(&prog.hir.consts[c.index()], prog.constant(*c)),
        ExprKind::Lit(_) if let Some(v @ Value::Bool(_)) = prog.literal_value(e) => {
            return held_property(
                if matches!(v, Value::Bool(true)) {
                    "TRUE"
                } else {
                    "FALSE"
                },
                &v,
            );
        }
        _ => {}
    }
    let target = liveness::scoped_property(e, |x| crate::level::bound(prog.hir.ops.defs(), x, env));
    let invariant;
    let by = if let Property::Invariant(p) = target {
        invariant = always_expr_name(prog, name, p, env);
        scope.symbol(&invariant)
    } else {
        name
    };
    *skipped |= out.schedule(property, by, target, env, skip)?;
    Ok(())
}

impl<'p> ResolvedProps<'p> {
    /// Commit each leaf once, before translating or folding any graph formula
    fn schedule(
        &mut self,
        property: &str,
        name: &str,
        target: Property<&'p Expr, &'p Expr>,
        env: &Env<'p>,
        skip: bool,
    ) -> Result<bool, StartupFail> {
        let scoped = |expr| ScopedProp {
            name: name.to_owned(),
            property: property.to_owned(),
            expr,
            env: env.clone(),
        };
        match target {
            Property::BareAction => return Err(action_level_error(name).into()),
            Property::Invariant(p) => self.invariants.push(scoped(p)),
            _ if skip => return Ok(true),
            Property::Initial(p) => self.init_props.push(scoped(p)),
            Property::Step(p) => self.action_props.push(scoped(p)),
            Property::Temporal(expr) => self.temporal.push(ScopedTemporal {
                property: property.to_owned(),
                expr,
                env: env.clone(),
            }),
        }
        Ok(false)
    }
}

impl<'p> Plan<'p> {
    /// Whether the PROPERTIES simplified to TRUE, so no behavior can violate them and a
    /// compiled search records no graph (`TemporalSchedule::is_vacuous`)
    pub(crate) fn is_vacuous(&self) -> bool {
        self.checks.is_empty() && self.schedule.solutions.is_empty() && self.fair.is_empty()
    }

    /// Builds TLC's solutions before assumptions. Simulation accepts an empty set of
    /// solutions when the whole negated property simplifies to FALSE
    pub(crate) fn build(
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
    ) -> Result<Option<Self>, PlanError> {
        if temporal.is_empty() {
            return Ok(None);
        }
        // constant domains and constant parts are evaluated here, where no effect may run
        let _deferred = m.defer_as(Deferral::Liveness);
        Build::new(m).plan(temporal)
    }

    /// The checks of `temporal` (already resolved by [`resolve_props`]), or None when there
    /// are no temporal PROPERTY conjuncts
    pub fn new(
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
    ) -> Result<Option<Self>, PlanError> {
        let Some(plan) = Self::build(m, temporal)? else {
            // ModelChecker alone rejects zero solutions when liveness was enabled
            return if temporal.is_empty() {
                Ok(None)
            } else {
                Err(PlanError::Tautology)
            };
        };
        Ok(Some(plan))
    }
}

/// Tier 0's compiled expressions as the property front end reads them
struct Host<'m, 'p> {
    m: &'m Machine<'p>,
}

fn env_id(env: &Env<'_>) -> usize {
    env.as_ref().map_or(0, |f| Rc::as_ptr(f) as usize)
}

impl<'m, 'p> Host<'m, 'p> {
    /// The body of the operator `c` applied to `args`, with its parameters bound to them
    fn call(&self, c: Closure<'p>, args: &'p [Expr], env: &Env<'p>) -> R<Option<Scoped<'p, Self>>> {
        let m = self.m;
        let bind = |params: &[u32]| -> R<Vec<Binding<'p>>> {
            if params.len() != args.len() {
                return Err(refuse(
                    "an operator applied to the wrong number of arguments",
                ));
            }
            args.iter()
                .zip(params)
                .map(|(a, &k)| m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::EachUse))
                .collect()
        };
        Ok(Some(match c {
            Closure::Global(id) => {
                let op = &m.prog.hir.ops[id];
                if op.params.is_empty() {
                    (&op.body, m.definition_env(id, env))
                } else {
                    (&op.body, push(&None, bind(&op.params)?))
                }
            }
            Closure::Lambda(l, lenv) => {
                let params = vec![0; l.params as usize];
                (&l.body, push(&lenv, bind(&params)?))
            }
            Closure::Let(d, frame) => {
                let fenv = Some(frame);
                if d.params.is_empty() {
                    (&d.body, fenv)
                } else {
                    (&d.body, push(&fenv, bind(&d.params)?))
                }
            }
            // no body to unfold, so evaluating the application raises its error
            Closure::Undefined => return Ok(None),
        }))
    }

    /// The expression `e` as SANY prints it (`SemanticNode.toString`): a numeral itself, any
    /// other its source range, or its value `v` where that is not known
    fn shown(&self, e: &Expr, v: &Value) -> String {
        match (&e.kind, v) {
            (ExprKind::Lit(_), Value::Int(i)) => i.to_string(),
            _ => self
                .m
                .prog
                .locations
                .get(&e.id())
                .map_or_else(|| v.describe().to_string(), |at| at.location()),
        }
    }

    /// Evaluates `e` with no effect allowed and the state unread
    fn eval_quiet(&self, e: &'p Expr, env: &Env<'p>) -> R<Value> {
        let m = self.m;
        let _deferred = m.defer_as(Deferral::Liveness);
        m.eval(e, env, &Ctx::CONSTANT)
    }
}

/// Whether `v` is a concrete non-lazy value whose structural equality faithfully equates
/// constant arguments across recursive temporal calls
fn is_concrete_key(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(is_concrete_key),
        Value::Rec(fs, _) => fs.iter().all(|(_, x)| is_concrete_key(x)),
        Value::Fun(ps, _) => ps
            .iter()
            .all(|(k, x)| is_concrete_key(k) && is_concrete_key(x)),
        Value::Lazy(_) | Value::LazyFun(_) => false,
    }
}

#[derive(Clone, PartialEq, Eq)]
enum CalleeId {
    Global(OpId),
    Let(ExprId, usize),
}

#[derive(Clone, PartialEq, Eq)]
enum ArgSummary {
    Const(Value),
    State(Level),
}

#[derive(Clone, PartialEq, Eq)]
struct InterpCallKey {
    callee: CalleeId,
    args: Vec<ArgSummary>,
}

impl<'m, 'p> PropertyHost<'p> for Host<'m, 'p> {
    type Node = Expr;
    type Binds = [warpspec_sema::hir::Bind];
    type Env = Env<'p>;
    type Error = PlanError;
    type CallKey = InterpCallKey;

    fn shape(&self, e: &'p Expr, env: &Env<'p>) -> Shape<'p, Expr, [warpspec_sema::hir::Bind]> {
        match &e.kind {
            ExprKind::Label(x) => Shape::Label(x),
            ExprKind::And(xs) => Shape::And(xs),
            ExprKind::Or(xs) => Shape::Or(xs),
            ExprKind::Not(x) => Shape::Not(x),
            ExprKind::Implies(p, q) => Shape::Implies(p, q),
            ExprKind::If(c, x, y) => Shape::If(c, x, y),
            ExprKind::Quant(univ, binds, body) => Shape::Quant(*univ, binds, body),
            ExprKind::Temporal(Temporal::Always, xs) if xs.len() == 1 => Shape::Always(&xs[0]),
            ExprKind::Temporal(Temporal::Eventually, xs) if xs.len() == 1 => {
                Shape::Eventually(&xs[0])
            }
            ExprKind::Temporal(Temporal::LeadsTo, xs) if xs.len() == 2 => {
                Shape::LeadsTo(&xs[0], &xs[1])
            }
            ExprKind::Temporal(kind @ (Temporal::Wf | Temporal::Sf), xs) if xs.len() == 2 => {
                Shape::Fair {
                    strong: *kind == Temporal::Sf,
                    sub: &xs[0],
                    act: &xs[1],
                }
            }
            ExprKind::Enabled(x) => Shape::Enabled(x),
            ExprKind::AngleAct(act, sub) => Shape::Angle { act, sub },
            ExprKind::SquareAct(act, sub) => Shape::Square { act, sub },
            ExprKind::Let(..) => Shape::Let,
            ExprKind::Local(s) => match lookup(env, *s).0 {
                Binding::Thunk(..) | Binding::Arg(..) => Shape::Param,
                Binding::Let(..) | Binding::Op(_) => Shape::Local(&[]),
                Binding::Val(_) => Shape::Other,
            },
            ExprKind::CallLocal(_, args) => Shape::Local(args),
            _ => Shape::Other,
        }
    }

    fn level(&self, e: &'p Expr, env: &Env<'p>, sem: LevelSemantics) -> Level {
        crate::level::expr_level(self.m.prog.hir.ops.defs(), e, env, sem, Outer::Bound)
    }

    fn unfold(&self, e: &'p Expr, env: &Env<'p>) -> Result<Option<Scoped<'p, Self>>, PlanError> {
        let prog = self.m.prog;
        Ok(match &e.kind {
            ExprKind::Call(id, args) => {
                let op = &prog.hir.ops[*id];
                // TLC's `Liveness.astToLiveAppl` only expands RECURSIVE operators at temporal level
                if op.recursive && self.level(e, env, LevelSemantics::TlcBound) < Level::Temporal {
                    None
                } else {
                    self.call(Closure::Global(*id), args, env)?
                }
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        let is_rec = match &c {
                            Closure::Global(id) => prog.hir.ops[*id].recursive,
                            Closure::Let(d, _) => d.recursive,
                            Closure::Lambda(..) | Closure::Undefined => false,
                        };
                        if is_rec && self.level(e, env, LevelSemantics::TlcBound) < Level::Temporal
                        {
                            None
                        } else {
                            self.call(c, args, env)?
                        }
                    }
                    Binding::Let(d, ..) => {
                        if d.recursive
                            && self.level(e, env, LevelSemantics::TlcBound) < Level::Temporal
                        {
                            None
                        } else {
                            self.call(Closure::Let(d, frame.clone()), args, env)?
                        }
                    }
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) if args.is_empty() => {
                        Some((*x, tenv.clone()))
                    }
                    _ => None,
                }
            }
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => Some((*x, tenv.clone())),
                    Binding::Let(d, from, _) if d.params.is_empty() => {
                        Some((&d.body, self.m.let_env(d, *from, frame)))
                    }
                    Binding::Op(Closure::Global(id)) if prog.hir.ops[*id].params.is_empty() => {
                        Some((&prog.hir.ops[*id].body, self.m.definition_env(*id, env)))
                    }
                    _ => None,
                }
            }
            ExprKind::Let(g, body) => Some((&**body, let_frame(g, env, LetFrom::Action))),
            _ => None,
        })
    }

    /// The frames of a bounded quantifier over constant domains, the first bound slowest,
    /// as the generator expands it
    fn instances(
        &self,
        binds: &'p [warpspec_sema::hir::Bind],
        env: &Env<'p>,
    ) -> Result<Vec<Env<'p>>, PlanError> {
        DomainPhase::Tableau
            .contexts(self.m, binds, env)?
            .ok_or_else(|| {
                PlanError::Fault(refuse("a quantifier over a domain that is not constant"))
            })
    }

    fn eval_constant(&self, e: &'p Expr, env: &Env<'p>) -> ConstValue {
        match self.eval_quiet(e, env) {
            Ok(Value::Bool(b)) => ConstValue::Bool(b),
            Ok(v) => ConstValue::Raised(TableauError::NotBoolean(self.shown(e, &v))),
            Err(f) if f.is_tlc_error() => ConstValue::Raised(constant_error(&f)),
            Err(f) => ConstValue::Refused(f.message().to_owned()),
        }
    }

    /// The value of the IF guard `c` as TLC computes it on no state (`Liveness.astToLiveAppl`):
    /// TLC evaluates `c` on `TLCState.Empty` inside `try { ... } catch (Exception e) {}` and
    /// picks a branch only when the result is a Boolean; any exception (reading a variable or
    /// any evaluation error) or non-Boolean falls through to keeping both branches
    fn guard(&self, c: &'p Expr, env: &Env<'p>) -> Result<Option<bool>, PlanError> {
        let m = self.m;
        let read = m.search.read_stateless.replace(false);
        let r = self.eval_quiet(c, env);
        if m.search.read_stateless.replace(read) {
            return Ok(None);
        }
        match r {
            Ok(Value::Bool(b)) => Ok(Some(b)),
            Ok(_)
            | Err(
                Fault::Eval(_)
                | Fault::Method(_)
                | Fault::Sourced(_)
                | Fault::Undefined(_)
                | Fault::Module(_)
                | Fault::Arithmetic(_, _)
                | Fault::EmptySequence(_)
                | Fault::Overflow(_)
                | Fault::Assert(_),
            ) => Ok(None),
            Err(f) => Err(PlanError::Fault(f)),
        }
    }

    fn scope_id(&self, env: &Env<'p>) -> usize {
        env_id(env)
    }

    fn refuse(&self, why: String) -> PlanError {
        PlanError::Fault(refuse(why))
    }

    fn tableau_error(&self, name: &str, error: TableauError) -> PlanError {
        PlanError::Temporal {
            property: name.to_string(),
            error,
        }
    }

    fn recursive_call_key(&self, e: &'p Expr, env: &Env<'p>) -> Option<InterpCallKey> {
        let prog = self.m.prog;
        let (callee, params, args): (CalleeId, &[u32], &[Expr]) = match &e.kind {
            ExprKind::Call(id, args) => {
                let op = &prog.hir.ops[*id];
                if !op.recursive {
                    return None;
                }
                (CalleeId::Global(*id), &op.params, args)
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if d.recursive => (
                        CalleeId::Let(d.body.id(), Rc::as_ptr(frame) as usize),
                        &d.params,
                        args,
                    ),
                    Binding::Op(Closure::Global(id)) if prog.hir.ops[*id].recursive => {
                        (CalleeId::Global(*id), &prog.hir.ops[*id].params, args)
                    }
                    Binding::Op(Closure::Let(d, f)) if d.recursive => (
                        CalleeId::Let(d.body.id(), Rc::as_ptr(f) as usize),
                        &d.params,
                        args,
                    ),
                    _ => return None,
                }
            }
            _ => return None,
        };
        if params.len() != args.len()
            || params.iter().any(|&k| k > 0)
            || self.level(e, env, LevelSemantics::TlcBound) != Level::Temporal
        {
            return None;
        }
        let m = self.m;
        let mut arg_keys = Vec::with_capacity(args.len());
        for arg in args {
            let prev = m.search.read_stateless.replace(false);
            let r = self.eval_quiet(arg, env);
            let read_state = m.search.read_stateless.replace(prev);
            if read_state {
                arg_keys.push(ArgSummary::State(self.level(
                    arg,
                    env,
                    LevelSemantics::TlcBound,
                )));
            } else if let Ok(v) = r
                && is_concrete_key(&v)
            {
                arg_keys.push(ArgSummary::Const(v));
            } else {
                return None;
            }
        }
        Some(InterpCallKey {
            callee,
            args: arg_keys,
        })
    }
}

/// What translating the temporal properties gives beside their atoms
#[derive(Default)]
struct Translated {
    fair: Vec<Fair>,
    assume: Vec<Tf>,
    /// Each temporal conjunct's formula in the order TLC evaluates it
    ordered: Vec<Tf>,
}

/// The atoms of `temporal` and the SPECIFICATION's fairness as [`Plan::build`] numbers them,
/// or none where it would stop
pub(super) fn translated<'p>(
    m: &Machine<'p>,
    temporal: &[ScopedTemporal<'p>],
) -> Option<Atoms<&'p Expr, Env<'p>>> {
    let _deferred = m.defer_as(Deferral::Liveness);
    let mut build = Build::new(m);
    build.translate(temporal).ok()?;
    Some(build.atoms)
}

struct Build<'m, 'p> {
    host: Host<'m, 'p>,
    atoms: Atoms<&'p Expr, Env<'p>>,
    /// Each temporal conjunct's PROPERTY and formula
    temporal: Vec<(String, Tf)>,
}

impl<'m, 'p> Build<'m, 'p> {
    fn new(m: &'m Machine<'p>) -> Self {
        Build {
            host: Host { m },
            atoms: Atoms::default(),
            temporal: Vec::new(),
        }
    }

    /// Numbers the atoms of `temporal` and the SPECIFICATION's fairness
    fn translate(&mut self, temporal: &[ScopedTemporal<'p>]) -> Result<Translated, PlanError> {
        let prog = self.host.m.prog;
        let Translated {
            mut fair,
            mut assume,
            mut ordered,
        } = Translated::default();
        let mut tr = Translator::new(&self.host, &mut self.atoms);
        for item in liveness::setup(&prog.plan.fairness, temporal) {
            match item {
                Setup::Assumption(f) => tr.fairness(f, &None, &mut fair, &mut assume)?,
                Setup::Property(part) => {
                    let f = tr.ordered_formula(&part.property, part.expr, &part.env)?;
                    ordered.push(f.clone());
                    let f = f.simplified();
                    self.temporal.push((part.property.clone(), f));
                }
            }
        }
        Ok(Translated {
            fair,
            assume,
            ordered,
        })
    }

    fn plan(mut self, temporal: &[ScopedTemporal<'p>]) -> Result<Option<Plan<'p>>, PlanError> {
        let m = self.host.m;
        let prog = m.prog;
        let Translated {
            fair,
            assume,
            ordered,
        } = self.translate(temporal)?;
        // the expansion grows with the formula's disjuncts, so it gives up at the run's
        // deadline as evaluation does, which the check reads as its limit
        let budget = m.budget();
        let mut tick = || budget.tick().map_err(|f| f.message().to_string());
        let plan = frontend::assemble(
            &PlanInput {
                state_atoms: self.atoms.state.len(),
                step_atoms: &self.atoms.step,
                temporal: &self.temporal,
                assume: &assume,
                fair: &fair,
                leading_state: &[],
                extra_step: &[],
            },
            &mut tick,
        )
        .map_err(|e| match e {
            AssembleError::ActionForm(name) => {
                self.host.tableau_error(&name, TableauError::ActionForm)
            }
            AssembleError::Refused(why) => PlanError::Fault(refuse(why)),
        })?;
        // only a proven FALSE negation gives zero solutions here. A tableau with
        // no nodes, such as <>TRUE's, is still a different case
        if plan.tautology {
            return Ok(None);
        }
        // tier 0 evaluates a tableau node's predicates one atom at a time, so the compound
        // predicates TLC's schedule evaluates whole are not its atoms
        let real = plan.state_order.len();
        let tableau_atoms: Vec<usize> = plan
            .tableau_atoms
            .iter()
            .copied()
            .filter(|&k| k < real)
            .collect();
        let source_atoms = plan
            .graph_state
            .iter()
            .copied()
            .filter(|k| tableau_atoms.binary_search(k).is_err())
            .collect();
        let state = plan
            .state_order
            .iter()
            .map(|&k| self.atoms.state[k].clone())
            .collect();
        let step: Vec<Atom<'p>> = plan
            .step_order
            .iter()
            .zip(&plan.step_guards)
            .map(|(&k, &guard)| {
                let mut atom = self.atoms.step[k].clone();
                if let AtomKind::Angle { enabled, .. } = &mut atom.kind {
                    *enabled = guard;
                }
                atom
            })
            .collect();
        // TLC names the violated properties by evaluating them again on the lasso, which
        // reads `TLCExt!Trace` with no trace to read
        let replay = !prog.uses_trace;
        Ok(Some(Plan {
            state,
            state_order: plan.state_order,
            step_order: plan.step_order,
            used_step: (0..step.len()).collect(),
            step,
            fair: plan.fair,
            checks: plan.checks,
            tableau_props: plan.tableau_props,
            tableau_atoms,
            source_atoms,
            schedule: plan.schedule,
            replay: replay.then_some(LassoProperties {
                atoms: self.atoms,
                formulas: ordered,
            }),
        }))
    }
}
