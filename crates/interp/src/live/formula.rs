//! The liveness checks of a program: each temporal PROPERTY conjunct and the SPECIFICATION's
//! fairness, translated by the property front end every engine shares
//! ([`warpspec_tableau::frontend`]) over tier 0's compiled expressions
//!
//! This module only says what an expression is to that translation ([`Host`]): its shape, its
//! level, what a name or call stands for, what a constant domain holds and what a constant
//! part evaluates to. Which part becomes an atom, which folds, how an IF guard is read and
//! how the checks and their tableaux are built are the front end's, so the checks are the
//! generator's, atom for atom and node for node

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use warpspec_sema::level::LevelSemantics;
use warpspec_sema::liveness::{self, Form, Property, PropertyScope, Setup};
use warpspec_tableau::Tf;
use warpspec_tableau::frontend::{
    self, Atoms, ConstValue, PlanInput, PropertyHost, Scoped, Shape, TableauError, TemporalCheck,
    Translator,
};

use crate::check::Stop;
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Deferral, Effects, Env, LetFrom, Machine, let_frame, lookup, push,
};
use crate::level::{Level, Outer};
use crate::load::{PropPart, SymmetryLiveness};
use crate::value::Value;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpId, Temporal};

pub(crate) use warpspec_tableau::tlc_schedule::{ActionCheck, Fair, Schedule};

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
    /// TLC's `OrderOfSolution[]` evaluation schedule, used to replay liveness atoms with
    /// exact TLC order and multiplicity when the spec calls runtime operators (`Print`,
    /// `PrintT`, `TLCSet`, `TLCGet`)
    pub schedule: Schedule,
    /// Original atoms and formulas for effectful evaluation in TLC order (when
    /// the spec calls runtime operators, has no VIEW, and no solution has a multi-node
    /// tableau whose back-edges TLC's `TableauLiveChecker` would re-expand)
    pub replay: Option<LassoProperties<'p>>,
}

pub(crate) struct LassoProperties<'p> {
    pub atoms: Atoms<&'p Expr, Env<'p>>,
    pub formulas: Vec<Tf>,
}

/// The refusal of PROPERTYs whose temporal conjuncts no behavior can violate
fn tautology() -> Fault {
    refuse("PROPERTYs whose temporal formulas fold to TRUE, which TLC may refuse as a tautology")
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
pub(crate) fn resolve_props<'p>(m: &Machine<'p>) -> Result<ResolvedProps<'p>, Stop> {
    let prog = m.prog;
    let mut out = ResolvedProps {
        invariants: prog
            .plan
            .invariants
            .iter()
            .map(|(n, e)| ScopedProp {
                name: n.clone(),
                property: n.clone(),
                expr: e,
                env: None,
            })
            .collect(),
        init_props: Vec::new(),
        action_props: Vec::new(),
        temporal: Vec::new(),
        notes: Vec::new(),
    };
    let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
    let res = resolve_props_inner(m, &mut out);
    m.effects.set(was);
    res?;
    Ok(out)
}

fn resolve_props_inner<'p>(m: &Machine<'p>, out: &mut ResolvedProps<'p>) -> Result<(), Stop> {
    let prog = m.prog;
    let skip = prog.skip_liveness;
    let mut skipped_opaque: Vec<String> = Vec::new();
    for part in &prog.prop_parts {
        match part {
            PropPart::Always { name, expr } => out.invariants.push(ScopedProp {
                name: name.clone(),
                property: name.clone(),
                expr,
                env: None,
            }),
            PropPart::Init {
                property,
                name,
                expr,
            } => {
                if !skip {
                    out.init_props.push(ScopedProp {
                        name: name.clone(),
                        property: property.clone(),
                        expr,
                        env: None,
                    });
                }
            }
            PropPart::Action { name, expr } => {
                if !skip {
                    out.action_props.push(ScopedProp {
                        name: name.clone(),
                        property: name.clone(),
                        expr,
                        env: None,
                    });
                }
            }
            PropPart::Live { property, expr } => {
                if !skip {
                    out.temporal.push(ScopedTemporal {
                        property: property.clone(),
                        expr,
                        env: None,
                    });
                }
            }
            PropPart::Opaque {
                property,
                name,
                whole,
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
                    *whole,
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
            }
        }
    }
    if !skipped_opaque.is_empty() {
        out.notes.push(format!(
            "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
            skipped_opaque.join(", ")
        ));
    }
    Ok(())
}

fn fault_to_stop(f: Fault) -> Stop {
    match f {
        Fault::MaybeEval(m) => Stop::MaybeEval(m),
        other => Stop::Unsupported(other.message().to_string()),
    }
}

fn action_level_error(name: &str) -> Stop {
    Stop::Config(format!(
        "The formula {name} is an action-level formula (i.e., it contains no temporal operators). \
         Only temporal-level (or state-level) formulas are allowed under PROPERTY or PROPERTIES."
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

/// Evaluates constant quantifier domains as TLC's `SpecProcessor.processConfigProps` does,
/// returning `Ok(None)` when a domain is non-constant or raises an evaluation error (matching
/// TLC's catch of `TLCRuntimeException` so the quantifier falls through to level checking)
fn const_quant_instances<'p>(
    m: &Machine<'p>,
    binds: &'p [warpspec_sema::hir::Bind],
    env: &Env<'p>,
) -> Result<Option<Vec<Env<'p>>>, Stop> {
    let mut sets = Vec::with_capacity(binds.len());
    for b in binds {
        // SpecProcessor tries the domain on the empty state, including lazy branches
        match m.eval(&b.set, env, &Ctx::CONSTANT) {
            Ok(v) => sets.push(v),
            Err(
                Fault::Eval(_)
                | Fault::Assert(_)
                | Fault::Sourced(_)
                | Fault::Undefined(_)
                | Fault::Module(_)
                | Fault::Arithmetic(_, _)
                | Fault::Overflow(_),
            ) => return Ok(None),
            Err(u) => return Err(fault_to_stop(u)),
        }
    }
    let mut out = Vec::new();
    let mut keys = Vec::new();
    match m.each_binding_keys(binds, &sets, env, &mut keys, &mut |e, _| {
        out.push(e.clone());
        Ok(true)
    }) {
        Ok(_) => Ok(Some(out)),
        Err(
            Fault::Eval(_)
            | Fault::Assert(_)
            | Fault::Sourced(_)
            | Fault::Undefined(_)
            | Fault::Module(_)
            | Fault::Arithmetic(_, _)
            | Fault::Overflow(_),
        ) => Ok(None),
        Err(u) => Err(fault_to_stop(u)),
    }
}

#[allow(clippy::too_many_arguments)]
fn split_prop<'p>(
    m: &Machine<'p>,
    property: &str,
    name: &str,
    whole: bool,
    e: &'p Expr,
    env: &Env<'p>,
    skip: bool,
    out: &mut ResolvedProps<'p>,
    skipped: &mut bool,
    scope: PropertyScope<'p>,
    depth: u32,
) -> Result<(), Stop> {
    if depth > MAX_DEPTH {
        return Err(Stop::Unsupported(format!(
            "liveness: PROPERTY {property}: its definitions name each other more than {MAX_DEPTH} deep"
        )));
    }
    let prog = m.prog;
    let d = depth + 1;
    let global = |n: &'p str| scope.enter(n, prog.action_source.substituted.contains(n));
    let local = |ld: &'p warpspec_sema::hir::LetDef| {
        scope.enter(
            &ld.name,
            ld.instance == warpspec_syntax::lower::InstanceRole::SubstitutedCopy,
        )
    };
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
            let next = let_frame(g, env, LetFrom::Expression);
            return split_prop(
                m, property, name, whole, body, &next, skip, out, skipped, scope, d,
            );
        }
        ExprKind::And(xs) => {
            for x in xs {
                let by = loc_of(x);
                split_prop(m, property, by, false, x, env, skip, out, skipped, scope, d)?;
            }
            return Ok(());
        }
        ExprKind::Quant(true, binds, body) => {
            if let Some(all) = const_quant_instances(m, binds, env)? {
                if all.is_empty() {
                    let what = if whole { "is" } else { "holds" };
                    return Err(Stop::Unsupported(format!(
                        "liveness: PROPERTY {property} {what} a \\A over an empty domain, which \
                         TLC may refuse as a tautology"
                    )));
                }
                let by = loc_of(body);
                for en in all {
                    split_prop(
                        m, property, by, false, body, &en, skip, out, skipped, scope, d,
                    )?;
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
                    )));
                }
                if args.is_empty() {
                    if op.startup.keeps_value()
                        && let Some(v) = prog.cache(*id).memo.borrow().clone()
                    {
                        return match v {
                            Value::Bool(true) => Ok(()),
                            Value::Bool(false) => Err(Stop::Config(format!(
                                "The spec is trivially false because {} is false.",
                                op.name
                            ))),
                            other => {
                                let mut s = String::new();
                                other.write_tla(&mut s);
                                Err(Stop::Config(format!(
                                    "The operator {}, which equals {s}, cannot be used as a property.",
                                    op.name
                                )))
                            }
                        };
                    }
                    return split_prop(
                        m,
                        property,
                        scope.symbol(&op.name),
                        whole,
                        &op.body,
                        &None,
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
                    .map_err(fault_to_stop)?;
                let call_env = push(&None, bindings);
                return split_prop(
                    m,
                    property,
                    scope.symbol(&op.name),
                    whole,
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
                Binding::Val(Value::Bool(true)) => return Ok(()),
                Binding::Val(Value::Bool(false)) => {
                    return Err(Stop::Config(format!(
                        "The spec is trivially false because {name} is false."
                    )));
                }
                Binding::Val(v) => {
                    let mut shown = String::new();
                    v.write_tla(&mut shown);
                    return Err(Stop::Config(format!(
                        "The operator {name}, which equals {shown}, cannot be used as a property."
                    )));
                }
                Binding::Arg(x, aenv, _) | Binding::Thunk(x, aenv) => {
                    return split_prop(
                        m, property, name, whole, x, aenv, skip, out, skipped, scope, d,
                    );
                }
                Binding::Let(ld, ..) if ld.params.is_empty() && !ld.recursive => {
                    return split_prop(
                        m,
                        property,
                        &ld.name,
                        whole,
                        &ld.body,
                        &Some(frame.clone()),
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
                                    )));
                                }
                                return split_prop(
                                    m,
                                    property,
                                    by,
                                    whole,
                                    &op.body,
                                    &None,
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
                                whole,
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
                                m, property, by, whole, &lam.body, &f, skip, out, skipped, scope, d,
                            );
                        }
                        _ => {}
                    }
                }
                _ => {}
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
                            .map_err(fault_to_stop)?;
                        push(&fenv, bindings)
                    };
                    return split_prop(
                        m,
                        property,
                        &ld.name,
                        whole,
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
                                    )));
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
                                        .map_err(fault_to_stop)?;
                                    push(&None, bindings)
                                };
                                return split_prop(
                                    m,
                                    property,
                                    by,
                                    whole,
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
                                    .map_err(fault_to_stop)?;
                                push(&fenv, bindings)
                            };
                            return split_prop(
                                m,
                                property,
                                by,
                                whole,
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
                                    .map_err(fault_to_stop)?;
                                push(&f, bindings)
                            };
                            return split_prop(
                                m, property, by, whole, &lam.body, &call_env, skip, out, skipped,
                                scope, d,
                            );
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        ExprKind::Lit(_) | ExprKind::Const(_)
            if let Some(Value::Bool(b)) = prog.literal_value(e) =>
        {
            if b {
                return Ok(());
            }
            return Err(Stop::Config(
                "The spec is trivially false because FALSE is false.".into(),
            ));
        }
        _ => {}
    }
    let (node, form) = match &e.kind {
        ExprKind::Label(inner) => (&**inner, Form::Other),
        ExprKind::Temporal(Temporal::Always, xs) if xs.len() == 1 => match &xs[0].kind {
            ExprKind::SquareAct(..) => (e, Form::Square(&xs[0])),
            _ => (e, Form::Always(&xs[0])),
        },
        _ => (e, Form::Other),
    };
    let scoped = |name: String, expr| ScopedProp {
        name,
        property: property.to_string(),
        expr,
        env: env.clone(),
    };
    match liveness::classify(node, form, |x| {
        crate::level::bound(prog.hir.ops.defs(), x, env)
    }) {
        Property::Invariant(p) => out.invariants.push(scoped(
            scope
                .symbol(&always_expr_name(prog, name, p, env))
                .to_string(),
            p,
        )),
        Property::BareAction => return Err(action_level_error(name)),
        _ if skip => *skipped = true,
        Property::Initial(p) => out.init_props.push(scoped(name.to_string(), p)),
        Property::Step(p) => out.action_props.push(scoped(name.to_string(), p)),
        Property::Temporal(expr) => out.temporal.push(ScopedTemporal {
            property: property.to_string(),
            expr,
            env: env.clone(),
        }),
    }
    Ok(())
}

impl<'p> Plan<'p> {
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
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = Build::new(m).plan(temporal);
        m.effects.set(was);
        r
    }

    /// The checks of `temporal` (already resolved by [`resolve_props`]), or None when there
    /// are no temporal PROPERTY conjuncts
    pub fn new(
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
    ) -> Result<Option<Self>, PlanError> {
        let prog = m.prog;
        let Some(plan) = Self::build(m, temporal)? else {
            // ModelChecker alone rejects zero solutions when liveness was enabled
            return if temporal.is_empty() {
                Ok(None)
            } else {
                Err(PlanError::Fault(tautology()))
            };
        };
        // over every state the checks are the spec's without SYMMETRY, which the search makes
        // once a search by orbits has given the counts and the safety verdicts; over the
        // orbits without a VIEW, only a check needing no tableau is, and only the compiled
        // pipeline checks that graph (with a VIEW, tier 0 checks TLC's VIEW(min_orbit(s))
        // graph directly under `SymmetryLiveness::Orbits`)
        if prog.plan.view.is_none()
            && prog.plan.symmetry.is_some()
            && prog.symmetry_liveness == SymmetryLiveness::Orbits
            && plan.tableau_props.is_empty()
        {
            return Err(PlanError::Fault(refuse(
                "temporal PROPERTIES under a SYMMETRY checked over its orbits, as TLC \
                 checks them, which the compiled pipeline does",
            )));
        }
        // under a VIEW the lasso is TLC's replay of each view's first successor, which would
        // run Next's effects again; it evaluates no CONSTRAINT or ACTION_CONSTRAINT, so what
        // they call is not run again
        if prog.plan.view.is_some() && prog.live_runtime {
            return Err(PlanError::Fault(refuse(
                "temporal PROPERTIES under a VIEW in a spec that calls TLC's runtime operators",
            )));
        }
        Ok(Some(plan))
    }
}

/// Tier 0's compiled expressions as the property front end reads them
struct Host<'m, 'p> {
    m: &'m Machine<'p>,
    /// The state-level parts already checked ([`Host::probe`]), by expression and frames,
    /// each holding its frames so no other frames take their address while the plan is built
    probed: RefCell<HashMap<(ExprId, usize), Env<'p>>>,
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
                    (&op.body, None)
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
        }))
    }

    /// Evaluates `e` with no effect allowed and the state unread
    fn eval_quiet(&self, e: &'p Expr, env: &Env<'p>) -> R<Value> {
        let m = self.m;
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = m.eval(e, env, &Ctx::CONSTANT);
        m.effects.set(was);
        r
    }

    /// The value of the constant part `e` of PROPERTY `name`, which TLC computes as it builds
    /// the tableau; one that fails or is no Boolean is refused
    fn constant_part(&self, name: &str, e: &'p Expr, env: &Env<'p>) -> R<bool> {
        match self.eval_quiet(e, env) {
            Ok(Value::Bool(b)) => Ok(b),
            Ok(v) => Err(refuse(format!(
                "PROPERTY {name} has a constant part that is a {}, no Boolean, which TLC stops on as it builds the tableau",
                v.describe()
            ))),
            Err(f) => Err(refuse(format!(
                "PROPERTY {name} has a constant part TLC computes as it builds the tableau, which fails: {}",
                f.message()
            ))),
        }
    }

    /// Checks the state-level formula `e` of PROPERTY `name` as TLC builds it into its
    /// tableau (`Liveness.astToLive`): it evaluates each constant part it reaches through
    /// `/\`, `\/`, `~`, `=>`, IF and definitions, whatever the rest would short-circuit, and
    /// stops on one that fails or is no Boolean (exit 255). Those are refused here, as is any
    /// such part TLC may not reach, which the compiled pipeline tells apart. Each expression
    /// is checked once in each frames, so definitions naming one another many times over are
    /// walked once each
    fn probe(&self, name: &str, e: &'p Expr, env: &Env<'p>, depth: u32) -> Result<(), PlanError> {
        if depth > MAX_DEPTH {
            return Err(PlanError::Fault(refuse(format!(
                "PROPERTY {name}: its definitions name each other more than {MAX_DEPTH} deep"
            ))));
        }
        let at = (e.id(), env_id(env));
        if self.probed.borrow().contains_key(&at) {
            return Ok(());
        }
        self.probed.borrow_mut().insert(at, env.clone());
        if frontend::is_constant(self, e, env) {
            return self
                .constant_part(name, e, env)
                .map(drop)
                .map_err(PlanError::Fault);
        }
        let d = depth + 1;
        match &e.kind {
            ExprKind::Label(x) => self.probe(name, x, env, d),
            ExprKind::And(xs) | ExprKind::Or(xs) => {
                xs.iter().try_for_each(|x| self.probe(name, x, env, d))
            }
            ExprKind::Not(x) => self.probe(name, x, env, d),
            ExprKind::Implies(p, q) => {
                self.probe(name, p, env, d)?;
                self.probe(name, q, env, d)
            }
            ExprKind::If(c, x, y) => match self.guard(c, env)? {
                Some(b) => self.probe(name, if b { x } else { y }, env, d),
                None => {
                    self.probe(name, c, env, d)?;
                    self.probe(name, x, env, d)?;
                    self.probe(name, y, env, d)
                }
            },
            // an ENABLED and a quantifier are atoms TLC builds without evaluating their parts
            ExprKind::Enabled(_) | ExprKind::Quant(..) => Ok(()),
            _ => match self.unfold(e, env)? {
                Some((b, en)) => self.probe(name, b, &en, d),
                None => Ok(()),
            },
        }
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
                _ => Shape::Other,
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
                            Closure::Lambda(..) => false,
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
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        Some((&d.body, Some(frame.clone())))
                    }
                    Binding::Op(Closure::Global(id)) if prog.hir.ops[*id].params.is_empty() => {
                        Some((&prog.hir.ops[*id].body, None))
                    }
                    _ => None,
                }
            }
            ExprKind::Let(g, body) => Some((&**body, let_frame(g, env, LetFrom::Expression))),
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
        let m = self.m;
        let not_constant =
            || PlanError::Fault(refuse("a quantifier over a domain that is not constant"));
        let mut sets = Vec::new();
        for b in binds {
            if !m.prog.is_constant(&b.set, env) {
                return Err(not_constant());
            }
            match m.eval(&b.set, env, &Ctx::CONSTANT) {
                Ok(v) => sets.push(v),
                Err(Fault::Eval(_) | Fault::Undefined(_) | Fault::Assert(_)) => {
                    return Err(not_constant());
                }
                Err(u) => return Err(PlanError::Fault(u)),
            }
        }
        let mut out = Vec::new();
        let mut keys = Vec::new();
        m.each_binding_keys(binds, &sets, env, &mut keys, &mut |e, _| {
            out.push(e.clone());
            Ok(true)
        })
        .map_err(|f| match f {
            Fault::Eval(_) | Fault::Undefined(_) | Fault::Assert(_) => not_constant(),
            u => PlanError::Fault(u),
        })?;
        Ok(out)
    }

    fn eval_constant(&self, e: &'p Expr, env: &Env<'p>) -> ConstValue {
        match self.eval_quiet(e, env) {
            Ok(Value::Bool(b)) => ConstValue::Bool(b),
            Ok(v) => ConstValue::Raised(TableauError::NotBoolean(v.describe().to_string())),
            Err(Fault::Eval(m) | Fault::Undefined(m) | Fault::Assert(m)) => {
                ConstValue::Raised(TableauError::Eval(m))
            }
            // what tier 0 cannot evaluate is refused where the part is checked
            // ([`Host::probe`]), before it could become an atom
            Err(_) => ConstValue::Unknown,
        }
    }

    /// The value of the IF guard `c` as TLC computes it on no state (`Liveness.astToLiveAppl`):
    /// TLC evaluates `c` on `TLCState.Empty` inside `try { ... } catch (Exception e) {}` and
    /// picks a branch only when the result is a Boolean; any exception (reading a variable or
    /// any evaluation error) or non-Boolean falls through to keeping both branches
    fn guard(&self, c: &'p Expr, env: &Env<'p>) -> Result<Option<bool>, PlanError> {
        let m = self.m;
        let read = m.read_stateless.replace(false);
        let r = self.eval_quiet(c, env);
        if m.read_stateless.replace(read) {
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

    /// Fixed tableau errors need no source locations from the compiled pipeline
    fn tableau_error(&self, name: &str, error: TableauError) -> PlanError {
        match error {
            TableauError::StackOverflow | TableauError::ActionForm => PlanError::Temporal {
                property: name.to_string(),
                error,
            },
            other => PlanError::Fault(refuse(format!(
                "PROPERTY {name}: TLC stops as it builds the tableau: {other}"
            ))),
        }
    }

    fn check_state_leaf(&self, name: &str, e: &'p Expr, env: &Env<'p>) -> Result<(), PlanError> {
        self.probe(name, e, env, 0)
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
            let prev = m.read_stateless.replace(false);
            let r = self.eval_quiet(arg, env);
            let read_state = m.read_stateless.replace(prev);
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

struct Build<'m, 'p> {
    host: Host<'m, 'p>,
    atoms: Atoms<&'p Expr, Env<'p>>,
    /// Each temporal conjunct's PROPERTY and formula
    temporal: Vec<(String, Tf)>,
}

impl<'m, 'p> Build<'m, 'p> {
    fn new(m: &'m Machine<'p>) -> Self {
        Build {
            host: Host {
                m,
                probed: RefCell::default(),
            },
            atoms: Atoms::default(),
            temporal: Vec::new(),
        }
    }

    fn plan(mut self, temporal: &[ScopedTemporal<'p>]) -> Result<Option<Plan<'p>>, PlanError> {
        let m = self.host.m;
        let prog = m.prog;
        let (mut fair, mut assume) = (Vec::new(), Vec::new());
        let mut tr = Translator::new(&self.host, &mut self.atoms);
        let mut ordered = Vec::new();
        for item in liveness::setup(&prog.plan.fairness, temporal) {
            match item {
                Setup::Assumption(f) => tr.fairness(f, &None, &mut fair, &mut assume)?,
                Setup::Property(part) => {
                    let f = tr.ordered_formula(&part.property, part.expr, &part.env)?;
                    if prog.live_runtime {
                        ordered.push(f.clone());
                    }
                    let f = f.simplified();
                    self.temporal.push((part.property.clone(), f));
                }
            }
        }
        if assume.iter().any(Tf::has_illegal_step) {
            return Err(PlanError::Fault(refuse(
                "SPECIFICATION: temporal formulas containing actions must be of forms <>[]A or []<>A",
            )));
        }
        for (name, f) in &self.temporal {
            if f.neg().has_illegal_step() {
                return Err(self.host.tableau_error(name, TableauError::ActionForm));
            }
        }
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
        .map_err(|e| PlanError::Fault(refuse(e)))?;
        // only a proven FALSE negation gives zero solutions here. A tableau with
        // no nodes, such as <>TRUE's, is still a different case
        if plan.tautology {
            return Ok(None);
        }
        // TLC expands each SF into a 2-way disjunction in DNF using 32-bit int counts, so 31
        // or more SF conjuncts overflow 2^31 > i32::MAX and TLC exits 255
        if liveness::dnf_overflow(plan.fair.iter().filter(|f| f.strong).count()) {
            let property = temporal
                .first()
                .map(|t| t.property.clone())
                .unwrap_or_else(|| "SPECIFICATION".to_string());
            return Err(PlanError::Temporal {
                property,
                error: TableauError::Eval(liveness::DNF_ERROR.into()),
            });
        }
        if prog.plan.view.is_some()
            && plan.fair.is_empty()
            && plan.checks.iter().any(|c| c.tableau.safety_sink.is_some())
        {
            return Err(PlanError::Fault(refuse(
                "safety-temporal PROPERTIES under a VIEW, where TLC tests each concrete successor's tableau consistency and expands aliased views separately",
            )));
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
        let live_effects = prog.live_runtime
            && prog.plan.view.is_none()
            && !prog.uses_trace
            && plan.schedule.solutions.iter().all(|s| s.tableau_size <= 1);
        Ok(Some(Plan {
            state,
            used_step: (0..step.len()).collect(),
            step,
            fair: plan.fair,
            checks: plan.checks,
            tableau_props: plan.tableau_props,
            tableau_atoms,
            source_atoms,
            schedule: plan.schedule,
            replay: live_effects.then_some(LassoProperties {
                atoms: self.atoms,
                formulas: ordered,
            }),
        }))
    }
}
