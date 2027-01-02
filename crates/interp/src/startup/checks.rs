//! The checks startup made active, decided once and read by every later phase
//!
//! Startup resolves the cfg's INVARIANTs and PROPERTIES in the order of TLC's
//! `SpecProcessor.processConfigProps`. A check that fails is named by its [`Ordinal`] among the
//! active checks of its kind, never by its place in the cfg, where a check TLC folded to TRUE
//! still takes a place

use std::marker::PhantomData;
use std::ops::Index;

use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_sema::liveness::{self, Property, PropertyScope};
use warpspec_sema::plan::{ConfigError, ConfigFault, ConfigSource};
use warpspec_tableau::frontend::TableauError;
use warpspec_value::ArithmeticFault;

use crate::check::{Stop, stop_without_verdict};
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Deferral, Env, LetFrom, Machine, let_frame, lookup, push,
};
use crate::load::PropPart;
use crate::startup::{StartupFail, trivially_false};
use crate::value::Value;

/// How deep a PROPERTY's conjunctions and definitions may nest, as TLC's stack allows
const MAX_DEPTH: u32 = warpspec_sema::MAX_SPLIT_DEPTH;

/// The cfg's INVARIANTs, then each `[]P` of a PROPERTY
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Invariant {}

/// The state-level parts of the PROPERTIES, checked on the initial states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitialPart {}

/// The `[][A]_v` parts of the PROPERTIES, checked on every step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ActionPart {}

/// The place of a check among the active checks of kind `K`, which only their
/// [`ActiveList`] gives out
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Ordinal<K> {
    at: usize,
    kind: PhantomData<K>,
}

impl<K> Ordinal<K> {
    fn new(at: usize) -> Self {
        Self {
            at,
            kind: PhantomData,
        }
    }

    /// The place a claim and a report number the check by
    pub(crate) fn number(self) -> usize {
        self.at
    }
}

impl<K> std::fmt::Debug for Ordinal<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}

impl<K> std::fmt::Display for Ordinal<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.at.fmt(f)
    }
}

/// The active checks of one kind, in TLC's order
pub(crate) struct ActiveList<'p, K> {
    checks: Vec<ScopedProp<'p>>,
    kind: PhantomData<K>,
}

impl<K> Default for ActiveList<'_, K> {
    fn default() -> Self {
        Self {
            checks: Vec::new(),
            kind: PhantomData,
        }
    }
}

impl<'p, K> ActiveList<'p, K> {
    pub(super) fn push(&mut self, check: ScopedProp<'p>) -> Ordinal<K> {
        self.checks.push(check);
        Ordinal::new(self.checks.len() - 1)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.checks.is_empty()
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, ScopedProp<'p>> {
        self.checks.iter()
    }

    /// Whether a claim names the check at `ordinal`
    pub(crate) fn names(
        &self,
        ordinal: Ordinal<K>,
        claimed: &warpspec_abi::wire::claim::Check,
    ) -> bool {
        claimed.index as usize == ordinal.at && claimed.name.as_str() == self[ordinal].name
    }

    /// Each check with its ordinal
    pub(crate) fn ordered(&self) -> impl Iterator<Item = (Ordinal<K>, &ScopedProp<'p>)> {
        let checks = self.checks.iter().enumerate();
        checks.map(|(at, check)| (Ordinal::new(at), check))
    }
}

impl<'p, K> Index<Ordinal<K>> for ActiveList<'p, K> {
    type Output = ScopedProp<'p>;

    fn index(&self, ordinal: Ordinal<K>) -> &ScopedProp<'p> {
        &self.checks[ordinal.at]
    }
}

impl<'a, 'p, K> IntoIterator for &'a ActiveList<'p, K> {
    type Item = &'a ScopedProp<'p>;
    type IntoIter = std::slice::Iter<'a, ScopedProp<'p>>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// An active check by its kind and place
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ActiveId {
    Invariant(Ordinal<Invariant>),
    Initial(Ordinal<InitialPart>),
    Action(Ordinal<ActionPart>),
    /// A temporal conjunct, by its place among them
    Temporal(usize),
    /// A constraint, by the place of its lowered body
    Constraint(usize),
    ActionConstraint(usize),
}

/// What startup made of one check the cfg schedules
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Decision {
    /// TLC holds the definition as TRUE, so nothing asks it again
    Constant,
    /// `--skip-liveness` leaves it unchecked
    Disabled,
    Active(ActiveId),
    /// Active, but all its expression does is raise: the error waits for the search to ask it
    Deferred(ActiveId),
}

/// One check in the order the cfg schedules them, a PROPERTY once for each of its parts
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Entry {
    pub(crate) source: Option<ConfigSource>,
    pub(crate) name: String,
    pub(crate) decision: Decision,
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

/// Every check startup made active, and what it decided of each one the cfg schedules
#[derive(Default)]
pub(crate) struct ResolvedChecks<'p> {
    pub(crate) invariants: ActiveList<'p, Invariant>,
    pub(crate) init_props: ActiveList<'p, InitialPart>,
    pub(crate) action_props: ActiveList<'p, ActionPart>,
    /// The temporal conjuncts checked over the state graph
    pub(crate) temporal: Vec<ScopedTemporal<'p>>,
    /// How each PROPERTY only startup could split is checked
    pub(crate) notes: Vec<String>,
    pub(super) schedule: Vec<Entry>,
}

impl<'p> ResolvedChecks<'p> {
    /// Whether a fixed fingerprint table (`--slots`) bounds the search. It does not when an
    /// initial-state or `[][A]_v` PROPERTY is checked: a full table would stop the run before
    /// the step that fails
    pub(crate) fn bounded_by_slots(&self) -> bool {
        self.init_props.is_empty() && self.action_props.is_empty()
    }

    /// What startup decided, in the order the cfg schedules the checks
    pub(crate) fn schedule(&self) -> &[Entry] {
        &self.schedule
    }

    pub(super) fn decide(&mut self, source: Option<ConfigSource>, name: &str, decision: Decision) {
        self.schedule.push(Entry {
            source,
            name: name.to_owned(),
            decision,
        });
    }

    /// Makes the INVARIANT `name` active
    pub(super) fn invariant(&mut self, source: Option<ConfigSource>, name: &str, expr: &'p Expr) {
        let at = self.invariants.push(ScopedProp {
            name: name.into(),
            property: name.into(),
            expr,
            env: None,
        });
        self.decide(source, name, active(expr, ActiveId::Invariant(at)));
    }

    /// Splits the loader's parts `range` of one PROPERTY into the checks TLC makes of it
    pub(super) fn property(
        &mut self,
        m: &Machine<'p>,
        source: Option<ConfigSource>,
        range: std::ops::Range<usize>,
    ) -> Result<(), StartupFail> {
        let _deferred = m.defer_as(Deferral::Liveness);
        resolve_parts(m, source, range, self)
    }
}

/// A check whose expression can only raise keeps its error for the search
fn active(expr: &Expr, id: ActiveId) -> Decision {
    match expr.kind {
        ExprKind::Unsupported(_) | ExprKind::EvalError(_) => Decision::Deferred(id),
        _ => Decision::Active(id),
    }
}

/// One PROPERTY on its way into the checks TLC makes of it
struct Split<'a, 'm, 'p> {
    m: &'m Machine<'p>,
    source: Option<ConfigSource>,
    property: &'a str,
    out: &'a mut ResolvedChecks<'p>,
}

fn resolve_parts<'p>(
    m: &Machine<'p>,
    source: Option<ConfigSource>,
    range: std::ops::Range<usize>,
    out: &mut ResolvedChecks<'p>,
) -> Result<(), StartupFail> {
    let prog = m.prog;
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
                let before = out.schedule.len();
                let mut split = Split {
                    m,
                    source,
                    property,
                    out,
                };
                split.part(name, expr, &None, PropertyScope::default(), 0)?;
                let made = &out.schedule[before..];
                if made.iter().any(|e| e.decision == Decision::Disabled)
                    && !skipped_opaque.contains(property)
                {
                    skipped_opaque.push(property.clone());
                }
                let how = ways(made);
                if !how.is_empty() {
                    out.notes
                        .push(format!("PROPERTY {property}: {}", how.join(", ")));
                }
                continue;
            }
        };
        let mut split = Split {
            m,
            source,
            property,
            out,
        };
        split.commit(name, target, &None)?;
    }
    if !skipped_opaque.is_empty() {
        out.notes.push(format!(
            "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
            skipped_opaque.join(", ")
        ));
    }
    Ok(())
}

/// How the parts of a PROPERTY are checked, each way once
fn ways(parts: &[Entry]) -> Vec<&'static str> {
    type Way = fn(ActiveId) -> bool;
    let asked = |way: Way| {
        parts.iter().any(|e| match e.decision {
            Decision::Active(id) | Decision::Deferred(id) => way(id),
            Decision::Constant | Decision::Disabled => false,
        })
    };
    let ways: [(Way, &str); 4] = [
        (
            |id| matches!(id, ActiveId::Invariant(_)),
            "[]P checked as an invariant",
        ),
        (
            |id| matches!(id, ActiveId::Initial(_)),
            "state predicate checked on the initial states",
        ),
        (
            |id| matches!(id, ActiveId::Action(_)),
            "[][A]_v checked on every step",
        ),
        (
            |id| matches!(id, ActiveId::Temporal(_)),
            "temporal formula checked over the state graph",
        ),
    ];
    let made = ways.into_iter().filter(|(way, _)| asked(*way));
    made.map(|(_, how)| how).collect()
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

/// How many arguments the source writes in the call `e` of `args`, where the others are what a
/// parameterized INSTANCE around it takes
fn written_arity(e: &Expr, args: &[Expr]) -> usize {
    let hidden = e.reference().map_or(0, |r| r.synthetic_args as usize);
    args.len().saturating_sub(hidden)
}

/// The name TLC reports the operand `p` of a box by: its own where the source writes it with no
/// arguments, or none where the box takes the name of the part it stands in
fn always_expr_name<'p>(
    prog: &'p crate::load::Program,
    p: &'p Expr,
    env: &Env<'p>,
) -> Option<String> {
    let applied = matches!(&p.kind, ExprKind::CallLocal(_, args) if written_arity(p, args) > 0);
    if !applied && let Some(n) = prog.prop_call_names.get(&p.id()) {
        return Some(n.clone());
    }
    match &p.kind {
        ExprKind::Lit(_) | ExprKind::Const(_)
            if let Some(Value::Bool(b)) = prog.literal_value(p) =>
        {
            Some(if b { "TRUE" } else { "FALSE" }.to_string())
        }
        ExprKind::Var(i) => Some(prog.hir.vars[i.index()].clone()),
        ExprKind::Call(id, args) if written_arity(p, args) == 0 => {
            Some(prog.hir.ops[*id].name.clone())
        }
        ExprKind::Local(s) => match lookup(env, *s).0 {
            Binding::Let(d, ..) => Some(d.name.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// The error `f` TLC raised evaluating a constant part or domain of a PROPERTY
pub(crate) fn constant_error(f: &Fault) -> TableauError {
    match f {
        Fault::Arithmetic(ArithmeticFault::DivisionByZero, _) => TableauError::DivisionByZero,
        f => TableauError::Eval(f.message().to_owned()),
    }
}

/// Which of TLC's readers of a PROPERTY enumerates a quantifier's domain
pub(crate) enum DomainPhase {
    PropertySplit,
    Tableau,
}

impl DomainPhase {
    // SpecProcessor catches only TLCRuntimeException. Liveness catches any TLC
    // exception and falls back to the unexpanded expression
    pub(crate) fn contexts<'p>(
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

impl<'p> Split<'_, '_, 'p> {
    /// Splits `e`, which TLC names `name`, into the checks it makes of it, unfolding the
    /// definitions TLC does
    fn part(
        &mut self,
        name: &str,
        e: &'p Expr,
        env: &Env<'p>,
        scope: PropertyScope<'p>,
        depth: u32,
    ) -> Result<(), StartupFail> {
        let (m, property) = (self.m, self.property);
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
                return self.part(name, body, &next, scope, d);
            }
            ExprKind::And(xs) => {
                for x in xs {
                    let by = loc_of(x);
                    self.part(by, x, env, scope, d)?;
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
                        self.part(by, body, &en, scope, d)?;
                    }
                    return Ok(());
                }
            }
            ExprKind::Call(id, args) if scope.unfolds(written_arity(e, args)) => {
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
                        return self.part(
                            scope.symbol(&op.name),
                            &op.body,
                            &m.definition_env(*id, env),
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
                    return self.part(
                        scope.symbol(&op.name),
                        &op.body,
                        &call_env,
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
                        return self.part(name, x, aenv, scope, d);
                    }
                    Binding::Let(ld, from, _) if ld.params.is_empty() && !ld.recursive => {
                        return self.part(
                            &ld.name,
                            &ld.body,
                            &m.let_env(ld, *from, frame),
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
                                    return self.part(
                                        by,
                                        &op.body,
                                        &m.definition_env(id, env),
                                        global(&op.name),
                                        d,
                                    );
                                }
                            }
                            Closure::Let(ld, f) if ld.params.is_empty() && !ld.recursive => {
                                return self.part(by, &ld.body, &Some(f), local(ld), d);
                            }
                            Closure::Lambda(lam, f) if lam.params == 0 => {
                                return self.part(by, &lam.body, &f, scope, d);
                            }
                            _ => {}
                        }
                    }
                    Binding::Let(..) => {}
                }
            }
            ExprKind::CallLocal(s, args) if scope.unfolds(written_arity(e, args)) => {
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
                                .map(|(a, &k)| {
                                    m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::Once)
                                })
                                .collect::<R<_>>()
                                .map_err(stop_without_verdict)?;
                            push(&fenv, bindings)
                        };
                        return self.part(&ld.name, &ld.body, &call_env, local(ld), d);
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
                                                m.arg_binding(
                                                    a,
                                                    k,
                                                    env,
                                                    &Ctx::CONSTANT,
                                                    Defer::Once,
                                                )
                                            })
                                            .collect::<R<_>>()
                                            .map_err(stop_without_verdict)?;
                                        push(&None, bindings)
                                    };
                                    return self.part(by, &op.body, &call_env, global(&op.name), d);
                                }
                            }
                            Closure::Let(ld, f)
                                if !ld.recursive && ld.params.len() == args.len() =>
                            {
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
                                return self.part(by, &ld.body, &call_env, local(ld), d);
                            }
                            Closure::Lambda(lam, f) if lam.params as usize == args.len() => {
                                let call_env = if lam.params == 0 {
                                    f
                                } else {
                                    let bindings: Vec<Binding<'p>> = args
                                        .iter()
                                        .map(|a| {
                                            m.arg_binding(a, 0, env, &Ctx::CONSTANT, Defer::Once)
                                        })
                                        .collect::<R<_>>()
                                        .map_err(stop_without_verdict)?;
                                    push(&f, bindings)
                                };
                                return self.part(by, &lam.body, &call_env, scope, d);
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            ExprKind::Const(c) => {
                return held_property(&prog.hir.consts[c.index()], prog.constant(*c));
            }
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
        let target =
            liveness::scoped_property(e, |x| crate::level::bound(prog.hir.ops.defs(), x, env));
        let invariant;
        let by = if let Property::Invariant(p) = target {
            invariant = always_expr_name(prog, p, env);
            // an operand's own name is written inside the instance; the part's is not
            invariant.as_deref().map_or(name, |n| scope.symbol(n))
        } else {
            name
        };
        self.commit(by, target, env)
    }

    /// Commits a leaf once, before translating or folding any graph formula
    fn commit(
        &mut self,
        name: &str,
        target: Property<&'p Expr, &'p Expr>,
        env: &Env<'p>,
    ) -> Result<(), StartupFail> {
        let scoped = |expr| ScopedProp {
            name: name.to_owned(),
            property: self.property.to_owned(),
            expr,
            env: env.clone(),
        };
        let out = &mut *self.out;
        let decision = match target {
            Property::BareAction => return Err(action_level_error(name).into()),
            Property::Invariant(p) => {
                active(p, ActiveId::Invariant(out.invariants.push(scoped(p))))
            }
            _ if self.m.prog.skip_liveness => Decision::Disabled,
            Property::Initial(p) => active(p, ActiveId::Initial(out.init_props.push(scoped(p)))),
            Property::Step(p) => active(p, ActiveId::Action(out.action_props.push(scoped(p)))),
            Property::Temporal(expr) => {
                out.temporal.push(ScopedTemporal {
                    property: self.property.to_owned(),
                    expr,
                    env: env.clone(),
                });
                active(expr, ActiveId::Temporal(out.temporal.len() - 1))
            }
        };
        out.decide(self.source, name, decision);
        Ok(())
    }
}
