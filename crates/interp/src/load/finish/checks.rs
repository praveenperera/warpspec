//! Stage 3 of [`Loader::finish`]: resolving cfg fields (`INVARIANT`, `SPECIFICATION`/`INIT`/`NEXT`,
//! `PROPERTY`, constraints, `_POSSIBLE`, `VIEW`, `SYMMETRY`, `ALIAS`, `POSTCONDITION`, `ASSUME`)
//! in TLC's lookup order

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpDef, OpId};
use warpspec_sema::level::Level;
use warpspec_sema::plan::{
    BehaviorSelection, CfgOp, ConfigReference, ConfigSteps, GeneratedModule, StartupError,
    StartupStep,
};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::resolve::{AppliedParameters, Resolver, SubstBoundaryCalls, ThreadedAliases};
use warpspec_syntax::cfg::{self, Config};
use warpspec_syntax::lower::{self, Ast};

use super::super::effects::{
    expr_reaches, is_effect_bi, op_effects, refuse_effectful_let_inst_subs,
};
use super::super::passed_operators::PassedOperators;
use super::super::possible::{PossibleChecks, ProgramCheck};
use super::super::program::{FingerprintSource, InitSource, LoadMode, PropPart, SpecConstant};
use super::super::spec_close::{ClosedBinding, ClosedPart};
use super::super::spec_scope::{SpecItem, SpecPart, SpecParts};
use super::super::spec_walk::Part;
use super::super::{
    Held, L, Loader, Options, RootName, config, locations, refused_reference, unsupported, view,
};
use super::index::Substitution;
use super::resolve::Resolved;
use crate::check::Stop;
use crate::constraints::WrittenConstraints;
use crate::eval::CachePlan;

/// Keep a failed lookup at the exact position where TLC would perform it
fn schedule<T>(steps: &mut Vec<StartupStep>, result: L<T>) -> Option<T> {
    match result {
        Ok(t) => Some(t),
        Err(stop) => {
            steps.push(StartupStep::Fail(startup_error(stop)));
            None
        }
    }
}

/// A loading error as startup raises it
fn startup_error(stop: Stop) -> StartupError {
    match stop {
        Stop::Config(m) => StartupError::Config(m),
        Stop::ConstantCheck { message } => StartupError::ConstantCheck(message),
        Stop::Spec(m) => StartupError::Spec(m),
        Stop::Unsupported(m) => StartupError::Unsupported(m),
        other => unreachable!("non-loading error {other:?}"),
    }
}

/// A cfg field naming a definition, as TLC's refusals of it name it
#[derive(Clone, Copy, Debug)]
enum CfgField {
    Init,
    Next,
    Invariant,
    Constraint,
    ActionConstraint,
    View,
    Symmetry,
    RlReward,
    Periodic,
    Property,
    Possible,
}

impl CfgField {
    /// How TLC's messages name the field
    fn word(self) -> &'static str {
        match self {
            CfgField::Init => "initial predicate",
            CfgField::Next => "next state action",
            CfgField::Invariant => "invariant",
            CfgField::Constraint => "constraint",
            CfgField::ActionConstraint => "action constraint",
            CfgField::View => "view function",
            CfgField::Symmetry => "symmetry function",
            CfgField::RlReward => "rlreward",
            CfgField::Periodic => "periodic",
            CfgField::Property => "property",
            CfgField::Possible => "possible",
        }
    }

    /// How the cfg names the field
    fn cfg_word(self) -> &'static str {
        match self {
            CfgField::Init => "INIT",
            CfgField::Next => "NEXT",
            CfgField::Invariant => "INVARIANT",
            CfgField::Constraint => "CONSTRAINT",
            CfgField::ActionConstraint => "ACTION_CONSTRAINT",
            CfgField::View => "VIEW",
            CfgField::Symmetry => "SYMMETRY",
            CfgField::RlReward => "_RL_REWARD",
            CfgField::Periodic => "_PERIODIC",
            CfgField::Property => "PROPERTY",
            CfgField::Possible => "_POSSIBLE",
        }
    }
}

/// Output of stage 3 (`check`), consumed by stage 4 (`schedule`)
pub(super) struct Checked<'a> {
    pub(super) loader: Loader<'a>,
    pub(super) orig_index: HashMap<String, OpId>,
    pub(super) copies: Vec<Substitution>,
    pub(super) const_names: Vec<String>,
    pub(super) fresh_names: Vec<String>,
    pub(super) applied: AppliedParameters,
    pub(super) threaded_aliases: ThreadedAliases,
    pub(super) subst_boundary_calls: SubstBoundaryCalls,
    pub(super) java_operators: HashSet<OpId>,
    pub(super) locations: RefCell<locations::Locations>,
    pub(super) ops: Vec<OpDef>,
    pub(super) cache_plan: Vec<CachePlan>,
    pub(super) fields: ConfigSteps,
    pub(super) invariants: Vec<(String, Expr)>,
    pub(super) init: Option<Expr>,
    pub(super) next: Option<Expr>,
    pub(super) init_sources: Vec<InitSource>,
    pub(super) fingerprint_source: Option<FingerprintSource>,
    pub(super) spec_checks: Vec<SpecConstant>,
    pub(super) spec_action: Option<Ast>,
    pub(super) spec_split: Option<Expr>,
    pub(super) spec_init_names: Option<Vec<String>>,
    pub(super) spec_next_name: Option<String>,
    pub(super) fairness: Vec<Expr>,
    pub(super) prop_parts: Vec<PropPart>,
    pub(super) prop_locs: HashMap<ExprId, String>,
    pub(super) prop_call_names: HashMap<ExprId, String>,
    pub(super) check_locations: HashMap<ExprId, String>,
    pub(super) constraints: WrittenConstraints,
    pub(super) possible_checks: Option<PossibleChecks>,
    pub(super) view: Option<Expr>,
    pub(super) view_trace: Option<view::ViewTrace>,
    pub(super) view_projection: ViewProjection,
    pub(super) symmetry: Option<Expr>,
    pub(super) alias: Option<CfgOp>,
    pub(super) command_checks: Vec<ProgramCheck>,
    pub(super) postconditions: Vec<CfgOp>,
    pub(super) postcondition_locations: Vec<Option<String>>,
    pub(super) finalizer_roots: Vec<OpId>,
    pub(super) assumes: Vec<(String, Expr)>,
    pub(super) notes: Vec<String>,
}

impl<'a> Resolved<'a> {
    pub(super) fn check(self, cfg: &Config, opts: &Options, mode: LoadMode) -> L<Checked<'a>> {
        let mut fields = ConfigSteps::default();
        let mut check_locations = HashMap::new();
        let mut invariants = Vec::new();
        let mut spec_checks = Vec::new();
        let mut init_sources = Vec::new();
        let mut fairness = Vec::new();
        let mut spec_init_names: Option<Vec<String>> = None;
        let mut spec_next_name: Option<String> = None;
        let mut spec_action = None;
        let mut spec_split = None;
        let mut notes = Vec::new();
        let mut prop_parts = Vec::new();
        let mut prop_locs = HashMap::new();
        let mut prop_call_names = HashMap::new();
        let mut constraints = WrittenConstraints::default();
        let mut view_trace = None;
        let init;
        let next;
        let fingerprint_source;
        let possible_checks;
        let view;
        let view_projection;
        let symmetry;
        let alias;
        let command_checks;
        let postconditions;
        let postcondition_locations;
        let finalizer_roots;
        let mut assumes = Vec::new();

        {
            let g = self.globals();
            let loader = &self.loader;
            let ops = &self.ops;
            let levels = &self.levels;
            let effectful = &self.effectful;
            let locations = &self.locations;

            let resolve = |a: &Ast, stack: &[u32]| -> L<Expr> {
                let mut e = Resolver::new(&g)
                    .with_subst_stack(stack)
                    .top(a)
                    .map_err(refused_reference)?;
                refuse_effectful_let_inst_subs(&mut e, effectful);
                Ok(e)
            };
            // records where `a`, a part of a definition's body, wrote what `e` evaluates
            let record = |a: &Ast, e: &Expr| {
                if let Some(((module, original), mut path)) = loader
                    .defs
                    .iter()
                    .zip(&loader.origins)
                    .find_map(|(d, origin)| Some((origin, lower::ast_path(&d.body, a)?)))
                    && let Some(parsed) = loader.parsed.get(module)
                {
                    locations::record(
                        parsed,
                        original,
                        a,
                        e,
                        &mut path,
                        &mut locations.borrow_mut(),
                    );
                }
            };
            let top = |a: &Ast| -> L<Expr> {
                let e = resolve(a, loader.ast_subst_stack(a))?;
                record(a, &e);
                Ok(e)
            };
            let closed = |part: &ClosedPart<'_>| -> L<Expr> {
                let layer_stacks: Vec<&[u32]> =
                    part.layer_stacks.iter().map(Vec::as_slice).collect();
                let mut whole = Resolver::new(&g)
                    .top_with_layers(&part.ast, &layer_stacks, &part.subst_stack)
                    .map_err(refused_reference)?;
                refuse_effectful_let_inst_subs(&mut whole, effectful);
                let mut e = &whole;
                for binding in &part.around {
                    let ExprKind::Let(group, body) = &e.kind else {
                        break;
                    };
                    match binding {
                        ClosedBinding::Let(defs) => {
                            for (d, l) in defs.iter().zip(&group.defs) {
                                record(&d.body, &l.body);
                            }
                        }
                        ClosedBinding::Argument(arg) => {
                            for d in &group.defs {
                                record(arg, &d.body);
                            }
                        }
                    }
                    e = body;
                }
                if let Some(source) = part.source {
                    record(source, e);
                }
                Ok(whole)
            };
            let effects = op_effects(ops);
            // a part TLC evaluates as a value, where an effect shows how often it does
            let evaluated = |part: ClosedPart<'_>| -> L<Expr> {
                let e = closed(&part)?;
                let mut at = &e;
                for _ in &part.around {
                    let ExprKind::Let(group, body) = &at.kind else {
                        break;
                    };
                    if group
                        .defs
                        .iter()
                        .any(|d| expr_reaches(&d.body, &effects, is_effect_bi))
                    {
                        return closed(&part.each_use());
                    }
                    at = body;
                }
                Ok(e)
            };
            let level = |e: &Expr| crate::level::bound(ops, e, &None);

            let reference = |n: &cfg::Name, op| ConfigReference {
                name: n.name.clone(),
                level: loader.original_level(n.as_str(), op),
                op,
            };
            let body_location = |id: OpId| {
                let (m, n) = loader.origins.get(id.index())?;
                lower::body_location(loader.parsed.get(m)?, n)
            };
            // TLC selects the body, not a reference to the value installed at startup.
            // keep ordinary calls for non-folded definitions, including recursive domains
            let mut written = |id: OpId| -> L<Expr> {
                let expr = if ops[id.index()].startup.keeps_value() {
                    let body = &loader.defs[id.index()].body;
                    let e = resolve(body, &loader.op_subst_stack[id.index()])?;
                    record(body, &e);
                    e
                } else {
                    Expr::new(ExprKind::Call(id, Vec::new()))
                };
                if let Some(at) = body_location(id) {
                    check_locations.insert(expr.id(), at);
                }
                Ok(expr)
            };
            // TLC's lookup of a field's name in its root table, as `processConfig` refuses it
            let read_field = |field: CfgField, n: &cfg::Name| -> L<OpId> {
                let word = field.word();
                match loader.root_name(n.as_str())? {
                    RootName::Definition(id, d) if d.params.is_empty() => Ok(id),
                    RootName::Definition(..) if matches!(field, CfgField::Property) => Err(config(
                        format!("TLC requires {n} not to take any argument."),
                    )),
                    RootName::Definition(..) => Err(config(format!(
                        "TLC requires {word} not to take any argument, but one was given: {n}"
                    ))),
                    RootName::Value(_) if matches!(field, CfgField::Symmetry) => Err(unsupported(
                        format!("the SYMMETRY {n}, which names a value rather than a definition"),
                    )),
                    RootName::Value(_) => {
                        Err(config(format!("The {word} {n} cannot be a constant.")))
                    }
                    RootName::Undefined if loader.proof => Err(unsupported(format!(
                        "the {} {n} named in the cfg, which a standard module the interpreter skips may define",
                        field.cfg_word()
                    ))),
                    RootName::Undefined => Err(config(format!(
                        "The {word} {n} specified in the configuration file\nis not defined in the specification."
                    ))),
                }
            };

            let predicate = |field: CfgField, n: &cfg::Name| -> L<Option<OpId>> {
                match loader.root_name(n.as_str())? {
                    RootName::Value(Held { is_true: true, .. }) => Ok(None),
                    RootName::Value(Held { shown, .. }) => Err(Stop::ConstantCheck {
                        message: format!("The {} of {n} is equal to {shown}", field.word()),
                    }),
                    _ => read_field(field, n).map(Some),
                }
            };
            for n in &cfg.invariants {
                let Some(entry) =
                    schedule(&mut fields.invariants, predicate(CfgField::Invariant, n))
                else {
                    continue;
                };
                let Some(id) = entry else {
                    fields
                        .invariants
                        .push(StartupStep::ConstantInvariant(n.name.clone()));
                    continue;
                };
                if let Some(expr) = schedule(&mut fields.invariants, written(id)) {
                    fields
                        .invariants
                        .push(StartupStep::Invariant(reference(n, id)));
                    invariants.push((n.name.clone(), expr));
                }
            }
            let mut init_level = Level::Constant;
            let (raw_init, raw_next) = if let Some(s) = &cfg.specification {
                let behavior = (|| {
                    if cfg.init.is_some() || cfg.next.is_some() {
                        return Err(config(
                            "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
                        ));
                    }
                    let d = match loader.root_name(s.as_str())? {
                        RootName::Definition(id, d) if d.params.is_empty() => {
                            fields.behavior.push(StartupStep::Behavior(
                                BehaviorSelection::Specification(reference(s, id)),
                            ));
                            d
                        }
                        RootName::Definition(..) => {
                            return Err(config(format!(
                                "TLC requires {s} not to take any argument."
                            )));
                        }
                        RootName::Value(Held { shown, .. }) => {
                            return Err(config(format!("The value of {s} is equal to {shown}")));
                        }
                        RootName::Undefined if loader.proof => {
                            return Err(unsupported(format!(
                                "the SPECIFICATION {s} named in the cfg, which a standard module the interpreter skips may define"
                            )));
                        }
                        RootName::Undefined => {
                            return Err(config(format!(
                                "The name {s} specified in the configuration file\nis not defined in the specification."
                            )));
                        }
                    };
                    let SpecParts {
                        items,
                        next,
                        fair,
                        invalid,
                    } = loader.spec_parts(d)?;
                    fairness = fair
                        .iter()
                        .map(|p| evaluated(loader.close_part(p)?))
                        .collect::<L<_>>()?;
                    let mut inits = Vec::new();
                    let mut sources = Vec::new();
                    for item in &items {
                        match item {
                            SpecItem::Conjunct(p) => {
                                let c = loader.spec_conjunct(p, ops)?;
                                spec_checks.extend(c.checks);
                                if c.state {
                                    sources.push(c.source.or_else(|| loader.part_source(p)));
                                    inits.push(p);
                                }
                            }
                            SpecItem::BoxSub(sub) => {
                                if loader.subscript_cycles(&loader.close_part(sub)?.ast)? {
                                    spec_checks.push(SpecConstant::SubscriptCycle);
                                }
                            }
                        }
                    }
                    init_sources = sources
                        .into_iter()
                        .collect::<Option<Vec<_>>>()
                        .unwrap_or_default();
                    spec_init_names = inits.iter().map(|p| p.global_name()).collect();
                    spec_next_name = next.as_ref().and_then(SpecPart::global_name);
                    if let Some(loc) = invalid {
                        spec_checks.push(SpecConstant::CannotHandleFormula {
                            spec: s.name.clone(),
                            loc,
                        });
                    }
                    // TLC reports a missing initial predicate once it has checked the constant
                    // conjuncts, so the check does
                    // each conjunct compiled where it is written, which decides what an ENABLED in
                    // it primes apart
                    let mut inits = inits
                        .into_iter()
                        .map(|p| {
                            let part = loader.close_part(p)?;
                            let bare = part.around.is_empty();
                            let e = evaluated(part)?;
                            // TLC bounds a predicate in the context of the LETs around it, as
                            // `spec_conjunct` did, not as a LET whose definitions count
                            if bare {
                                init_level = init_level.max(level(&e));
                            }
                            Ok(e)
                        })
                        .collect::<L<Vec<_>>>()?;
                    let init = match inits.len() {
                        0 | 1 => inits.pop(),
                        _ => Some(Expr::new(ExprKind::And(inits))),
                    };
                    let next = next.map(|p| loader.close_action(&p)).transpose()?;
                    let action = next.as_ref().map(|(p, _)| closed(p)).transpose()?;
                    if let Some((p, reached)) = next {
                        let layer_stacks: Vec<&[u32]> =
                            p.layer_stacks.iter().map(Vec::as_slice).collect();
                        spec_split = reached
                            .as_ref()
                            .map(|a| -> L<Expr> {
                                let mut e = Resolver::new(&g)
                                    .top_with_layers(a, &layer_stacks, &p.subst_stack)
                                    .map_err(refused_reference)?;
                                refuse_effectful_let_inst_subs(&mut e, effectful);
                                Ok(e)
                            })
                            .transpose()?;
                        spec_action = Some(p.ast);
                    }

                    Ok((init, action))
                })();
                schedule(&mut fields.behavior, behavior).unwrap_or_default()
            } else {
                let init = cfg.init.as_ref().and_then(|n| {
                    let id = schedule(&mut fields.behavior, read_field(CfgField::Init, n))?;
                    fields
                        .behavior
                        .push(StartupStep::Behavior(BehaviorSelection::Init(reference(
                            n, id,
                        ))));
                    init_sources.extend(loader.init_source(&loader.defs[id.index()].body));
                    spec_init_names = Some(vec![n.name.clone()]);
                    schedule(&mut fields.behavior, written(id))
                });
                let next = cfg.next.as_ref().and_then(|n| {
                    let id = schedule(&mut fields.behavior, read_field(CfgField::Next, n))?;
                    fields
                        .behavior
                        .push(StartupStep::Behavior(BehaviorSelection::Next(reference(
                            n, id,
                        ))));
                    spec_next_name = Some(n.name.clone());
                    // the action splitter needs the declaration to name its actions and
                    // indexes its written body directly, without evaluating this call
                    Some(Expr::new(ExprKind::Call(id, Vec::new())))
                });
                if cfg.init.is_none() && cfg.next.is_none() {
                    fields
                        .behavior
                        .push(StartupStep::Behavior(BehaviorSelection::Absent));
                }
                (init, next)
            };
            if cfg.specification.is_none()
                && let Some(i) = &raw_init
            {
                init_level = level(i);
            }
            if init_level > Level::State {
                fields
                    .behavior
                    .push(StartupStep::Fail(StartupError::Unsupported(
                        "an initial predicate that is not a state predicate".into(),
                    )));
            }
            let cfg_has_init = cfg.specification.is_some() || cfg.init.is_some();
            // with no variables, TLC finds no state only where startup left no initial predicate.
            // it evaluates any other over the one empty state, which may fail or deadlock
            init = if loader.var_names.is_empty() && cfg_has_init && raw_init.is_none() {
                if cfg.invariants.is_empty() && cfg.properties.is_empty() {
                    Some(Expr::bool(false))
                } else {
                    // startup requires the predicate for the checks it does not drop as TRUE
                    if !(cfg.postconditions.is_empty() && cfg.possible.is_empty()) {
                        fields
                            .behavior
                            .push(StartupStep::Fail(StartupError::Unsupported(
                            "a POSTCONDITION or _POSSIBLE beside an INVARIANT or PROPERTY of a \
                                 SPECIFICATION with no initial predicate and no variables"
                                .into(),
                        )));
                    }
                    None
                }
            } else {
                raw_init
            };
            next = raw_next;
            fingerprint_source = spec_init_names.as_deref().and_then(|names| {
                let [name] = names else { return None };
                let (_, def) = loader.root_definition(name)?;
                let Ast::Bin("=", _, rhs) = &def.body else {
                    return None;
                };
                match &**rhs {
                    Ast::Ident(_) => Some(FingerprintSource::Constant),
                    _ => loader.locate(rhs).map(FingerprintSource::Expression),
                }
            });

            let mut unchecked = Vec::new();
            let mut opaque_asts: Vec<(&Ast, usize)> = Vec::new();
            for n in &cfg.properties {
                let Some(Some(id)) =
                    schedule(&mut fields.properties, predicate(CfgField::Property, n))
                else {
                    continue;
                };
                let d = &loader.defs[id.index()];
                let start = prop_parts.len();
                let result = (|| {
                    let liveness = || {
                        unsupported(format!(
                            "the PROPERTY {n}, which conjoins more than []P, [][A]_v and state predicates"
                        ))
                    };
                    let mut parts = Vec::new();
                    loader.safety_parts(n.as_str(), &d.body, true, &mut parts, 0)?;
                    let has_opaque = parts.iter().any(|p| matches!(p, Part::Opaque { .. }));
                    if opts.skip_liveness && !has_opaque {
                        // only []P stays checked, as an invariant; initial, action and temporal
                        // conjuncts are left to a check with liveness on, as the compiled tier does
                        if parts.iter().any(|p| !matches!(p, Part::Always(..))) {
                            unchecked.push(n.name.clone());
                        }
                        parts.retain(|p| matches!(p, Part::Always(..)));
                        if parts.is_empty() {
                            return Ok(());
                        }
                    }
                    let (mut n_always, mut n_inits, mut n_actions, mut n_temporal) = (0, 0, 0, 0);
                    for part in parts {
                        match part {
                            Part::Always(name, p) => {
                                let e = top(p)?;
                                if level(&e) > Level::State {
                                    return Err(liveness());
                                }
                                prop_parts.push(PropPart::Always { name, expr: e });
                                n_always += 1;
                            }
                            Part::Init(name, p) => {
                                let e = top(p)?;
                                if level(&e) > Level::State {
                                    return Err(liveness());
                                }
                                prop_parts.push(PropPart::Init {
                                    property: n.name.clone(),
                                    name,
                                    expr: e,
                                });
                                n_inits += 1;
                            }
                            Part::Action(name, a) => {
                                let e = top(a)?;
                                if level(&e) > Level::Action {
                                    return Err(liveness());
                                }
                                prop_parts.push(PropPart::Action { name, expr: e });
                                n_actions += 1;
                            }
                            Part::Live(a) => {
                                prop_parts.push(PropPart::Live {
                                    property: n.name.clone(),
                                    expr: top(a)?,
                                });
                                n_temporal += 1;
                            }
                            Part::Opaque { name, whole, ast } => {
                                let expr = Box::new(top(ast)?);
                                opaque_asts.push((ast, prop_parts.len()));
                                prop_parts.push(PropPart::Opaque {
                                    property: n.name.clone(),
                                    name,
                                    whole,
                                    expr,
                                });
                                n_temporal += 1;
                            }
                        }
                    }
                    if !has_opaque {
                        let mut how = Vec::new();
                        if n_always > 0 {
                            how.push("[]P checked as an invariant");
                        }
                        if n_inits > 0 {
                            how.push("state predicate checked on the initial states");
                        }
                        if n_actions > 0 {
                            how.push("[][A]_v checked on every step");
                        }
                        if n_temporal > 0 {
                            how.push("temporal formula checked over the state graph");
                        }
                        notes.push(format!("PROPERTY {n}: {}", how.join(", ")));
                    }
                    Ok(())
                })();
                fields.properties.push(StartupStep::Property(
                    reference(n, id),
                    start..prop_parts.len(),
                ));
                schedule(&mut fields.properties, result);
            }
            if !unchecked.is_empty() {
                notes.push(format!(
                    "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
                    unchecked.join(", ")
                ));
            }
            if !opaque_asts.is_empty() {
                for (d, op) in loader.defs.iter().zip(ops) {
                    loader.record_prop_meta(
                        &d.body,
                        &op.body,
                        &mut prop_locs,
                        &mut prop_call_names,
                    );
                }
                for (ast, idx) in opaque_asts {
                    if let PropPart::Opaque { expr, .. } = &prop_parts[idx] {
                        loader.record_prop_meta(ast, expr, &mut prop_locs, &mut prop_call_names);
                    }
                }
            }

            for (field, names, steps, exprs, max, step) in [
                (
                    CfgField::Constraint,
                    &cfg.constraints,
                    &mut fields.constraints,
                    &mut constraints.state,
                    Level::State,
                    StartupStep::Constraint as fn(_, _) -> _,
                ),
                (
                    CfgField::ActionConstraint,
                    &cfg.action_constraints,
                    &mut fields.action_constraints,
                    &mut constraints.action,
                    Level::Action,
                    StartupStep::ActionConstraint,
                ),
            ] {
                for n in names {
                    let Some(Some(id)) = schedule(steps, predicate(field, n)) else {
                        continue;
                    };
                    let kept = match levels[id.index()] > max {
                        true => Err(unsupported(format!(
                            "the {} {n} exceeds {max} level",
                            field.cfg_word()
                        ))),
                        false => written(id),
                    }
                    .map(|expr| exprs.cfg(&n.name, expr))
                    .map_err(startup_error);
                    steps.push(step(reference(n, id), kept));
                    // TLC discards the binding even where startup folded the constraint to TRUE
                    schedule(
                        steps,
                        loader.constraint_keeps_bindings(field.cfg_word(), n, id, &cfg.possible),
                    );
                }
            }
            if let Some(n) = &cfg.rl_reward
                && let Some(id) = schedule(&mut fields.reward, read_field(CfgField::RlReward, n))
            {
                fields.reward.push(StartupStep::Reward(reference(n, id)));
            }
            if let Some(n) = &cfg.periodic
                && let Some(id) = schedule(&mut fields.periodic, read_field(CfgField::Periodic, n))
            {
                fields
                    .periodic
                    .push(StartupStep::Periodic(reference(n, id)));
            }
            let mut possible = Vec::new();
            for n in &cfg.possible {
                match read_field(CfgField::Possible, n) {
                    Ok(id) => {
                        possible.push(reference(n, id));
                        if possible.last().is_some_and(|r| r.level == Level::Temporal) {
                            fields
                                .possible
                                .push(StartupStep::ValidatePossible(std::mem::take(&mut possible)));
                            fields.possible.push(StartupStep::Fail(StartupError::Config(format!(
                                "The possible of {n} is equal to a temporal formula; only state- and action-level predicates are supported"
                            ))));
                            break;
                        }
                    }
                    Err(e) => {
                        fields
                            .possible
                            .push(StartupStep::ValidatePossible(std::mem::take(&mut possible)));
                        schedule::<()>(&mut fields.possible, Err(e));
                        break;
                    }
                }
            }
            possible_checks = if possible.is_empty() {
                None
            } else {
                let generated = loader.possible(&possible, &mut constraints);
                fields
                    .possible
                    .push(StartupStep::ValidatePossible(possible));
                let checks = schedule(&mut fields.possible, generated);
                let installation = loader
                    .plan
                    .generated_conflict()
                    .map_or(GeneratedModule::Installed, GeneratedModule::Refused);
                fields
                    .possible
                    .push(StartupStep::InstallPossible(installation));
                if !matches!(mode, LoadMode::Bfs | LoadMode::Finalized)
                    || opts.continue_search
                    || opts.simulate_mode
                    || opts.dfid.is_some()
                {
                    fields
                        .possible
                        .push(StartupStep::Fail(StartupError::Unsupported(
                            "the cfg's _POSSIBLE".into(),
                        )));
                }
                checks
            };
            view = cfg.view.as_ref().and_then(|n| {
                let id = schedule(&mut fields.view, read_field(CfgField::View, n))?;
                view_trace = opts.view_trace.map(|option| view::ViewTrace {
                    name: n.as_str().to_string(),
                    labels: view::labels(loader, id.index()),
                    diff: option.diff,
                });
                fields.view.push(StartupStep::View(reference(n, id)));
                if levels[id.index()] > Level::State {
                    fields
                        .view
                        .push(StartupStep::Fail(StartupError::Unsupported(format!(
                            "the VIEW {n}, which is not a state predicate"
                        ))));
                }
                schedule(&mut fields.view, written(id))
            });
            view_projection = view
                .as_ref()
                .map(|v| ViewProjection::analyze(v, ops, loader.var_names.len()))
                .unwrap_or_default();
            symmetry = cfg.symmetry.as_ref().and_then(|n| {
                let id = schedule(&mut fields.symmetry, read_field(CfgField::Symmetry, n))?;
                if levels[id.index()] > Level::Constant {
                    fields
                        .symmetry
                        .push(StartupStep::Fail(StartupError::Unsupported(format!(
                            "the SYMMETRY {n}, which is not constant"
                        ))));
                }
                fields
                    .symmetry
                    .push(StartupStep::Symmetry(reference(n, id)));
                schedule(&mut fields.symmetry, written(id))
            });
            // TLC does not reject an undefined or constant ALIAS when reading the cfg: if no
            // counterexample trace is printed the check passes, and when a trace is printed TLC
            // reports the alias error in `_ALIASEvalError` on each state (handled by the ALIAS pass).
            let cfg_op = |n: &cfg::Name| -> L<CfgOp> {
                Ok(CfgOp {
                    name: n.as_str().to_string(),
                    target: loader.cfg_target(n.as_str())?,
                })
            };
            alias = cfg.alias.as_ref().map(cfg_op).transpose()?;
            // TLC's depth-first checker looks up and evaluates none of the command line's
            command_checks = match opts.dfid {
                Some(_) => Vec::new(),
                None => opts
                    .command_checks
                    .iter()
                    .map(|c| loader.command_check(c, ops, body_location))
                    .collect::<L<Vec<_>>>()?,
            };
            // TLC loads the definitions but its depth-first checker never schedules postconditions
            let resolved_postconditions: Vec<CfgOp> =
                cfg.postconditions.iter().map(cfg_op).collect::<L<_>>()?;
            postconditions = if opts.dfid.is_some() {
                Vec::new()
            } else {
                resolved_postconditions
            };
            postcondition_locations = postconditions
                .iter()
                .map(|c| body_location(c.op()?))
                .collect();
            // the definitions TLC's finalizers evaluate, which reach whatever they call
            finalizer_roots = alias
                .iter()
                .chain(&postconditions)
                .filter_map(CfgOp::op)
                .chain(possible_checks.as_ref().map(|p| p.check))
                .chain(command_checks.iter().filter_map(ProgramCheck::op))
                .collect();
            // TLC does not reject a temporal-level NEXT at config load time (`SpecProcessor.processConfigInitAndNext`):
            // if Init yields no states or Next short-circuits before evaluating a temporal operator, TLC succeeds;
            // otherwise reaching `ExprKind::Temporal` at runtime raises `EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` (exit 75).

            for m in loader
                .modules
                .iter()
                .filter(|m| !loader.option_only.contains(&m.name))
            {
                // TLC's `Tool.checkAssumptions()` skips `AXIOM` statements (`!isAxiom[i]`).
                for a in m.assumes.iter().filter(|a| !a.is_axiom) {
                    let at = format!("{} of module {}", a.range, m.name);
                    let read = PassedOperators::expression(loader, &at, &a.expr, |_| {})?;
                    let expr = top(read.as_ref().unwrap_or(&a.expr))?;
                    assumes.push((at, expr));
                }
            }
            if next.is_none()
                && (opts.skip_liveness
                    || matches!(mode, LoadMode::Simulate { .. } | LoadMode::Conform))
                && !loader.var_names.is_empty()
            {
                fields.mode_error = Some(StartupError::Unsupported(
                    "a missing Next outside full breadth-first checking".into(),
                ));
            }
        }

        let Resolved {
            loader,
            orig_index,
            copies,
            const_names,
            fresh_names,
            applied,
            threaded_aliases,
            subst_boundary_calls,
            java_operators,
            locations,
            ops,
            cache_plan,
            ..
        } = self;

        Ok(Checked {
            loader,
            orig_index,
            copies,
            const_names,
            fresh_names,
            applied,
            threaded_aliases,
            subst_boundary_calls,
            java_operators,
            locations,
            ops,
            cache_plan,
            fields,
            invariants,
            init,
            next,
            init_sources,
            fingerprint_source,
            spec_checks,
            spec_action,
            spec_split,
            spec_init_names,
            spec_next_name,
            fairness,
            prop_parts,
            prop_locs,
            prop_call_names,
            check_locations,
            constraints,
            possible_checks,
            view,
            view_trace,
            view_projection,
            symmetry,
            alias,
            command_checks,
            postconditions,
            postcondition_locations,
            finalizer_roots,
            assumes,
            notes,
        })
    }
}
