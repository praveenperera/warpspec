//! Stage 3 of [`Loader::finish`]: resolving cfg fields (`INVARIANT`, `SPECIFICATION`/`INIT`/`NEXT`,
//! `PROPERTY`, constraints, `_POSSIBLE`, `VIEW`, `SYMMETRY`, `ALIAS`, `POSTCONDITION`, `ASSUME`)
//! in TLC's lookup order

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpDef, OpId};
use warpspec_sema::level::Level;
use warpspec_sema::plan::{
    BehaviorRequest, BehaviorSelection, CfgOp, ConfigError, ConfigFault, ConfigField,
    ConfigReference, ConfigSteps, GeneratedModule, RootTarget, Selection, StartupError,
    StartupStep, Uncounted,
};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::resolve::{AppliedParameters, Resolver};
use warpspec_syntax::cfg::{self, Config};
use warpspec_syntax::lower::{self, Ast};

use super::super::effects::{
    expr_reaches, is_effect_bi, op_effects, refuse_effectful_let_inst_subs,
};
use super::super::passed_operators::PassedOperators;
use super::super::possible::{PossibleChecks, ProgramCheck};
use super::super::program::{InitSource, LoadMode, PropPart, SpecConstant, SpecEntry};
use super::super::spec_close::{ClosedBinding, ClosedPart};
use super::super::spec_scope::{SpecItem, SpecPart, SpecParts};
use super::super::spec_walk::Part;
use super::super::{
    Held, L, Loader, Options, RootName, locations, refused_reference, unsupported, view,
};
use super::index::Substitution;
use super::resolve::Resolved;
use crate::check::{SpecError, Stop};
use crate::constraints::WrittenConstraints;
use crate::eval::{CachePlan, PredicatePlan};

/// Takes what the entry `selection` reads, or leaves its failure at the exact position where TLC
/// would read it
fn read<T>(fields: &mut ConfigSteps, selection: &Selection, result: L<T>) -> Option<T> {
    match result {
        Ok(t) => Some(t),
        Err(stop) => {
            fields.fail(selection.clone(), startup_error(stop));
            None
        }
    }
}

/// A loading error as startup raises it
fn startup_error(stop: Stop) -> StartupError {
    match stop {
        Stop::Config(m) => StartupError::Config(m),
        Stop::ConstantCheck { message } => StartupError::ConstantCheck(message),
        Stop::Spec(SpecError::Generated(m)) => StartupError::GeneratedModule(m),
        Stop::Unsupported(m) => StartupError::Unsupported(m),
        Stop::UncountedPossible(by) => StartupError::UncountedPossible(by),
        other => unreachable!("non-loading error {other:?}"),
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
    pub(super) java_operators: HashSet<OpId>,
    pub(super) locations: RefCell<locations::Locations>,
    pub(super) ops: Vec<OpDef>,
    pub(super) cache_plan: Vec<CachePlan>,
    pub(super) fields: ConfigSteps,
    pub(super) invariants: Vec<(String, Expr)>,
    pub(super) init: Option<Expr>,
    pub(super) next: Option<Expr>,
    pub(super) init_sources: Vec<InitSource>,
    pub(super) spec_checks: Vec<SpecConstant>,
    pub(super) spec_action: Option<Ast>,
    pub(super) spec_split: Option<Expr>,
    pub(super) spec_init_names: Option<Vec<String>>,
    pub(super) last_init: Option<SpecEntry>,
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

struct Behavior {
    init: Option<Expr>,
    next: Option<Expr>,
    init_sources: Vec<InitSource>,
    spec_checks: Vec<SpecConstant>,
    spec_action: Option<Ast>,
    spec_split: Option<Expr>,
    spec_init_names: Option<Vec<String>>,
    last_init: Option<SpecEntry>,
    spec_next_name: Option<String>,
    fairness: Vec<Expr>,
}

struct Properties {
    prop_parts: Vec<PropPart>,
    prop_locs: HashMap<ExprId, String>,
    prop_call_names: HashMap<ExprId, String>,
    notes: Vec<String>,
}

struct Identity {
    view: Option<Expr>,
    view_trace: Option<view::ViewTrace>,
    view_projection: ViewProjection,
    symmetry: Option<Expr>,
}

struct Finalizers {
    alias: Option<CfgOp>,
    command_checks: Vec<ProgramCheck>,
    postconditions: Vec<CfgOp>,
    postcondition_locations: Vec<Option<String>>,
    finalizer_roots: Vec<OpId>,
}

impl<'a> Resolved<'a> {
    pub(super) fn check(mut self, cfg: &Config, opts: &Options, mode: LoadMode) -> L<Checked<'a>> {
        let mut fields = ConfigSteps::default();
        let mut check_locations = HashMap::new();
        let invariants = self.invariants(cfg, &mut fields, &mut check_locations);
        let Behavior {
            init,
            next,
            init_sources,
            spec_checks,
            spec_action,
            spec_split,
            spec_init_names,
            last_init,
            spec_next_name,
            fairness,
        } = self.behavior(cfg, &mut fields, &mut check_locations);
        let Properties {
            prop_parts,
            prop_locs,
            prop_call_names,
            notes,
        } = self.properties(cfg, opts, next.is_some(), &mut fields);
        let mut constraints = self.constraints(cfg, &mut fields, &mut check_locations);
        self.callbacks(cfg, &mut fields);
        let possible_checks = self.possible(cfg, opts, mode, &mut fields, &mut constraints);
        let Identity {
            view,
            view_trace,
            view_projection,
            symmetry,
        } = self.identity(cfg, opts, &mut fields, &mut check_locations);
        let Finalizers {
            alias,
            command_checks,
            postconditions,
            postcondition_locations,
            finalizer_roots,
        } = self.finalizers(cfg, opts, possible_checks.as_ref())?;
        let assumes = self.assumptions()?;
        if next.is_none() && mode == LoadMode::Conform && !self.loader.var_names.is_empty() {
            fields.mode_error = Some(StartupError::Unsupported(
                "trace conformance without a Next".into(),
            ));
        }
        let Resolved {
            loader,
            orig_index,
            copies,
            const_names,
            fresh_names,
            applied,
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
            java_operators,
            locations,
            ops,
            cache_plan,
            fields,
            invariants,
            init,
            next,
            init_sources,
            spec_checks,
            spec_action,
            spec_split,
            spec_init_names,
            last_init,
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

    fn resolve(&self, a: &Ast) -> L<Expr> {
        let mut e = Resolver::new(&self.globals())
            .top(a)
            .map_err(refused_reference)?;
        refuse_effectful_let_inst_subs(&mut e, &self.effectful);
        Ok(e)
    }

    fn record(&self, a: &Ast, e: &Expr) {
        let loader = &self.loader;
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
                &mut self.locations.borrow_mut(),
            );
        }
    }

    fn top(&self, a: &Ast) -> L<Expr> {
        let e = self.resolve(a)?;
        self.record(a, &e);
        Ok(e)
    }

    fn closed(&self, part: &ClosedPart<'_>) -> L<Expr> {
        let whole = self.resolve(&part.ast)?;
        let mut e = &whole;
        for binding in &part.around {
            let ExprKind::Let(group, body) = &e.kind else {
                break;
            };
            match binding {
                ClosedBinding::Let(defs) => {
                    for (d, l) in defs.iter().zip(&group.defs) {
                        self.record(&d.body, &l.body);
                    }
                }
                ClosedBinding::Argument(arg) => {
                    for d in &group.defs {
                        self.record(arg, &d.body);
                    }
                }
            }
            e = body;
        }
        if let Some(source) = part.source {
            self.record(source, e);
        }
        Ok(whole)
    }

    fn evaluated(&self, effects: &[bool], part: ClosedPart<'_>) -> L<Expr> {
        let e = self.closed(&part)?;
        let mut at = &e;
        for _ in &part.around {
            let ExprKind::Let(group, body) = &at.kind else {
                break;
            };
            if group
                .defs
                .iter()
                .any(|d| expr_reaches(&d.body, effects, is_effect_bi))
            {
                return self.closed(&part.each_use());
            }
            at = body;
        }
        Ok(e)
    }

    fn level(&self, e: &Expr) -> Level {
        crate::level::bound(&self.ops, e, &None)
    }

    /// The definition `field`'s entry `n` selects, whose refusal takes its place in `fields`
    fn select(
        &self,
        fields: &mut ConfigSteps,
        field: ConfigField,
        n: &cfg::Name,
    ) -> Option<Selection> {
        fields.select(field, n, self.target(n).map_err(startup_error))
    }

    /// What TLC's root table holds for the cfg's name `n`
    fn target(&self, n: &cfg::Name) -> L<RootTarget> {
        let loader = &self.loader;
        Ok(match loader.root_name(n.as_str())? {
            RootName::Definition(op, d) if d.params.is_empty() => RootTarget::Definition {
                op,
                level: loader.original_level(n.as_str(), op),
            },
            RootName::Definition(..) => RootTarget::Parameterized,
            RootName::Value(Held { is_true, shown }) => RootTarget::Value { is_true, shown },
            RootName::Undefined if loader.proof => RootTarget::Skipped,
            RootName::Undefined => RootTarget::Undefined,
        })
    }

    fn body_location(&self, id: OpId) -> Option<String> {
        let (m, n) = self.loader.origins.get(id.index())?;
        lower::body_location(self.loader.parsed.get(m)?, n)
    }

    // TLC evaluates the written body of a folded definition at a cfg predicate site.
    // Ordinary calls retain their definition, including recursive domains.
    fn written(&self, id: OpId, check_locations: &mut HashMap<ExprId, String>) -> L<Expr> {
        let loader = &self.loader;
        let expr = if self.ops[id.index()].startup.keeps_value() {
            self.top(&loader.defs[id.index()].body)?
        } else {
            Expr::with_reference(
                ExprKind::Call(id, Vec::new()),
                warpspec_sema::resolve::root_reference(loader.defs[id.index()].is_wrapped()),
            )
        };
        if let Some(at) = self.body_location(id) {
            check_locations.insert(expr.id(), at);
        }
        Ok(expr)
    }

    fn invariants(
        &mut self,
        cfg: &Config,
        fields: &mut ConfigSteps,
        check_locations: &mut HashMap<ExprId, String>,
    ) -> Vec<(String, Expr)> {
        let mut invariants = Vec::new();
        for n in &cfg.invariants {
            let Some(selection) = self.select(fields, ConfigField::Invariant, n) else {
                continue;
            };
            let id = selection.op();
            let written = self.written(id, check_locations);
            if let Some(expr) = read(fields, &selection, written) {
                fields.schedule(selection, StartupStep::Invariant);
                match &mut self.cache_plan[id.index()].predicate {
                    PredicatePlan::Once(sites) => sites.push(expr.id()),
                    PredicatePlan::PassedStates(_) | PredicatePlan::Every => {}
                }
                invariants.push((n.name.clone(), expr));
            }
        }
        invariants
    }

    fn behavior(
        &self,
        cfg: &Config,
        fields: &mut ConfigSteps,
        check_locations: &mut HashMap<ExprId, String>,
    ) -> Behavior {
        let loader = &self.loader;
        let ops = &self.ops;
        let locations = &self.locations;
        let mut spec_checks = Vec::new();
        let mut init_sources = Vec::new();
        let mut fairness = Vec::new();
        let mut spec_init_names: Option<Vec<String>> = None;
        let mut last_init = None;
        let mut spec_next_name: Option<String> = None;
        let mut spec_action = None;
        let mut spec_split = None;
        let mut selected_init = None;
        let (init, next) = match fields.request_behavior(cfg) {
            BehaviorRequest::Specification(s) => 'spec: {
                let Some(selection) = self.select(fields, ConfigField::Specification, s) else {
                    break 'spec (None, None);
                };
                fields.schedule(selection.clone(), |r| {
                    StartupStep::Behavior(BehaviorSelection::Specification(r))
                });
                let d = &loader.defs[selection.op().index()];
                let effects = op_effects(ops);
                let behavior = (|| {
                    let SpecParts {
                        items,
                        next,
                        fair,
                        invalid,
                    } = loader.spec_parts(d)?;
                    fairness = fair
                        .iter()
                        .map(|p| self.evaluated(&effects, loader.close_part(p)?))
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
                            // `spec_conjunct` already bounded it at SANY's level, which leaves
                            // out an argument its operator never uses
                            let e = self.evaluated(&effects, loader.close_part(p)?)?;
                            locations.borrow_mut().unwrap_predicate(&e);
                            last_init = match p.global_name() {
                                Some(n) => loader.def_spec_entry(&n),
                                None => locations
                                    .borrow()
                                    .predicate(&e)
                                    .map(SpecEntry::unnamed_init),
                            };
                            Ok(e)
                        })
                        .collect::<L<Vec<_>>>()?;
                    let init = match inits.len() {
                        0 | 1 => inits.pop(),
                        _ => Some(Expr::new(ExprKind::And(inits))),
                    };
                    let next = next.map(|p| loader.close_action(&p)).transpose()?;
                    let action = next.as_ref().map(|(p, _)| self.closed(p)).transpose()?;
                    if let Some((p, reached)) = next {
                        spec_action = Some(p.ast);
                        spec_split = reached.as_ref().map(|a| self.resolve(a)).transpose()?;
                    }

                    Ok((init, action))
                })();
                read(fields, &selection, behavior).unwrap_or_default()
            }
            BehaviorRequest::Predicates { init, next } => {
                let init = init.and_then(|n| {
                    let selection = self.select(fields, ConfigField::Init, n)?;
                    fields.schedule(selection.clone(), |r| {
                        StartupStep::Behavior(BehaviorSelection::Init(r))
                    });
                    let id = selection.op();
                    init_sources.extend(loader.init_source(&loader.defs[id.index()].body));
                    spec_init_names = Some(vec![n.name.clone()]);
                    last_init = loader.def_spec_entry(&n.name);
                    let init = read(fields, &selection, self.written(id, check_locations));
                    selected_init = Some(selection);
                    init
                });
                let next = next.and_then(|n| {
                    let selection = self.select(fields, ConfigField::Next, n)?;
                    let id = selection.op();
                    fields.schedule(selection, |r| {
                        StartupStep::Behavior(BehaviorSelection::Next(r))
                    });
                    spec_next_name = Some(n.name.clone());
                    // the action splitter needs the declaration to name its actions and
                    // indexes its written body directly, without evaluating this call
                    Some(Expr::with_reference(
                        ExprKind::Call(id, Vec::new()),
                        warpspec_sema::resolve::root_reference(
                            loader.defs[id.index()].is_wrapped(),
                        ),
                    ))
                });
                (init, next)
            }
            BehaviorRequest::Conflicting | BehaviorRequest::Absent => (None, None),
        };
        // an explicit INIT has no next state. Let evaluation report a primed read
        // only if the initial predicate reaches it
        if let Some(selection) = selected_init
            && init.as_ref().is_some_and(|i| self.level(i) > Level::Action)
        {
            fields.fail(
                selection,
                StartupError::Unsupported("a temporal initial predicate".into()),
            );
        }
        Behavior {
            init,
            next,
            init_sources,
            spec_checks,
            spec_action,
            spec_split,
            spec_init_names,
            last_init,
            spec_next_name,
            fairness,
        }
    }

    fn properties(
        &self,
        cfg: &Config,
        opts: &Options,
        has_next: bool,
        fields: &mut ConfigSteps,
    ) -> Properties {
        let loader = &self.loader;
        let ops = &self.ops;
        let mut notes = Vec::new();
        let mut prop_parts = Vec::new();
        let mut prop_locs = HashMap::new();
        let mut prop_call_names = HashMap::new();
        let mut unchecked = Vec::new();
        let mut opaque_asts: Vec<(&Ast, usize)> = Vec::new();
        for n in &cfg.properties {
            let Some(selection) = self.select(fields, ConfigField::Property, n) else {
                continue;
            };
            let d = &loader.defs[selection.op().index()];
            let start = prop_parts.len();
            let result = (|| {
                let liveness = || {
                    unsupported(format!(
                        "the PROPERTY {n}, which conjoins more than []P, [][A]_v and state predicates"
                    ))
                };
                let mut parts = Vec::new();
                loader.safety_parts(n.as_str(), &d.body, &mut parts, 0)?;
                let has_opaque = parts.iter().any(|p| matches!(p, Part::Opaque { .. }));
                if opts.skip_liveness && !has_opaque {
                    // only []P stays checked, as an invariant; initial, action and temporal
                    // conjuncts are left to a check with liveness on, as the compiled tier does
                    if parts.iter().any(|p| !matches!(p, Part::Always(..))) {
                        unchecked.push(n.name.clone());
                    }
                    // without a Next, startup still has to refuse the conjuncts that need one
                    parts.retain(|p| match p {
                        Part::Always(..) => true,
                        Part::Init(..) => false,
                        Part::Action(..) | Part::Live(..) | Part::Opaque { .. } => !has_next,
                    });
                    if parts.is_empty() {
                        return Ok(());
                    }
                }
                let (mut n_always, mut n_inits, mut n_actions, mut n_temporal) = (0, 0, 0, 0);
                for part in parts {
                    match part {
                        Part::Always(name, p) => {
                            let e = self.top(p)?;
                            if self.level(&e) > Level::State {
                                return Err(liveness());
                            }
                            prop_parts.push(PropPart::Always { name, expr: e });
                            n_always += 1;
                        }
                        Part::Init(name, p) => {
                            let e = self.top(p)?;
                            if self.level(&e) > Level::State {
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
                            let e = self.top(a)?;
                            if self.level(&e) > Level::Action {
                                return Err(liveness());
                            }
                            prop_parts.push(PropPart::Action { name, expr: e });
                            n_actions += 1;
                        }
                        Part::Live(a) => {
                            prop_parts.push(PropPart::Live {
                                property: n.name.clone(),
                                expr: self.top(a)?,
                            });
                            n_temporal += 1;
                        }
                        Part::Opaque { name, ast } => {
                            let expr = Box::new(self.top(ast)?);
                            opaque_asts.push((ast, prop_parts.len()));
                            prop_parts.push(PropPart::Opaque {
                                property: n.name.clone(),
                                name,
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
            fields.schedule(selection.clone(), |r| {
                StartupStep::Property(r, start..prop_parts.len())
            });
            read(fields, &selection, result);
        }
        if !unchecked.is_empty() {
            notes.push(format!(
                "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
                unchecked.join(", ")
            ));
        }
        if !opaque_asts.is_empty() {
            for (d, op) in loader.defs.iter().zip(ops) {
                loader.record_prop_meta(&d.body, &op.body, &mut prop_locs, &mut prop_call_names);
            }
            for (ast, idx) in opaque_asts {
                if let PropPart::Opaque { expr, .. } = &prop_parts[idx] {
                    loader.record_prop_meta(ast, expr, &mut prop_locs, &mut prop_call_names);
                }
            }
        }
        Properties {
            prop_parts,
            prop_locs,
            prop_call_names,
            notes,
        }
    }

    fn constraints(
        &self,
        cfg: &Config,
        fields: &mut ConfigSteps,
        check_locations: &mut HashMap<ExprId, String>,
    ) -> WrittenConstraints {
        let loader = &self.loader;
        let levels = &self.levels;
        let mut constraints = WrittenConstraints::default();
        for (field, names, exprs, max, step) in [
            (
                ConfigField::Constraint,
                &cfg.constraints,
                &mut constraints.state,
                Level::State,
                StartupStep::Constraint as fn(_, _) -> _,
            ),
            (
                ConfigField::ActionConstraint,
                &cfg.action_constraints,
                &mut constraints.action,
                Level::Action,
                StartupStep::ActionConstraint,
            ),
        ] {
            for n in names {
                let Some(selection) = self.select(fields, field, n) else {
                    continue;
                };
                let id = selection.op();
                let kept = match levels[id.index()] > max {
                    true => Err(unsupported(format!(
                        "the {} {n} exceeds {max} level",
                        field.keyword()
                    ))),
                    false => self.written(id, check_locations),
                }
                .map(|expr| exprs.cfg(&n.name, expr))
                .map_err(startup_error);
                fields.schedule(selection.clone(), |r| step(r, kept));
                // TLC discards the binding even where startup folded the constraint to TRUE
                read(
                    fields,
                    &selection,
                    loader.constraint_keeps_bindings(field.keyword(), n, id, &cfg.possible),
                );
            }
        }
        constraints
    }

    fn callbacks(&self, cfg: &Config, fields: &mut ConfigSteps) {
        for (field, name, step) in [
            (
                ConfigField::Reward,
                &cfg.rl_reward,
                StartupStep::Reward as fn(_) -> _,
            ),
            (ConfigField::Periodic, &cfg.periodic, StartupStep::Periodic),
        ] {
            if let Some(n) = name
                && let Some(selection) = self.select(fields, field, n)
            {
                fields.schedule(selection, step);
            }
        }
    }

    /// The cfg's `_POSSIBLE` entries with the last one's selection, none where there are none or
    /// one is refused
    fn possible_entries(
        &self,
        cfg: &Config,
        fields: &mut ConfigSteps,
    ) -> Option<(Vec<ConfigReference>, Selection)> {
        let mut entries = Vec::new();
        let mut last = None;
        for n in &cfg.possible {
            let selection = self.select(fields, ConfigField::Possible, n)?;
            fields.schedule(selection.clone(), |r| {
                entries.push(r.clone());
                StartupStep::ValidatePossible(vec![r])
            });
            if selection.level() == Level::Temporal {
                let message = format!(
                    "The possible of {n} is equal to a temporal formula; only state- and action-level predicates are supported"
                );
                let error = ConfigError::new(ConfigFault::HasValue, message);
                fields.fail(selection, StartupError::Config(error));
                return None;
            }
            last = Some(selection);
        }
        Some((entries, last?))
    }

    fn possible(
        &self,
        cfg: &Config,
        opts: &Options,
        mode: LoadMode,
        fields: &mut ConfigSteps,
        constraints: &mut WrittenConstraints,
    ) -> Option<PossibleChecks> {
        let loader = &self.loader;
        let (possible, last) = self.possible_entries(cfg, fields)?;
        // DFID never checks the final counts. Its workers may not exist when
        // tracking first reads their registers, so refuse only if reached
        let generated = if opts.dfid.is_some() {
            let mut tracking = WrittenConstraints::default();
            let result = loader.possible(&possible, &mut tracking);
            for (source, target) in [
                (tracking.state, &mut constraints.state),
                (tracking.action, &mut constraints.action),
            ] {
                if source.tracks() {
                    target.tracking("_POSSIBLE", None, Expr::unsupported("the cfg's _POSSIBLE"));
                }
            }
            result.map(|_| None)
        } else {
            loader.possible(&possible, constraints).map(Some)
        };
        let checks = read(fields, &last, generated);
        let installation = loader
            .plan
            .generated_conflict()
            .map_or(GeneratedModule::Installed, GeneratedModule::Refused);
        fields
            .possible
            .push(StartupStep::InstallPossible(installation));
        let uncounted = match mode {
            LoadMode::Conform => Some(Uncounted::Conform),
            LoadMode::Bfs | LoadMode::Finalized | LoadMode::Simulate { .. } => match opts.walk {
                Some(walk) => Some(walk.uncounted()),
                None if matches!(mode, LoadMode::Simulate { .. }) => Some(Uncounted::Simulate),
                None if opts.continue_search => Some(Uncounted::Continue),
                None if opts.dfid.is_some() && !loader.var_names.is_empty() => {
                    Some(Uncounted::Dfid)
                }
                None => None,
            },
        };
        if let Some(by) = uncounted {
            fields.fail(last, StartupError::UncountedPossible(by));
        }
        checks.flatten()
    }

    fn identity(
        &self,
        cfg: &Config,
        opts: &Options,
        fields: &mut ConfigSteps,
        check_locations: &mut HashMap<ExprId, String>,
    ) -> Identity {
        let loader = &self.loader;
        let levels = &self.levels;
        let ops = &self.ops;
        let mut view_trace = None;
        let view = cfg.view.as_ref().and_then(|n| {
            let selection = self.select(fields, ConfigField::View, n)?;
            let id = selection.op();
            view_trace = opts.view_trace.map(|option| view::ViewTrace {
                name: n.as_str().to_string(),
                labels: view::labels(loader, id.index()),
                diff: option.diff,
            });
            fields.schedule(selection.clone(), StartupStep::View);
            if levels[id.index()] > Level::State {
                let why = format!("the VIEW {n}, which is not a state predicate");
                fields.fail(selection.clone(), StartupError::Unsupported(why));
            }
            read(fields, &selection, self.written(id, check_locations))
        });
        let view_projection = view
            .as_ref()
            .map(|v| ViewProjection::analyze(v, ops, loader.var_names.len()))
            .unwrap_or_default();
        let symmetry = cfg.symmetry.as_ref().and_then(|n| {
            let selection = self.select(fields, ConfigField::Symmetry, n)?;
            let id = selection.op();
            if levels[id.index()] > Level::Constant {
                let why = format!("the SYMMETRY {n}, which is not constant");
                fields.fail(selection.clone(), StartupError::Unsupported(why));
            }
            fields.schedule(selection.clone(), StartupStep::Symmetry);
            read(fields, &selection, self.written(id, check_locations))
        });
        Identity {
            view,
            view_trace,
            view_projection,
            symmetry,
        }
    }

    fn finalizers(
        &self,
        cfg: &Config,
        opts: &Options,
        possible_checks: Option<&PossibleChecks>,
    ) -> L<Finalizers> {
        let loader = &self.loader;
        let ops = &self.ops;
        // TLC does not reject an undefined or constant ALIAS when reading the cfg: if no
        // counterexample trace is printed the check passes, and when a trace is printed TLC
        // reports the alias error in `_ALIASEvalError` on each state (handled by the ALIAS pass).
        let cfg_op = |n: &cfg::Name| -> L<CfgOp> {
            Ok(CfgOp {
                name: n.as_str().to_string(),
                target: loader.cfg_target(n.as_str())?,
            })
        };
        let alias = cfg.alias.as_ref().map(cfg_op).transpose()?;
        // TLC's depth-first checker looks up and evaluates none of the command line's
        let command_checks = match opts.dfid {
            Some(_) => Vec::new(),
            None => opts
                .command_checks
                .iter()
                .map(|c| loader.command_check(c, ops, |id| self.body_location(id)))
                .collect::<L<Vec<_>>>()?,
        };
        // TLC loads the definitions but its depth-first checker never schedules postconditions
        let resolved_postconditions: Vec<CfgOp> =
            cfg.postconditions.iter().map(cfg_op).collect::<L<_>>()?;
        let postconditions = if opts.dfid.is_some() {
            Vec::new()
        } else {
            resolved_postconditions
        };
        let postcondition_locations = postconditions
            .iter()
            .map(|c| self.body_location(c.op()?))
            .collect();
        // the definitions TLC's finalizers evaluate, which reach whatever they call
        let finalizer_roots = alias
            .iter()
            .chain(&postconditions)
            .filter_map(CfgOp::op)
            .chain(possible_checks.map(|p| p.check))
            .chain(command_checks.iter().filter_map(ProgramCheck::op))
            .collect();
        Ok(Finalizers {
            alias,
            command_checks,
            postconditions,
            postcondition_locations,
            finalizer_roots,
        })
    }

    fn assumptions(&self) -> L<Vec<(String, Expr)>> {
        let loader = &self.loader;
        let mut assumes = Vec::new();
        for m in loader
            .modules
            .iter()
            .filter(|m| !loader.option_only.contains(&m.name))
        {
            // TLC's `Tool.checkAssumptions()` skips `AXIOM` statements (`!isAxiom[i]`).
            for a in m.assumes.iter().filter(|a| !a.is_axiom) {
                let at = format!("{} of module {}", a.range, m.name);
                let read = PassedOperators::expression(loader, &at, &a.expr, |_| {})?;
                let expr = self.top(read.as_ref().unwrap_or(&a.expr))?;
                assumes.push((at, expr));
            }
        }
        Ok(assumes)
    }
}
