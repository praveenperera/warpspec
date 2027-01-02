//! Stage 2 of [`Loader::finish`]: resolving all operator bodies into HIR, checking dropped
//! definitions, and computing operator levels, effects, and cache plans

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpDef, OpId, VarId};
use warpspec_sema::level::{Level, LevelSemantics};
use warpspec_sema::resolve::{
    AppliedParameters, FreshScopes, Globals, References, Resolver, Scope,
};
use warpspec_sema::shadow::STANDARD;
use warpspec_syntax::lower;

use super::super::effects::{
    expr_calls_op, is_draw_bi, is_effect_bi, op_effectful, op_makes_strings, op_read_vars,
    op_unevaluated, op_volatile, ops_reaching, refuse_effectful_let_inst_subs,
};
use super::super::{L, Loader, distinct_declarations, locations, refused_reference};
use super::index::{Indexed, Substitution};
use crate::eval::{CachePlan, MemoShape, PredicatePlan};
use crate::reach::computed_at_startup;
use crate::tlc_eval::Detached;

/// Output of stage 2 (`resolve`), consumed by stage 3 (`check`)
pub(super) struct Resolved<'a> {
    pub(super) loader: Loader<'a>,
    pub(super) orig_index: HashMap<String, OpId>,
    pub(super) copies: Vec<Substitution>,
    pub(super) op_params: Vec<Vec<u32>>,
    pub(super) op_wrapped: Vec<bool>,
    pub(super) natives: HashMap<OpId, BuiltinId>,
    pub(super) const_names: Vec<String>,
    pub(super) fresh_scopes: FreshScopes,
    pub(super) fresh_names: Vec<String>,
    pub(super) applied: AppliedParameters,
    pub(super) java_operators: HashSet<OpId>,
    pub(super) locations: RefCell<locations::Locations>,
    pub(super) ops: Vec<OpDef>,
    pub(super) levels: Vec<Level>,
    pub(super) effectful: Vec<bool>,
    pub(super) cache_plan: Vec<CachePlan>,
}

impl Resolved<'_> {
    pub(super) fn globals(&self) -> Globals<'_> {
        Globals {
            references: &self.loader.references,
            library: &self.loader.standard.library,
            table_arity_errors: &self.loader.table_arity_errors,
            cfg_overrides: &self.loader.cfg_overrides,
            ops: &self.loader.index,
            op_params: &self.op_params,
            op_wrapped: &self.op_wrapped,
            ambiguous: &self.loader.ambiguous,
            natives: &self.natives,
            skipped: &self.loader.skipped,
            interner: &self.loader.interner,
            names: &self.loader.names,
            fresh: &self.fresh_scopes,
            applied: &self.applied,
        }
    }
}

impl<'a> Indexed<'a> {
    pub(super) fn resolve(self) -> L<Resolved<'a>> {
        let Indexed {
            loader,
            orig_index,
            orig_len,
            copy_ids,
            copies,
            has_op_override,
            java_index,
            java_clean_ids,
            op_params,
            op_wrapped,
            natives,
            const_names,
            fresh_scopes,
            specials,
            fresh_names,
        } = self;
        let var_ids: HashMap<String, VarId> = loader
            .vars
            .iter()
            .map(|(n, &i)| (n.clone(), VarId::from_index(i as usize)))
            .collect();
        let empty_cfg_overrides: HashSet<(Option<String>, String)> = HashSet::new();
        // the Java helpers read their modules' text, which no cfg binding changes
        let java_refs = References::new(var_ids);
        let applied = AppliedParameters::default();
        let mut locations = locations::Locations::default();
        let java_operators: HashSet<OpId>;
        let mut ops: Vec<OpDef>;
        {
            let java_g = Globals {
                references: &java_refs,
                library: &loader.standard.library,
                table_arity_errors: &loader.table_arity_errors,
                cfg_overrides: &empty_cfg_overrides,
                ops: &java_index,
                op_params: &op_params,
                op_wrapped: &op_wrapped,
                ambiguous: &loader.ambiguous,
                natives: &natives,
                skipped: &loader.skipped,
                interner: &loader.interner,
                names: &loader.names,
                fresh: &fresh_scopes,
                applied: &applied,
            };
            let g = Globals {
                references: &loader.references,
                library: &loader.standard.library,
                table_arity_errors: &loader.table_arity_errors,
                cfg_overrides: &loader.cfg_overrides,
                ops: &loader.index,
                op_params: &op_params,
                op_wrapped: &op_wrapped,
                ambiguous: &loader.ambiguous,
                natives: &natives,
                skipped: &loader.skipped,
                interner: &loader.interner,
                names: &loader.names,
                fresh: &fresh_scopes,
                applied: &applied,
            };
            // the operators TLC computes in Java, their copies included
            java_operators = (0..loader.defs.len())
                .chain(specials.iter().map(|(id, _)| id.index()))
                .enumerate()
                .filter(|&(_, id)| {
                    let (module, name) = &loader.origins[id];
                    let arity = lower::pinst::written_arity(&loader.defs[id]);
                    warpspec_sema::overrides::installed(module, name, arity)
                })
                .map(|(i, _)| OpId::from_index(i))
                .collect();
            // each definition, then each copy an instance's ENABLED reads its variables apart in
            let compiled = (0..loader.defs.len())
                .map(|id| (id, None))
                .chain(specials.iter().map(|(id, f)| (id.index(), Some(f.clone()))));
            ops = compiled
                .map(|(id, apart): (usize, Option<Scope>)| -> L<OpDef> {
                    let (d, (om, on), params) =
                        (&loader.defs[id], &loader.origins[id], &op_params[id]);
                    let mut uses_cfg_replace =
                        loader.replaced_defs.contains_key(&OpId::from_index(id));
                    let use_java_g = has_op_override
                        && (java_clean_ids.contains(&OpId::from_index(id))
                            || (id < orig_len
                                && !copy_ids.contains(&OpId::from_index(id))
                                && (STANDARD.contains(&om.as_str())
                                    || loader.standard.library.contains(om))
                                && warpspec_sema::overrides::bypasses_body(
                                    om,
                                    on,
                                    loader.defs[id].params.len(),
                                )));
                    let globals = if use_java_g { &java_g } else { &g };
                    let body = match warpspec_sema::resolve::java_def_body(
                        globals.library,
                        om,
                        on,
                        params,
                        true,
                    ) {
                        Some(body) => body,
                        None if let Some(n) = loader.unloaded.get(&OpId::from_index(id)) => {
                            Expr::unsupported(distinct_declarations(n))
                        }
                        None => {
                            let mut c = match apart {
                                Some(f) => Resolver::primed_apart(globals, f),
                                None => Resolver::new(globals),
                            };
                            let e = c.def(d).map_err(refused_reference)?;
                            if !use_java_g {
                                uses_cfg_replace |= c.used_replace();
                            }
                            e
                        }
                    };
                    if let Some(parsed) = loader.parsed.get(om) {
                        locations::record(
                            parsed,
                            on,
                            &d.body,
                            &body,
                            &mut Vec::new(),
                            &mut locations,
                        );
                    }
                    let read_once = warpspec_sema::resolve::read_once(&body, params);
                    let recursive = d.in_recursive;
                    let library = loader.library_def(OpId::from_index(id));
                    Ok(OpDef {
                        name: d.name.clone(),
                        params: params.clone(),
                        literal_body: warpspec_sema::overrides::StartupLiteral::of(&d.body)
                            .is_some(),
                        written_operands: warpspec_sema::resolve::written_operands(d),
                        read_once,
                        body,
                        constant: false,
                        startup: Default::default(),
                        startup_reads_state: false,
                        least_level: 0,
                        uses_cfg_replace,
                        recursive,
                        library,
                        rec_fn: false,
                        rec_dom_owner: None,
                    })
                })
                .collect::<L<_>>()?;
        }
        // the level of a body that reaches what the interpreter does not compile, such as an
        // INSTANCE it does not expand, is SANY's, by which TLC tells what it computes at
        // startup; any other body shows its level
        let unevaluated = op_unevaluated(&ops);
        for (i, op) in ops.iter_mut().enumerate() {
            if unevaluated[i] {
                op.least_level = op.least_level.max(loader.sany_level(i));
            }
        }
        let levels = crate::level::op_levels(&ops, LevelSemantics::TlcBound);
        let sany_levels = crate::level::op_levels(&ops, LevelSemantics::SanyLexical);
        let volatile = op_volatile(&ops);
        let recomputed_shows = ops_reaching(&ops, |bi| is_effect_bi(bi) || is_draw_bi(bi));
        let effectful = op_effectful(&ops);
        let makes_strings = op_makes_strings(&ops, &loader.interner);
        let read_vars = op_read_vars(&ops);
        let total_vars = loader.var_names.len();
        let mut cache_plan: Vec<CachePlan> = vec![CachePlan::default(); ops.len()];
        let mut rec_dom_owners: Vec<Option<OpId>> = vec![None; ops.len()];
        // a copy reading variables apart applies what the definition it copies does
        let written = |i: usize| match i.checked_sub(loader.defs.len()) {
            Some(special) => specials[special].0,
            None => OpId::from_index(i),
        };
        let rec_fns: Vec<bool> = ops
            .iter()
            .enumerate()
            .map(|(i, op)| {
                if matches!(op.body.kind, ExprKind::FuncCons(..))
                    && let Some(app_id) = loader.application(written(i))
                    && (expr_calls_op(&ops[app_id.index()].body, app_id)
                        || expr_calls_op(&ops[app_id.index()].body, OpId::from_index(i)))
                {
                    if i < loader.defs.len() && !copy_ids.contains(&(OpId::from_index(i))) {
                        rec_dom_owners[app_id.index()] = Some(OpId::from_index(i));
                    }
                    true
                } else {
                    false
                }
            })
            .collect();
        for (i, ((op, &l), &v)) in ops.iter_mut().zip(&levels).zip(&volatile).enumerate() {
            op.rec_fn = rec_fns[i];
            op.rec_dom_owner = rec_dom_owners[i];
            op.constant = l == Level::Constant;
            // a copy reading variables apart is never computed at startup, as TLC computes
            // the definition it copies; a recursive function definition (`OPCODE_rfs`) builds
            // a lazy `FcnLambdaValue` at startup in TLC, evaluating its domain once without
            // eagerly computing its entries. A body that is a bare numeral or string is a
            // `NumeralNode` or `StringNode`, not an `OpApplNode`, so `SpecProcessor.processConstantDefns`
            // leaves it as an `OpDefNode` rather than folding it into `defns` (`-3` is `Neg`
            // and `TRUE`/`FALSE` are `Bool`, which SANY represents as `OpApplNode` and folds).
            // One copy stands for each of those TLC leaves every use to compute, where
            // computing it again shows nothing
            let keepable = op.params.is_empty()
                && !v
                && !op.body.is_bare_literal()
                && i < loader.defs.len()
                && !loader.statement(i)
                && !copy_ids.contains(&OpId::from_index(i))
                && !java_clean_ids.contains(&OpId::from_index(i))
                && (loader.turns[i].is_some() || (loader.copied[i] && !recomputed_shows[i]));
            op.startup = warpspec_sema::evaluation::Startup::of(l, keepable, op.rec_fn);
            op.startup_reads_state = computed_at_startup(op) && sany_levels[i] > Level::Constant;
            cache_plan[i].substitution = loader.substitutions.contains(&op.name);
            // a substitution by a variable, or by a constant, costs less to read than to keep
            cache_plan[i].subst = !op.constant
                && op.params.is_empty()
                && i < loader.defs.len()
                && !effectful[i]
                && !matches!(
                    op.body.kind,
                    ExprKind::Var(_)
                        | ExprKind::Primed(_)
                        | ExprKind::Fresh(_)
                        | ExprKind::Lit(_)
                        | ExprKind::Const(_)
                )
                && cache_plan[i].substitution;
            let plan = &mut cache_plan[i];
            if plan.subst
                || op.rec_fn
                || !op.params.is_empty()
                || i >= loader.defs.len()
                || effectful[i]
                || makes_strings[i]
            {
                continue;
            }
            let reads = &read_vars[i];
            plan.predicate = match l {
                Level::Constant
                    if reads.is_empty() && !java_operators.contains(&OpId::from_index(i)) =>
                {
                    PredicatePlan::Once(Vec::new())
                }
                Level::State if !reads.is_empty() && reads.len() < total_vars => {
                    let vars: Vec<_> = reads.iter().copied().collect();
                    plan.state_memo =
                        MemoShape::of(&op.body.kind).map(|shape| (vars.clone(), shape));
                    PredicatePlan::PassedStates(vars)
                }
                Level::Constant | Level::State | Level::Action | Level::Temporal => {
                    PredicatePlan::Every
                }
            };
        }
        let wrapped = |id: OpId| op_wrapped.get(id.index()).copied().unwrap_or(false);
        if let Some(detached) = Detached::new(&ops, &[], wrapped) {
            for (i, plan) in cache_plan.iter_mut().enumerate() {
                plan.context = detached.context_use(OpId::from_index(i));
            }
        }
        for op in &mut ops {
            refuse_effectful_let_inst_subs(&mut op.body, &effectful);
        }
        Ok(Resolved {
            loader,
            orig_index,
            copies,
            op_params,
            op_wrapped,
            natives,
            const_names,
            fresh_scopes,
            fresh_names,
            applied,
            java_operators,
            locations: RefCell::new(locations),
            ops,
            levels,
            effectful,
            cache_plan,
        })
    }
}
