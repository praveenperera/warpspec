//! Stage 2 of [`Loader::finish`]: resolving all operator bodies into HIR, checking dropped
//! definitions, and computing operator levels, effects, and cache plans

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpDef, OpId, VarId};
use warpspec_sema::level::{Level, LevelSemantics};
use warpspec_sema::plan::WrittenReads;
use warpspec_sema::resolve::{
    AppliedParameters, FreshScopes, Globals, References, Resolver, Scope,
};
use warpspec_sema::scopes::Unkept;
use warpspec_sema::shadow::STANDARD;
use warpspec_syntax::lower::{self, Def};

use super::super::effects::{
    expr_calls_op, is_draw_bi, is_effect_bi, makes_strings_bi, op_effectful, op_makes_strings,
    op_read_vars, op_unevaluated, op_volatile, reaches_expr, refuse_effectful_let_inst_subs,
};
use super::super::{
    L, Loader, distinct_declarations, locations, mentions, refused_reference, unsupported,
};
use super::index::{Indexed, Substitution};
use crate::eval::{CachePlan, MemoShape};

/// Output of stage 2 (`resolve`), consumed by stage 3 (`check`)
pub(super) struct Resolved<'a> {
    pub(super) loader: Loader<'a>,
    pub(super) orig_index: HashMap<String, OpId>,
    pub(super) copies: Vec<Substitution>,
    pub(super) op_params: Vec<Vec<u32>>,
    pub(super) natives: HashMap<OpId, BuiltinId>,
    pub(super) const_names: Vec<String>,
    pub(super) fresh_scopes: FreshScopes,
    pub(super) fresh_names: Vec<String>,
    pub(super) applied: AppliedParameters,
    pub(super) java_operators: HashSet<OpId>,
    pub(super) locations: RefCell<locations::Locations>,
    pub(super) as_written: RefCell<WrittenReads>,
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
    pub(super) fn resolve(self, fresh: &Unkept<'_>) -> L<Resolved<'a>> {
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
            loader.check_dropped(&g, &ops)?;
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
        let effectful = op_effectful(&ops);
        let makes_strings = op_makes_strings(&ops, &loader.interner);
        let read_vars = op_read_vars(&ops);
        let total_vars = loader.var_names.len();
        let mut cache_plan: Vec<CachePlan> = vec![CachePlan::default(); ops.len()];
        let mut rec_dom_owners: Vec<Option<OpId>> = vec![None; ops.len()];
        let rec_fns: Vec<bool> = ops
            .iter()
            .enumerate()
            .map(|(i, op)| {
                if matches!(op.body.kind, ExprKind::FuncCons(..))
                    && let Some(&app_id) =
                        loader
                            .index
                            .get(&format!("{}{}", op.name, lower::FUNCTION_APP))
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
            // and `TRUE`/`FALSE` are `Bool`, which SANY represents as `OpApplNode` and folds)
            let keepable = op.params.is_empty()
                && !v
                && !op.body.is_bare_literal()
                && i < loader.defs.len()
                && !loader.statement(i)
                && !copy_ids.contains(&OpId::from_index(i))
                && !java_clean_ids.contains(&OpId::from_index(i))
                && (loader.copied[i] || !fresh.contains(&loader.origins[i].0))
                // no definition holds what an instance substitutes, so its effects wait for a use
                && !(effectful[i] && loader.substitutions.contains(&op.name));
            op.startup = warpspec_sema::evaluation::Startup::of(l, keepable, op.rec_fn);
            op.startup_reads_state = (op.startup.keeps_value() || op.startup.keeps_domain())
                && sany_levels[i] > Level::Constant;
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
                && loader.substitutions.contains(&op.name);
            // A pure state-level 0-arg set-building operator that depends only on a proper
            // subset of state variables (e.g. `totalOpOrder` depending only on `opQ`) can
            // safely memoize its last value by those variables' identities.
            if !cache_plan[i].subst
                && !op.constant
                && !op.rec_fn
                && op.params.is_empty()
                && i < loader.defs.len()
                && !effectful[i]
                && !makes_strings[i]
                && l == Level::State
                && !read_vars[i].is_empty()
                && read_vars[i].len() < total_vars
                && let Some(shape) = MemoShape::of(&op.body.kind)
            {
                cache_plan[i].state_memo = Some((read_vars[i].iter().copied().collect(), shape));
            }
        }
        for op in &mut ops {
            refuse_effectful_let_inst_subs(&mut op.body, &effectful);
        }
        // where TLC reads a definition it keeps a value for as written all the same
        let mut as_written = WrittenReads::default();
        for (i, op) in ops.iter().enumerate() {
            let source = match i.checked_sub(loader.defs.len()) {
                Some(copy) => specials[copy].0.index(),
                None => i,
            };
            loader.written_reads(source, &op.body, &ops, &effectful, fresh, &mut as_written);
        }
        Ok(Resolved {
            loader,
            orig_index,
            copies,
            op_params,
            natives,
            const_names,
            fresh_scopes,
            fresh_names,
            applied,
            java_operators,
            locations: RefCell::new(locations),
            as_written: RefCell::new(as_written),
            ops,
            levels,
            effectful,
            cache_plan,
        })
    }
}

impl Loader<'_> {
    /// Records in `out` the calls `e`, a part of the definition `site`, makes of definitions
    /// startup keeps values for that TLC reads as written there
    pub(super) fn written_reads(
        &self,
        site: usize,
        e: &Expr,
        ops: &[OpDef],
        effectful: &[bool],
        unkept: &Unkept<'_>,
        out: &mut WrittenReads,
    ) {
        if let ExprKind::Call(id, args) = &e.kind
            && args.is_empty()
            && ops[id.index()].startup.keeps_value()
            && self.reads_as_written(site, id.index(), unkept)
        {
            out.add(e.id(), *id, effectful[id.index()]);
        }
        e.each_child(&mut |c| self.written_reads(site, c, ops, effectful, unkept, out));
    }

    /// Whether the definition `site` reads the definition `callee` as written: what an instance
    /// substitutes, and what the module that wrote `site` reads so by the name it has there
    fn reads_as_written(&self, site: usize, callee: usize, unkept: &Unkept<'_>) -> bool {
        let Some(name) = self.defs.get(callee).map(|d| &d.name) else {
            return false;
        };
        if self.substitutions.contains(name) {
            return true;
        }
        if !self.copied[site] {
            return false;
        }
        let (home, written) = &self.origins[site];
        let (module, original) = &self.origins[callee];
        // a copy names what its module names by one prefix; a definition of that module itself
        // keeps its name even where the copy was renamed apart
        let local = match module == home {
            true => Some(original.as_str()),
            false => (self.defs[site].name.strip_suffix(written.as_str()))
                .and_then(|prefix| name.strip_prefix(prefix)),
        };
        local.is_some_and(|local| unkept.reads_as_written(home, local))
    }
    /// Refuses a spec whose startup would show a definition of `dropped`: TLC computes each
    /// without parameters at startup whether the spec uses it or not, and one that prints,
    /// draws, makes a string or reaches what the interpreter does not evaluate does more there
    /// than hold a value nothing reads. `g` resolves the definitions compiled into `ops`
    fn check_dropped(&self, g: &Globals<'_>, ops: &[OpDef]) -> L<()> {
        if self.dropped.is_empty() {
            return Ok(());
        }
        let shows = |e: &Expr| {
            matches!(e.kind, ExprKind::Unsupported(_))
                || matches!(&e.kind, ExprKind::Builtin(bi, _)
                    if is_effect_bi(bi) || is_draw_bi(bi) || makes_strings_bi(bi, &self.interner))
        };
        // a name two definitions share is compiled as the kept one, and counted as the dropped
        // one by its spelling, since a use may mean either
        let either = HashMap::new();
        let g = Globals {
            ambiguous: &either,
            ..*g
        };
        let compile = |d: &Def, om: &str, on: &str| {
            let params: Vec<u32> = d.op_arity.iter().map(|&n| n as u32).collect();
            warpspec_sema::resolve::java_def_body(g.library, om, on, &params, true)
                .or_else(|| Resolver::new(&g).def(d).ok())
        };
        // the kept definitions using such a name were compiled to a refusal
        let recompiled: HashMap<usize, Option<Expr>> = self
            .defs
            .iter()
            .enumerate()
            .filter(|(_, d)| self.dropped.iter().any(|(_, x)| mentions(&d.body, &x.name)))
            .map(|(i, d)| {
                let (om, on) = &self.origins[i];
                (i, compile(d, om, on))
            })
            .collect();
        let dropped: Vec<(&Def, Option<Expr>)> = self
            .dropped
            .iter()
            .map(|(mi, d)| {
                let (om, on) = warpspec_sema::scoped::written_as(&self.modules[*mi], d);
                (&**d, compile(d, &om, &on))
            })
            .collect();
        let mut hit = vec![false; ops.len()];
        let mut shown: HashSet<&str> = HashSet::new();
        loop {
            let mut changed = false;
            let reaches = |body: Option<&Expr>, hit: &[bool]| {
                body.is_none_or(|e| reaches_expr(e, hit, shows))
            };
            let names = |d: &Def, shown: &HashSet<&str>| shown.iter().any(|n| mentions(&d.body, n));
            for (i, op) in ops
                .iter()
                .enumerate()
                .filter(|(i, _)| !hit[*i])
                .collect::<Vec<_>>()
            {
                let body = recompiled.get(&i).map_or(Some(&op.body), Option::as_ref);
                if reaches(body, &hit) || self.defs.get(i).is_some_and(|d| names(d, &shown)) {
                    hit[i] = true;
                    changed = true;
                }
            }
            for (d, body) in &dropped {
                if !shown.contains(d.name.as_str())
                    && (reaches(body.as_ref(), &hit) || names(d, &shown))
                {
                    shown.insert(&d.name);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        match self.dropped.iter().find(|(mi, d)| {
            d.params.is_empty()
                && shown.contains(d.name.as_str())
                && !self.is_statement(&self.modules[*mi], d)
        }) {
            Some((_, d)) => Err(unsupported(format!(
                "{}, one of which may show what startup computes of it",
                distinct_declarations(&d.name)
            ))),
            None => Ok(()),
        }
    }
}
