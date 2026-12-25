//! Stage 5 of [`Loader::finish`]: freezing names, metadata, effect/finalizer flags, and
//! assembling the final [`Program`]

use std::collections::HashSet;
use std::sync::Arc;

use warpspec_sema::binding::{Binding, DeclSource};
use warpspec_sema::hir::{BuiltinId, Expr, JavaNative, Ops};
use warpspec_sema::plan::{CheckPlan, ResolvedProgram};
use warpspec_syntax::cfg::{self, Config, Constant};
use warpspec_syntax::lower::Ast;

use super::super::effects::{expr_reaches, ops_reaching};
use super::super::options::{FinalizerOwner, Options};
use super::super::possible::ProgramCheck;
use super::super::program::{
    FrozenProgram, LoadMode, OnFull, Program, PropPart, SlotBound, SpecInfo,
};
use super::super::{L, Loader, bindings, sites, unsupported};
use super::schedule::Scheduled;
use crate::constraints::WrittenConstraints;
use crate::eval::OpCache;
use crate::value::Atom;

/// The model values a cfg value names, recording first-seen order for TLC's model indices
fn model_names(v: &cfg::Value, out: &mut HashSet<String>, order: &mut Vec<String>) {
    match v {
        cfg::Value::Model(m) => {
            if out.insert(m.clone()) {
                order.push(m.clone());
            }
        }
        cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => {
            xs.iter().for_each(|x| model_names(x, out, order));
        }
        cfg::Value::Int(_) | cfg::Value::Bool(_) | cfg::Value::Str(_) => {}
    }
}

impl Scheduled<'_> {
    pub(super) fn finalize(
        self,
        cfg: &Config,
        opts: &Options,
        mode: LoadMode,
        bindings: &bindings::Bindings<'_>,
    ) -> L<Program> {
        let Scheduled {
            loader,
            orig_index,
            const_names,
            fresh_names,
            applied,
            threaded_aliases,
            subst_boundary_calls,
            java_operators,
            locations,
            ops,
            cache_plan,
            startup,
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
        } = self;

        let mut model_values = HashSet::new();
        let mut model_order = Vec::new();
        for c in &cfg.constants {
            match c {
                Constant::Value { value, .. } => {
                    model_names(value, &mut model_values, &mut model_order);
                }
                Constant::Point { args, value, .. } => {
                    args.iter()
                        .for_each(|a| model_names(a, &mut model_values, &mut model_order));
                    model_names(value, &mut model_values, &mut model_order);
                }
                Constant::Replace { .. } => {}
            }
        }

        // every string the program states is named by now, and interned in the order TLC's
        // parser met it
        let names = loader.names.recorded();
        let atoms: Vec<Atom> = names.texts().map(|t| loader.interner.atom(t)).collect();
        // startup may still drop some, so what is decided here covers every one of them
        let lowered_constraints = || {
            let WrittenConstraints { state, action } = &constraints;
            state.lowered().chain(action.lowered())
        };
        let dumps_trace = command_checks
            .iter()
            .any(|c| matches!(c, ProgramCheck::TraceDump(_)));
        let sites = (opts.coverage || dumps_trace)
            .then(|| {
                let init = spec_init_names.as_ref().and_then(|names| names.first());
                let init = init.map(|n| {
                    loader
                        .written_definition(n)
                        .map_or_else(|| n.clone(), |id| loader.defs[id.index()].name.clone())
                });
                let root = loader.modules.last()?;
                Some(sites::Sites::new(&root.name, &loader.parsed, init))
            })
            .flatten();
        let spec_info = SpecInfo {
            inits: spec_init_names.and_then(|ns| {
                ns.iter()
                    .map(|n| loader.def_spec_entry(n))
                    .collect::<Option<Vec<_>>>()
            }),
            actions: spec_next_name.and_then(|n| {
                let (id, _) = loader.root_definition(&n)?;
                let body = &loader.defs[id.index()].body;
                // Only report a single unsplit action for built-in forms where `Tool.getActions`
                // emits one `Action(this, next, con, opDefNode)` without unwrapping (`Label`,
                // `Let`, `SubstIn`, user-defined op calls) or splitting (`\/`, `\E`).
                let unsplit = matches!(
                    body,
                    Ast::And(_)
                        | Ast::Unchanged(_)
                        | Ast::Not(_)
                        | Ast::If(..)
                        | Ast::Case(..)
                        | Ast::Quant(true, ..)
                        | Ast::BoxAction(..)
                        | Ast::Bool(_)
                        | Ast::Bin(
                            "=" | "#" | "\\in" | "\\notin" | "\\subseteq" | "=>" | "<=>" | "\\cdot",
                            _,
                            _
                        )
                );
                if !unsplit {
                    return None;
                }
                loader.def_spec_entry(&n).map(|e| vec![e])
            }),
            temporals: fairness.is_empty().then_some(Vec::new()),
            // Non-empty invariants/constraints may be dropped by TLC when constant-TRUE, and
            // constraint records use the full OpDefNode location rather than the body range,
            // so refuse non-empty queries rather than diverge from TLC.
            invariants: (cfg.invariants.is_empty()
                && !prop_parts
                    .iter()
                    .any(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            impliedinits: (!prop_parts
                .iter()
                .any(|p| matches!(p, PropPart::Init { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            impliedactions: (!prop_parts
                .iter()
                .any(|p| matches!(p, PropPart::Action { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            impliedtemporals: (!prop_parts
                .iter()
                .any(|p| matches!(p, PropPart::Live { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            variables: loader.var_names.is_empty().then_some(Vec::new()),
            actionconstraints: (constraints.action.lowered().next().is_none())
                .then_some(Vec::new()),
            constraints: (constraints.state.lowered().next().is_none()).then_some(Vec::new()),
        };

        let module_name = loader
            .modules
            .last()
            .expect("loaded root module")
            .name
            .clone();
        let java_ops = orig_index
            .iter()
            .filter_map(|(name, &id)| {
                let (m, on) = &loader.origins[id.index()];
                let op = warpspec_sema::level::JavaOp::in_module(m, on)?;
                Some((name.clone(), op))
            })
            .collect();
        let action_source = crate::action::split::Source {
            defs: loader.defs,
            spec: spec_action,
            written_defs: orig_index,
            variables: loader.vars.keys().cloned().collect(),
            java_ops,
            declared: loader
                .modules
                .iter()
                .flat_map(|m| m.constants.iter().cloned())
                .collect(),
            substituted: loader.substituted_copies,
            origins: loader
                .modules
                .iter()
                .flat_map(|m| {
                    m.origins
                        .iter()
                        .map(|(n, (_, original))| (n.clone(), original.clone()))
                })
                .collect(),
            // keyed by the lowered spelling the uses carry, naming the definition the `<-`
            // finally binds rather than the name it wrote, which may itself be bound
            replacements: bindings
                .plan
                .declarations()
                .iter()
                .filter(|(_, d)| d.source() == DeclSource::Replacement)
                .filter_map(|(_, d)| {
                    let Binding::Definition(w) = d.binding() else {
                        return None;
                    };
                    let by = bindings.plan.written().get(w).name();
                    Some((
                        bindings::lowered(d.name()).to_string(),
                        bindings::lowered(by).to_string(),
                    ))
                })
                .collect(),
        };
        let Loader {
            interner,
            var_names,
            const_table,
            ..
        } = loader;
        // the compiled tier's liveness pass checks initial-state and [][A]_v PROPERTIES on its
        // own graph and takes no --slots, so a bound on the plain table does not stop those runs
        let uses = crate::uses::Analysis::new(&ops, &names);
        let impure = |e: &Expr| !uses.expr(e).is_pure();
        let runtime = uses.any_op_impure()
            || init.iter().chain(&next).any(impure)
            || invariants.iter().any(|(_, e)| impure(e))
            || prop_parts
                .iter()
                .filter(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. }))
                .any(|p| impure(p.expr()))
            || lowered_constraints().any(impure);
        // the check always drives trace printing and post-search finalizers through one
        // schedule where its caller leaves them to it and its search stops at its first
        // failure, even with no ALIAS, `_POSSIBLE` or POSTCONDITION, so trace recovery prints
        // land in TLC's order around the error and behavior headers
        let named = alias.is_some() || !postconditions.is_empty() || possible_checks.is_some();
        if let (Some(trace), Some(body)) = (&view_trace, &view) {
            // a definition startup computed keeps the value it drew, which the row checks
            let u = uses.expr(body).without(crate::uses::Uses::DRAWS);
            if u.observable() || u.varies() {
                return Err(unsupported(format!(
                    "-view with the VIEW {}, whose value or effects depend on when TLC evaluates it to print a state",
                    trace.name
                )));
            }
            if trace.diff && alias.is_some() {
                return Err(unsupported("-view and -difftrace with an ALIAS"));
            }
        }
        let finalizes = match mode {
            // the TLC stream needs a display schedule for each continued trace
            LoadMode::Finalized => {
                !opts.continue_search
                    || named
                    || command_checks.iter().any(|c| c.op().is_some())
                    || opts.continue_policy
                        == warpspec_abi::check_order::ContinueExitPolicy::TlcLastRaise
            }
            LoadMode::Bfs => {
                !opts.continue_search && opts.finalizers == FinalizerOwner::Interpreter
            }
            LoadMode::Simulate { .. } | LoadMode::Conform => false,
        };
        let observe_counterexample = {
            // a walk that prints, writes, draws or reads what can change is one TLC's worker
            // makes visibly
            let observed = |e: &Expr| {
                let u = uses.expr(e);
                u.observable() || u.varies()
            };
            let walk = init.iter().chain(&next).chain(&view).any(observed);
            // the worker evaluates the ALIAS on its counterexample even with no POSTCONDITION;
            // without any named finalizer or printing walk, nothing observes the witness walk
            let finalizer = (finalizes && (named || !command_checks.is_empty()))
                || (mode != LoadMode::Finalized && opts.counterexample);
            warpspec_abi::trace_recovery::WorkerObservers::from_sources(finalizer, walk)
        };
        let uses_trace = {
            init.iter()
                .chain(&next)
                .chain(invariants.iter().map(|(_, e)| e))
                .chain(prop_parts.iter().map(PropPart::expr))
                .chain(lowered_constraints())
                .chain(&view)
                .chain(&fairness)
                .any(|e| uses.expr(e).any_of(crate::uses::Uses::TRACE))
        };
        let uses_pick_successor = {
            let leaf = |bi: &BuiltinId| matches!(bi, BuiltinId::Java(JavaNative::PickSuccessor));
            let hit = ops_reaching(&ops, leaf);
            init.iter()
                .chain(&next)
                .chain(invariants.iter().map(|(_, e)| e))
                .chain(prop_parts.iter().map(PropPart::expr))
                .chain(lowered_constraints())
                .chain(&view)
                .chain(&fairness)
                .any(|e| expr_reaches(e, &hit, leaf))
                // the ALIAS and POSTCONDITIONs read the fingerprint set the search left
                || finalizer_roots.iter().any(|op| hit[op.index()])
        };
        let uses_random_search = {
            let leaf = |bi: &BuiltinId| {
                matches!(
                    bi,
                    BuiltinId::Java(
                        JavaNative::RandomSubset
                            | JavaNative::RandomSetOfSubsets
                            | JavaNative::RandomSubsetSet
                    )
                )
            };
            let hit = ops_reaching(&ops, leaf);
            next.as_ref().is_some_and(|e| expr_reaches(e, &hit, leaf))
        };
        let on_full = match runtime || view.is_some() || symmetry.is_some() {
            true => OnFull::Stop,
            false => OnFull::EndOfLevel,
        };
        let slots = opts.slots.map(|max| SlotBound { max, on_full });
        let interned_at_load = interner.ranked();
        let replay_trace = named || view_trace.is_some();
        let frozen = FrozenProgram {
            module_name,
            cache_plan,
            action_source,
            fp: opts.fp,
            seed: opts.seed,
            simulation_seed: match mode {
                LoadMode::Simulate { seed } => seed,
                LoadMode::Bfs | LoadMode::Finalized | LoadMode::Conform => None,
            },
            workers: opts.workers,
            tlc_workers: opts.tlc_workers(),
            model_values,
            model_order,
            uses_trace,
            uses_random_search,
            spec_info,
            view_projection,
            view_trace,
            uses_pick_successor,
            interned_at_load,
            hir: ResolvedProgram {
                vars: var_names,
                fresh: fresh_names,
                ops: Ops::new(ops),
                consts: const_names,
                names,
                subst_boundary_calls: subst_boundary_calls.into_set(),
            },
            plan: CheckPlan {
                init,
                next,
                invariants,
                view,
                symmetry,
                fairness,
                assumes,
                startup,
                alias,
                postconditions,
            },
            init_sources,
            locations: locations.into_inner(),
            applied_parameters: applied.into_names(),
            threaded_aliases: threaded_aliases.into_set(),
            java_operators,
            has_specification: cfg.specification.is_some(),
            fingerprint_source,
            spec_checks,
            spec_split,
            prop_parts,
            prop_locs,
            check_locations,
            postcondition_locations,
            possible_checks,
            prop_call_names,
            skip_liveness: opts.skip_liveness,
            written_constraints: constraints,
            possible: !cfg.possible.is_empty(),
            replay_trace,
            uses,
            check_deadlock: cfg.check_deadlock() && !opts.no_deadlock,
            slots,
            after_assigned: opts.after_assigned,
            integers: opts.integers,
            max_set_size: opts.max_set_size,
            observe_counterexample,
            finalizes,
            coverage: opts.coverage,
            dump: opts.dump.clone(),
            command_checks,
            sites,
            continue_search: opts.continue_search.then_some(opts.continue_policy),
            simulate_mode: opts.simulate_mode,
            dfid: opts.dfid,
            jvm: opts.jvm.clone(),
            generate_spec_te: opts.generate_spec_te,
            tool_messages: opts.tool_messages,
            notes,
        };
        let caches = frozen.cache_plan.iter().map(OpCache::of).collect();
        Ok(Program {
            modules: Vec::new(),
            frozen: Arc::new(frozen),
            interner,
            atoms,
            caches,
            consts: const_table,
        })
    }
}
