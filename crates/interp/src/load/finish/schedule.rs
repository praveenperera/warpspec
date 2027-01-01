//! Stage 4 of [`Loader::finish`]: scheduling TLC's startup sequence and refusing startup
//! file-write orderings that diverge from TLC

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::binding::{LookupSite, Meaning, Source};
use warpspec_sema::evaluation::{Constructor, DefinitionSlot};
use warpspec_sema::hir::{BuiltinId, ConstId, Expr, ExprId, ExprKind, OpDef, OpId};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::plan::{
    CfgOp, ConfigError, ConfigFault, ConstantSubstitution, DefinitionSite, Destination, ModuleWalk,
    StartupError, StartupPlan, StartupStep, SubstituteFailure,
};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::resolve::AppliedParameters;
use warpspec_syntax::cfg::Config;
use warpspec_syntax::lower::Ast;

use super::super::effects::{
    is_draw_bi, op_effects, op_makes_strings, op_repeat_shows, op_unevaluated, ops_reaching,
    ops_reaching_expr,
};
use super::super::possible::{POSSIBLE_MODULE, PossibleChecks, ProgramCheck};
use super::super::program::{InitSource, PropPart, SpecConstant, SpecEntry};
use super::super::{L, Loader, Options, locations, unsupported, view};
use super::checks::Checked;
use super::index::Substitution;
use crate::constraints::WrittenConstraints;
use crate::eval::CachePlan;
use crate::reach::Reached;
use crate::value::holds_unsorted;

/// A bound that needs no early evaluation, including a named enumeration or interval
fn listed_bound<'a>(mut set: &'a Expr, ops: &'a [OpDef]) -> bool {
    for _ in 0..=ops.len() {
        let ExprKind::Call(id, args) = &set.kind else {
            return Constructor::listed_bound(set);
        };
        let op = &ops[id.index()];
        if !args.is_empty() || op.recursive || op.rec_fn {
            return false;
        }
        set = &op.body;
    }
    false
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum FunctionUse {
    #[default]
    Unseen,
    KeysOnly,
    Escapes,
}

impl FunctionUse {
    fn record(e: &Expr, uses: &mut [Self]) {
        match &e.kind {
            ExprKind::App(target, keys)
                if let ExprKind::Call(id, args) = &target.kind
                    && args.is_empty() =>
            {
                if uses[id.index()] == Self::Unseen {
                    uses[id.index()] = Self::KeysOnly;
                }
                for key in keys {
                    Self::record(key, uses);
                }
            }
            _ => {
                if let ExprKind::Call(id, _) | ExprKind::OpRef(id) = e.kind {
                    uses[id.index()] = Self::Escapes;
                }
                e.each_child(&mut |child| Self::record(child, uses));
            }
        }
    }
}

/// Definitions that can create or observe a shared lambda before search
fn shared_functions(ops: &[OpDef], uses: &[FunctionUse]) -> Vec<bool> {
    // for Make(S) == [x \in S |-> ...], classify the actual S at each call
    let mut parameters = HashMap::new();
    let mut constructors = HashSet::new();
    for (index, op) in ops.iter().enumerate() {
        if uses[index] == FunctionUse::KeysOnly
            && op.constant
            && !op.startup_reads_state
            && op.params.is_empty()
            && matches!(op.body.kind, ExprKind::FuncCons(..))
        {
            // Application alone needs the bound and entry, not a shared graph.
            // Keep walking both: nested functions may escape as return values.
            constructors.insert(op.body.id());
        }
        // the Java method lists its result, so the source constructor never makes a lambda
        if let ExprKind::Builtin(BuiltinId::BagMethod(BagCheck::Set), args) = &op.body.kind {
            constructors.insert(args.last().expect("Bags source body").id());
        }
        if let ExprKind::FuncCons(binds, _) = &op.body.kind
            && let [bind] = binds.as_slice()
            && let ExprKind::Local(slot) = bind.set.kind
            && slot.depth == 0
            && op.params.get(slot.idx as usize) == Some(&0)
        {
            constructors.insert(op.body.id());
            parameters.insert(OpId::from_index(index), slot.idx as usize);
        }
    }
    // the walk still visits constructor bodies and every actual, including nested lambdas
    ops_reaching_expr(ops, |e| match &e.kind {
        ExprKind::FuncCons(binds, _) => {
            !constructors.contains(&e.id()) && binds.iter().any(|b| !listed_bound(&b.set, ops))
        }
        ExprKind::Call(id, args) => parameters
            .get(id)
            .is_some_and(|&index| args.get(index).is_none_or(|set| !listed_bound(set, ops))),
        ExprKind::OpRef(id) => parameters.contains_key(id),
        _ => false,
    })
}

struct StartupDefinitions<'a> {
    orig_index: &'a HashMap<String, OpId>,
    ops: &'a [OpDef],
    copies: &'a [Substitution],
    uses: &'a [FunctionUse],
}

/// What TLC's startup computes in a definition's place ([`Loader::startup_target`])
#[derive(Clone, Copy, Debug)]
enum StartupTarget {
    /// Nothing: the cfg gives the definition a value
    Valued,
    /// The definition itself
    Own,
    /// The written definition a replacement binds, whose value TLC keeps on that definition
    /// while each replaced use invokes its body anew
    Invoked(OpId),
    /// A Java method's implementation or a table's helper, whose one value both names read
    Shared(OpId),
}

/// Output of stage 4 (`schedule`), consumed by stage 5 (`finalize`)
pub(super) struct Scheduled<'a> {
    pub(super) loader: Loader<'a>,
    pub(super) orig_index: HashMap<String, OpId>,
    pub(super) const_names: Vec<String>,
    pub(super) fresh_names: Vec<String>,
    pub(super) applied: AppliedParameters,
    pub(super) java_operators: HashSet<OpId>,
    pub(super) locations: RefCell<locations::Locations>,
    pub(super) ops: Vec<OpDef>,
    pub(super) cache_plan: Vec<CachePlan>,
    pub(super) startup: StartupPlan,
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

impl<'a> Checked<'a> {
    pub(super) fn schedule(self, cfg: &Config, opts: &Options) -> L<Scheduled<'a>> {
        let Checked {
            loader,
            orig_index,
            copies,
            const_names,
            fresh_names,
            applied,
            java_operators,
            locations,
            mut ops,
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
        } = self;

        let checked: Vec<&Expr> = init
            .iter()
            .chain(&next)
            .chain(&view)
            .chain(&symmetry)
            .chain(&fairness)
            .chain(&spec_split)
            .chain(invariants.iter().chain(&assumes).map(|(_, e)| e))
            .chain(prop_parts.iter().map(PropPart::expr))
            .chain(constraints.state.lowered())
            .chain(constraints.action.lowered())
            .collect();
        let named: Vec<OpId> = copies
            .iter()
            .map(|copy| copy.of)
            .chain(finalizer_roots.iter().copied())
            .chain(command_checks.iter().filter_map(ProgramCheck::op))
            .chain(possible_checks.iter().map(|possible| possible.check))
            .chain(alias.iter().chain(&postconditions).filter_map(CfgOp::op))
            .collect();
        // a definition that reads the state runs only where a check uses it, so one no check
        // reaches never sees a function another definition builds
        let runs_at_startup = |op: &&OpDef| {
            op.constant
                || op.recursive
                || op.rec_fn
                || op.startup_reads_state
                || op.startup.keeps_value()
                || op.startup.keeps_domain()
        };
        let reached = Reached::by_bodies(
            &ops,
            ops.iter()
                .filter(runs_at_startup)
                .map(|op| &op.body)
                .chain(named.iter().map(|id| &ops[id.index()].body))
                .chain(checked.iter().copied()),
        );
        let mut uses = vec![FunctionUse::Unseen; ops.len()];
        for (index, op) in ops.iter().enumerate() {
            if runs_at_startup(&op)
                || reached.holds(index)
                || named.iter().any(|id| id.index() == index)
            {
                FunctionUse::record(&op.body, &mut uses);
            }
        }
        for e in checked {
            FunctionUse::record(e, &mut uses);
        }
        for id in named {
            uses[id.index()] = FunctionUse::Escapes;
        }
        let walk = fields.ordered(ops.len(), alias.iter().chain(&postconditions));
        let startup = loader.startup(
            StartupDefinitions {
                orig_index: &orig_index,
                ops: &ops,
                copies: &copies,
                uses: &uses,
            },
            walk,
            &assumes,
            opts.seed.is_some(),
        )?;
        // TLC keeps the value of a definition reaching an effect only from the step of startup
        // that computes it, so one startup never computes is computed at each use instead of
        // holding the value its first use after startup gives
        let effects = op_effects(&ops);
        for (id, op) in ops.iter_mut().enumerate() {
            if op.startup.keeps_value()
                && effects[id]
                && !startup.storage.is_eager(OpId::from_index(id))
            {
                op.startup = warpspec_sema::evaluation::Startup::PerUse;
            }
        }
        // TLC computes a cfg substitution's definition once for it, then each definition
        // of each module in its own order, so a write happens once more, or in another
        // order, than the root module's order tier 0 follows
        let writes = ops_reaching(
            &ops,
            |bi| matches!(bi, BuiltinId::Java(j) if j.id().changes_files()),
        );
        if let Some(root) = loader.modules.last() {
            for step in &startup.steps {
                let id = match step {
                    StartupStep::Define(d, _) => d.op,
                    StartupStep::Substitute(c) => c.op,
                    _ => continue,
                };
                let (om, on) = &loader.origins[id.index()];
                if writes[id.index()] && *om != root.name {
                    return Err(unsupported(format!(
                        "{om}!{on}, a definition of another module than the root that writes a file at startup, which TLC computes in an order the interpreter does not reproduce"
                    )));
                }
            }
        }
        // a module-scoped `<-`, the root's own module included, computes its replacement at
        // startup in the replaced body's place too
        let mut scoped: Vec<(OpId, Meaning)> = loader
            .rebound
            .iter()
            .filter(|(_, r)| matches!(r.source, Source::Body(_)))
            .map(|(&id, r)| (id, r.meaning))
            .collect();
        scoped.sort_unstable_by_key(|(id, _)| id.index());
        for (replaced, meaning) in scoped {
            let by = match meaning {
                Meaning::Written(w) => loader.invocation(w),
                Meaning::Native(java) => loader.native_definition_named(java),
                Meaning::Own(_)
                | Meaning::Value(_)
                | Meaning::Table(_)
                | Meaning::Variable(_)
                | Meaning::Absent => None,
            };
            if let Some(id) = by
                && writes[id.index()]
            {
                let (m, x) = &loader.origins[replaced.index()];
                let by = &loader.defs[id.index()].name;
                return Err(unsupported(format!(
                    "the cfg's {x} <-[{m}] {by}, where {by} writes a file, which TLC computes at startup in the replaced body's place as well as for the definition"
                )));
            }
        }
        if let Some(n) = &cfg.symmetry
            && loader
                .index
                .get(&n.name)
                .is_some_and(|&id| writes[id.index()])
        {
            return Err(unsupported(format!(
                "the SYMMETRY {}, which writes a file, and which TLC computes again for the symmetry after startup",
                n.name
            )));
        }

        Ok(Scheduled {
            loader,
            orig_index,
            const_names,
            fresh_names,
            applied,
            java_operators,
            locations,
            ops,
            cache_plan,
            startup,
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
}

impl Loader<'_> {
    /// What TLC's startup computes in the place of the definition `id`, by the binding TLC's
    /// lookup reads for it where its module wrote it
    fn startup_target(&self, id: OpId) -> StartupTarget {
        let Some(r) = self.rebound.get(&id) else {
            return StartupTarget::Own;
        };
        match r.meaning {
            Meaning::Value(_) | Meaning::Table(_) => StartupTarget::Valued,
            Meaning::Written(w) => StartupTarget::Invoked(self.written_ops[&w].ordinary),
            Meaning::Native(java) => match self.native_definition_named(java) {
                Some(e) if self.defs[e.index()].params.is_empty() => StartupTarget::Shared(e),
                _ => StartupTarget::Valued,
            },
            Meaning::Own(_) | Meaning::Variable(_) | Meaning::Absent => StartupTarget::Own,
        }
    }

    /// TLC's startup over `ops` (see [`StartupPlan`]), where `copies` are the cfg's substitutions
    /// for declared constants, each definition computed in the place [`Self::startup_target`]
    /// gives. TLC computes a module's substitutions in the order of SANY's
    /// table of names, which neither the spec nor the cfg sets, so two of a module's that
    /// print, set a register or make a string are refused, as their order shows. It computes
    /// one for a constant an extended module declares again for each module extending it, so
    /// one that shows when computed again there is refused too ([`op_repeat_shows`]): one
    /// that only reads files a spec that never changes one (`assumes` being its ASSUMEs)
    /// reads gives the same value each time, and tier 0 computes it once
    fn startup(
        &self,
        definitions: StartupDefinitions<'_>,
        mut walk: ModuleWalk,
        assumes: &[(String, Expr)],
        seeded: bool,
    ) -> L<StartupPlan> {
        let StartupDefinitions {
            orig_index,
            ops,
            copies,
            uses,
        } = definitions;
        let effects = op_effects(ops);
        let makes_strings = op_makes_strings(ops, &self.interner);
        let repeat_shows = op_repeat_shows(ops, assumes, seeded, &makes_strings);
        let shows = |id: OpId| effects[id.index()] || makes_strings[id.index()];
        // a definition that draws is computed in its place too, as the search refuses a draw
        let draws = ops_reaching(ops, is_draw_bi);
        // a constant can retain a lambda or observe it before another definition converts
        // it. Settle both in declaration order, before a worker can copy a pending fold
        let functions = shared_functions(ops, uses);
        // a cfg value TLC has yet to sort is sorted by the first definition to read its
        // order, used or not
        let unsorted: Vec<bool> = self.const_table.iter().map(holds_unsorted).collect();
        let sorts = ops_reaching_expr(
            ops,
            |e| matches!(e.kind, ExprKind::Const(c) if unsorted[c.index()]),
        );
        // a LET INSTANCE includes unused operator bodies. Run the definition at its
        // scheduled site and refuse only if evaluation actually reaches one
        let unevaluated = op_unevaluated(ops);
        let mut at = 0usize;
        // a replaced definition another module wrote runs its replacement once more at
        // startup, in that module's place, which the interpreter does not follow
        if let Some((name, module, by)) = self
            .plan
            .replaced_outside_root()
            .map(|(n, m, w)| (n, m, self.written_ops[&w].ordinary))
            .find(|&(_, _, by)| {
                let startup = ops[by.index()].startup;
                repeat_shows[by.index()] && (startup.keeps_value() || startup.keeps_domain())
            })
        {
            return Err(unsupported(format!(
                "the cfg replaces {name}, which {module} defines, by {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, and which TLC computes once more at startup for {module}",
                ops[by.index()].name
            )));
        }
        let root = self.modules.len().saturating_sub(1);
        let mut visits: Vec<_> = self.modules.iter().enumerate().collect();
        let order: HashMap<_, _> = self
            .plan
            .modules()
            .names()
            .enumerate()
            .map(|(i, n)| (n, i))
            .collect();
        // expanded inner modules retain their lexical order beside their enclosing module
        visits.sort_by_key(|(_, m)| order.get(m.name.as_str()).copied().unwrap_or(root));
        for (mi, m) in visits {
            // `_Possible` is TLC's built-in tracking module, loaded after startup when the cfg
            // names a `_POSSIBLE` predicate; its `LOCAL INSTANCE TLCExt` copies are never
            // startup-folded by TLC
            if m.name == POSSIBLE_MODULE {
                continue;
            }
            if seeded && m.independent_draws {
                return Err(unsupported(
                    "seeded RandomElement in a parameter-free INSTANCE needs TLC’s module-table startup order",
                ));
            }
            let failed = m.constants.iter().find_map(|name| {
                let site = LookupSite::Occurrence {
                    module: &m.name,
                    name,
                };
                let id = match self.plan.lookup(site).meaning {
                    Meaning::Value(c) => ConstId::from_index(c.index()),
                    Meaning::Table(t) => *self.table_values.get(&t)?,
                    _ => return None,
                };
                self.cfg_faults.constants.get(&id)
            });
            if let Some(message) = failed {
                walk.fail(StartupError::Raised(message.clone()));
                return Ok(walk.finish(self.plan.clone()));
            }
            let subs: Vec<&Substitution> = copies.iter().filter(|c| c.module == m.name).collect();
            if let [a, b, ..] = subs
                .iter()
                .filter(|c| shows(c.of))
                .collect::<Vec<_>>()
                .as_slice()
            {
                return Err(unsupported(format!(
                    "the cfg substitutes {} for the constant {} and {} for {}, which print, set TLC's registers or make strings, and which TLC computes in the order of SANY's table of names rather than the spec's or the cfg's",
                    a.by, a.constant, b.by, b.constant
                )));
            }
            for c in subs {
                let arity = self.defs[c.of.index()].params.len();
                if arity != c.arity {
                    walk.fail(StartupError::Config(ConfigError::new(ConfigFault::ReplacementArity, format!(
                        "The configuration file substitutes for {} with {} of different number of arguments.",
                        c.constant, c.by
                    ))));
                    return Ok(walk.finish(self.plan.clone()));
                }
                if arity != 0 {
                    continue;
                }
                if mi != root && repeat_shows[c.of.index()] {
                    return Err(unsupported(format!(
                        "the cfg substitutes {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, for the constant {} of the extended module {}, which TLC computes again for each module extending it",
                        c.by, c.constant, m.name
                    )));
                }
                walk.substitute(ConstantSubstitution {
                    at,
                    constant: c.constant.clone(),
                    by: c.by.clone(),
                    op: c.of,
                    on_failure: if !ops[c.of.index()].constant
                        || self.above_constant(&self.defs[c.of.index()].body)
                    {
                        SubstituteFailure::StopsCfg
                    } else {
                        SubstituteFailure::Dropped
                    },
                });
                at += 1;
            }
            for d in m.startup_defs() {
                let Some(&id) = orig_index.get(&d.name) else {
                    continue;
                };
                let loaded = self.rewritten.get(&id);
                let id = id.index();
                if !Arc::ptr_eq(d, loaded.unwrap_or(&self.defs[id])) {
                    continue;
                }
                // a theorem's or assumption's statement is no operator definition, which alone
                // TLC computes
                if self.homes[id] != Some(mi) || !d.params.is_empty() || self.statement(id) {
                    continue;
                }
                // a value the cfg gives the definition is what TLC holds for it, and a
                // replacement is computed in its place
                let target = self.startup_target(OpId::from_index(id));
                let effective = match target {
                    StartupTarget::Valued => None,
                    StartupTarget::Own => Some(OpId::from_index(id)),
                    StartupTarget::Invoked(e) | StartupTarget::Shared(e) => Some(e),
                };
                // TLC keeps a replacement's value on the replacing definition alone, so each
                // use of the replaced name computes that definition's written body anew,
                // printing again, where a Java method or a table keeps one value for both
                let replaced_by = match target {
                    StartupTarget::Shared(e) if e.index() != id => Some(e),
                    StartupTarget::Shared(_)
                    | StartupTarget::Valued
                    | StartupTarget::Own
                    | StartupTarget::Invoked(_) => None,
                };
                if let Some(e) = replaced_by.filter(|&e| shows(e)) {
                    return Err(unsupported(format!(
                        "the cfg replaces {} by a definition that prints, sets TLC's registers or makes strings ({}), which TLC computes anew at each use of {} while it keeps its first value",
                        d.name,
                        ops[e.index()].name,
                        d.name
                    )));
                }
                if let Some(e) = effective.filter(|&e| {
                    ops[e.index()].startup.keeps_value() || ops[e.index()].startup.keeps_domain()
                }) {
                    let needs_evaluation =
                        !self.standard.library.contains(&m.name) && unevaluated[e.index()];
                    let destination = if self
                        .root_definition(&ops[e.index()].name)
                        .is_some_and(|(id, _)| id == e)
                    {
                        Destination::DeclarationAndRoot
                    } else {
                        Destination::Declaration
                    };
                    walk.define(
                        DefinitionSite {
                            at,
                            op: e,
                            destination,
                            slot: DefinitionSlot::of(OpId::from_index(id), e),
                        },
                        shows(e)
                            || draws[e.index()]
                            || needs_evaluation
                            || functions[e.index()]
                            || sorts[e.index()],
                    );
                }
                at += 1;
            }
        }
        if let Some(message) = self.cfg_faults.constants.values().next() {
            return Err(unsupported(format!(
                "a cfg value of a constant no loaded module declares: {message}"
            )));
        }
        Ok(walk.finish(self.plan.clone()))
    }
}
