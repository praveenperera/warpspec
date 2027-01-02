//! Stage 4 of [`Loader::finish`]: scheduling TLC's startup sequence and refusing startup
//! file-write orderings that diverge from TLC

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};

use warpspec_sema::binding::{LookupSite, Meaning, Source};
use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::hir::{ConstId, Expr, ExprId, OpDef, OpId};
use warpspec_sema::plan::{
    CfgOp, ConfigError, ConfigFault, ConstantSubstitution, DefinitionSite, Destination, ModuleWalk,
    StartupError, StartupPlan, StartupStep, SubstituteFailure,
};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::resolve::AppliedParameters;
use warpspec_sema::scopes::StartupTurn;
use warpspec_syntax::cfg::Config;
use warpspec_syntax::lower::{Ast, Module};

use super::super::possible::{POSSIBLE_MODULE, PossibleChecks, ProgramCheck};
use super::super::program::{InitSource, PropPart, SpecConstant, SpecEntry};
use super::super::{L, Loader, Options, locations, unsupported, view};
use super::checks::Checked;
use super::index::Substitution;
use super::placement::{Again, Placement, Recomputed, StartupFacts};
use crate::constraints::WrittenConstraints;
use crate::eval::CachePlan;
use crate::reach::ActiveCode;

struct StartupDefinitions<'a> {
    ops: &'a [OpDef],
    copies: &'a [Substitution],
    facts: &'a StartupFacts,
}

/// The definitions startup has yet to compute, in TLC's order
type Turns = VecDeque<(StartupTurn, OpId)>;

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

        let checks: Vec<&Expr> = init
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
        let roots: Vec<OpId> = copies
            .iter()
            .map(|copy| copy.of)
            .chain(finalizer_roots.iter().copied())
            .collect();
        let facts = StartupFacts::of(
            &ActiveCode::of(&ops, checks, &roots),
            &loader.const_table,
            &loader.interner,
            opts.seed.is_some(),
        );
        let walk = fields.ordered(ops.len(), alias.iter().chain(&postconditions));
        let startup = loader.startup(
            StartupDefinitions {
                ops: &ops,
                copies: &copies,
                facts: &facts,
            },
            walk,
        )?;
        // TLC keeps the value of a definition reaching an effect only from the step of startup
        // that computes it, so one startup never computes is computed at each use instead of
        // holding the value its first use after startup gives
        for (i, op) in ops.iter_mut().enumerate() {
            let id = OpId::from_index(i);
            if op.startup.keeps_value() && facts.has_effect(id) && !startup.storage.is_eager(id) {
                op.startup = warpspec_sema::evaluation::Startup::PerUse;
            }
        }
        // TLC computes a cfg substitution's definition once for it, then each definition
        // of each module in its own order, so a write happens once more, or in another
        // order, than the root module's order tier 0 follows
        if let Some(root) = loader.modules.last() {
            for step in &startup.steps {
                let id = match step {
                    StartupStep::Define(d, _) => d.op,
                    StartupStep::Substitute(c) => c.op,
                    _ => continue,
                };
                let (om, on) = &loader.origins[id.index()];
                if facts.writes_file(id) && *om != root.name {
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
                Meaning::Written(w) => Some(loader.written_ops[&w].ordinary),
                Meaning::Native(java) => loader.native_definition_named(java),
                Meaning::Own(_)
                | Meaning::Value(_)
                | Meaning::Table(_)
                | Meaning::Variable(_)
                | Meaning::Absent => None,
            };
            let Some(id) = by else { continue };
            match facts.recomputed(id, Again::ReplacedDefinition) {
                Recomputed::Never | Recomputed::Silently | Recomputed::Visibly => {}
                Recomputed::WritesFile => {
                    let (m, x) = &loader.origins[replaced.index()];
                    let by = &loader.defs[id.index()].name;
                    return Err(unsupported(format!(
                        "the cfg's {x} <-[{m}] {by}, where {by} writes a file, which TLC computes at startup in the replaced body's place as well as for the definition"
                    )));
                }
            }
        }
        if let Some(n) = &cfg.symmetry
            && let Some(&id) = loader.index.get(&n.name)
        {
            match facts.recomputed(id, Again::Symmetry) {
                Recomputed::Never | Recomputed::Silently | Recomputed::Visibly => {}
                Recomputed::WritesFile => {
                    return Err(unsupported(format!(
                        "the SYMMETRY {}, which writes a file, and which TLC computes again for the symmetry after startup",
                        n.name
                    )));
                }
            }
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
    /// one that shows when computed again there is refused too ([`StartupFacts::recomputed`]):
    /// one that only reads files nothing that runs may change gives the same value each time, and
    /// tier 0 computes it once
    fn startup(&self, definitions: StartupDefinitions<'_>, mut walk: ModuleWalk) -> L<StartupPlan> {
        let StartupDefinitions { ops, copies, facts } = definitions;
        let mut at = 0usize;
        // a replaced definition another module wrote runs its replacement once more at
        // startup, in that module's place, which the interpreter does not follow
        for (name, module, w) in self.plan.replaced_outside_root() {
            let by = self.written_ops[&w].ordinary;
            match facts.recomputed(by, Again::ReplacedDefinition) {
                Recomputed::Never | Recomputed::Silently => {}
                Recomputed::Visibly | Recomputed::WritesFile => {
                    return Err(unsupported(format!(
                        "the cfg replaces {name}, which {module} defines, by {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, and which TLC computes once more at startup for {module}",
                        ops[by.index()].name
                    )));
                }
            }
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
        let last = order.len().saturating_sub(1);
        let place = |m: &Module| order.get(m.name.as_str()).copied().unwrap_or(last);
        visits.sort_by_key(|(_, m)| place(m));
        let mut turns = self.startup_definitions();
        for (mi, m) in visits {
            // `_Possible` is TLC's built-in tracking module, loaded after startup when the cfg
            // names a `_POSSIBLE` predicate; its `LOCAL INSTANCE TLCExt` copies are never
            // startup-folded by TLC
            if m.name == POSSIBLE_MODULE {
                continue;
            }
            // an instantiated module without parameters computes its definitions in a turn of
            // its own, before the modules that instantiate it
            let before = turns.partition_point(|(t, _)| t.module < place(m));
            self.define(&mut turns, before, &definitions, &mut walk, &mut at)?;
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
                .filter(|c| facts.order_shows(c.of))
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
                if mi != root {
                    match facts.recomputed(c.of, Again::SubstitutedConstant) {
                        Recomputed::Never | Recomputed::Silently => {}
                        Recomputed::Visibly | Recomputed::WritesFile => {
                            return Err(unsupported(format!(
                                "the cfg substitutes {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, for the constant {} of the extended module {}, which TLC computes again for each module extending it",
                                c.by, c.constant, m.name
                            )));
                        }
                    }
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
        }
        let rest = turns.len();
        self.define(&mut turns, rest, &definitions, &mut walk, &mut at)?;
        if let Some(message) = self.cfg_faults.constants.values().next() {
            return Err(unsupported(format!(
                "a cfg value of a constant no loaded module declares: {message}"
            )));
        }
        Ok(walk.finish(self.plan.clone()))
    }

    /// The definitions startup computes, in TLC's order. A theorem's or assumption's statement
    /// is no operator definition, which alone TLC computes, and `_Possible` is TLC's built-in
    /// tracking module, loaded after startup when the cfg names a `_POSSIBLE` predicate
    fn startup_definitions(&self) -> Turns {
        let mut turns: Vec<(StartupTurn, OpId)> = (self.turns.iter().enumerate())
            .filter_map(|(id, turn)| Some((id, (*turn)?)))
            .filter(|&(id, _)| self.defs[id].params.is_empty() && !self.statement(id))
            .filter(|&(id, _)| {
                self.homes[id].is_some_and(|home| self.modules[home].name != POSSIBLE_MODULE)
            })
            .map(|(id, turn)| (turn, OpId::from_index(id)))
            .collect();
        turns.sort_unstable_by_key(|&(turn, _)| turn);
        turns.into()
    }

    /// Schedules the first `count` definitions of `turns`, at the steps from `at` on
    fn define(
        &self,
        turns: &mut Turns,
        count: usize,
        definitions: &StartupDefinitions<'_>,
        walk: &mut ModuleWalk,
        at: &mut usize,
    ) -> L<()> {
        let StartupDefinitions { ops, facts, .. } = definitions;
        for (_, id) in turns.drain(..count) {
            let name = &self.defs[id.index()].name;
            let home = &self.modules[self.homes[id.index()].expect("startup reaches it in one")];
            // a value the cfg gives the definition is what TLC holds for it, and a
            // replacement is computed in its place
            let target = self.startup_target(id);
            let effective = match target {
                StartupTarget::Valued => None,
                StartupTarget::Own => Some(id),
                StartupTarget::Invoked(e) | StartupTarget::Shared(e) => Some(e),
            };
            // TLC keeps a replacement's value on the replacing definition alone, so each
            // use of the replaced name computes that definition's written body anew,
            // printing again, where a Java method or a table keeps one value for both
            let replaced_by = match target {
                StartupTarget::Shared(e) if e != id => Some(e),
                StartupTarget::Shared(_)
                | StartupTarget::Valued
                | StartupTarget::Own
                | StartupTarget::Invoked(_) => None,
            };
            if let Some(e) = replaced_by.filter(|&e| facts.order_shows(e)) {
                return Err(unsupported(format!(
                    "the cfg replaces {} by a definition that prints, sets TLC's registers or makes strings ({}), which TLC computes anew at each use of {} while it keeps its first value",
                    name,
                    ops[e.index()].name,
                    name
                )));
            }
            if let Some(e) = effective.filter(|&e| facts.computed(e)) {
                let destination = if self
                    .root_definition(&ops[e.index()].name)
                    .is_some_and(|(id, _)| id == e)
                {
                    Destination::DeclarationAndRoot
                } else {
                    Destination::Declaration
                };
                let library = [&home.name, &self.origins[e.index()].0]
                    .into_iter()
                    .any(|m| self.standard.library.contains(m));
                let in_place = match facts.placement(e, library) {
                    Placement::InPlace(_) => true,
                    Placement::Deferrable => false,
                };
                walk.define(
                    DefinitionSite {
                        at: *at,
                        op: e,
                        destination,
                        slot: DefinitionSlot::of(id, e),
                    },
                    in_place,
                );
            }
            *at += 1;
        }
        Ok(())
    }
}
