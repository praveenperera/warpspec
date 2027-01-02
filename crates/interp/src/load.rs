//! Loading a spec and its cfg into a [`Program`]: SANY's checks, each loaded module lowered,
//! its INSTANCEs expanded, every definition in one namespace and compiled, and the cfg's
//! constants, behavior and checks bound
//!
//! Anything the interpreter does not evaluate as TLC does is refused with
//! [`Fault::Unsupported`] rather than guessed: a spec SANY rejects, a cfg it cannot read or
//! that names what the spec does not define, a parameterized or unexpandable INSTANCE that is
//! used, two definitions of one name that mean different things, unresolved copied names,
//! and the operators TLC computes in Java. A PROPERTY's temporal conjuncts and the
//! SPECIFICATION's fairness are kept as written for the liveness pass (`live.rs`), which
//! refuses what it does not check as TLC does

use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::MAX_SPLIT_DEPTH;
use warpspec_sema::PlanRefusal;
use warpspec_sema::binding::{
    BodySource, DeclKind, InitialBindings, LookupSite, Meaning, Resolution, SanySymbol, Source,
    TableId, WrittenOpId,
};
use warpspec_sema::hir::{BuiltinId, ConstId, NameTable, OpId};
use warpspec_sema::overrides::JavaOverride;
use warpspec_sema::plan::{CfgTarget, ConfigError, ConfigFault};
use warpspec_sema::resolve::{DefScope, Occurrence, ReferenceError, References, Target};
use warpspec_sema::scopes::{StartupOrder, StartupTurn};
use warpspec_syntax::cfg;
use warpspec_syntax::lower::{self, Ast, Def, Module, QualifiedName, SiteId};
use warpspec_syntax::resolved::DeclKey;

use crate::check::Stop;
use crate::error::{Fault, R};
use crate::value::{Budget, Interner, Value, holds_unsorted};

mod action_split;
mod apart;
mod bindings;
mod effects;
mod finish;
mod instantiated;
mod let_instances;
mod levels;
mod locals;
mod locations;
mod modules;
mod options;
mod passed_operators;
mod possible;
mod program;
mod repeats;
pub(crate) mod sites;
mod spec_close;
mod spec_scope;
mod spec_walk;
pub(crate) mod view;

pub(crate) use effects::diagnostic_has_effects;
use instantiated::Instantiated;
use modules::Scoping;
pub(crate) use modules::{load, load_under};
pub use options::{
    AfterAssigned, DEFAULT_MAX_SET_SIZE, FinalizerOwner, Options, ViewTraceOption, WorkerChoice,
};
pub(crate) use possible::ProgramCheck;
pub use program::{FrozenProgram, Program, SourceDeps, SpecLoc};
pub(crate) use program::{
    InitNode, InitSource, LoadMode, OnFull, PropPart, SpecConstant, SpecEntry,
};
use repeats::{Difference, LoadedNames, Place, Repeat};

/// A load's result: a refusal, or an error in the spec or cfg as TLC reports it
type L<T> = Result<T, Stop>;

/// What TLC's root table holds for a name a cfg field gives ([`Loader::root_name`])
enum RootName<'l> {
    /// A definition: the root scope's own as loaded, or the written one a `<-` binds
    Definition(OpId, &'l Arc<Def>),
    /// A value TLC holds in the name's place: the cfg's or a built-in constant, a table, or a
    /// Java method's
    Value(Held),
    /// Nothing the root table holds: undefined, a state variable, a theorem or another
    /// module's LOCAL definition
    Undefined,
}

/// A value TLC's root table holds for a name, as TLC shows it when a field refuses it
struct Held {
    /// Whether it is TRUE, which an INVARIANT, PROPERTY or constraint checks no further
    is_true: bool,
    shown: String,
}

/// How TLC prints the method value of the Java method `java`. Where the catalog records no
/// signature the shown text is the method's name, a difference of presentation alone
fn method_value(java: JavaOverride) -> String {
    java.method_value().unwrap_or_else(|| {
        let op = java.operator();
        format!("<Java Method: {}.{}>", op.module, op.name)
    })
}

/// The refusal of a reference the binding pass did not settle, which stops loading
fn refused_reference(why: ReferenceError) -> Stop {
    unsupported(why.to_string())
}

fn unsupported(why: impl Into<String>) -> Stop {
    Stop::Unsupported(why.into())
}

/// An error in the cfg, which TLC reports before it checks anything (exit 151)
fn config(fault: ConfigFault, why: impl Into<String>) -> Stop {
    Stop::Config(ConfigError::new(fault, why))
}

/// The refusal of a SPECIFICATION or PROPERTY that names itself through its definitions
fn cyclic(what: &str) -> Stop {
    unsupported(format!(
        "a {what} whose definitions name each other more than {MAX_SPLIT_DEPTH} deep"
    ))
}

fn value_err(f: Fault) -> Stop {
    unsupported(f.message().to_string())
}

/// A written definition a replacement binds: the ordinary definition its own name reads,
/// whose value startup keeps, and the uncached invocation of its body every replaced use
/// reads, which never sees that kept value
#[derive(Clone, Copy, Debug)]
struct WrittenOp {
    ordinary: OpId,
    invocation: OpId,
}

/// The TLC errors raised by the values a cfg writes
#[derive(Debug, Default)]
struct CfgFaults {
    /// SpecProcessor failing to sort a declared constant's value, by its installed constant
    constants: HashMap<ConstId, String>,
}

/// A definition one of the loaded modules holds under some name
struct Holding {
    /// The module, by its place among the loaded ones
    home: usize,
    /// The module and name it was written as
    origin: (String, String),
    /// What is loaded for it
    op: OpId,
    /// Whether the first definition loaded under the name computes what this one does wherever
    /// the cfg puts nothing in its place
    as_first: bool,
}

/// The declaration a loaded definition stands for, and the scope that gives it its bodies
struct Declared {
    module: String,
    name: String,
    key: Option<DeclKey>,
}

impl Holding {
    /// The definition any of `held` may be read as, where no use can tell which
    fn agreed<'h>(mut held: impl Iterator<Item = &'h Holding>) -> Option<OpId> {
        let first = held.next()?;
        held.all(|h| h.op == first.op || (h.as_first && first.as_first))
            .then_some(first.op)
    }
}

/// The definitions of every loaded module in one namespace, and the cfg's bindings
struct Loader<'a> {
    modules: &'a [Module],
    defs: Vec<Arc<Def>>,
    /// What `modules` holds of each definition whose body [`passed_operators::PassedOperators`] rewrote
    rewritten: HashMap<OpId, Arc<Def>>,
    /// Each definition's module of origin and its name there
    origins: Vec<(String, String)>,
    /// The modules only a `-postCondition` loads, whose ASSUMEs TLC does not check and whose
    /// constants no cfg value reaches
    option_only: HashSet<String>,
    /// Whether each definition is an INSTANCE's copy, which TLC keeps once computed whatever
    /// module it came from
    copied: Vec<bool>,
    /// The loaded module each definition is first defined in, by its place in `modules`,
    /// where TLC's startup reaches it; `None` for a copy a substitution makes
    homes: Vec<Option<usize>>,
    /// The variables an ENABLED stated in each definition primes apart ([`apart::Apart`])
    scopes: Vec<DefScope>,
    index: HashMap<String, OpId>,
    /// Why a use of each name that several distinct definitions share is refused, unless the
    /// binding pass finds which it reads ([`Self::implementation`])
    ambiguous: HashMap<String, String>,
    /// What the loaded modules hold under each name, in load order
    held: HashMap<String, Vec<Holding>>,
    /// The definition loaded for each declaration a module's own text can name
    declared: HashMap<DeclKey, OpId>,
    /// The declaration each definition is loaded for, none for one SANY makes no declaration of
    declarations: Vec<Option<DeclKey>>,
    /// Where TLC's startup reaches each definition, by the declarations it is loaded for
    turns: Vec<Option<StartupTurn>>,
    /// The declarations TLC's startup reaches
    startup_order: StartupOrder,
    /// The constants of the modules the spec only instantiates that no cfg value reaches, which
    /// those modules' own texts read
    unassigned: HashSet<DeclKey>,
    /// The definitions startup computes and keeps no value of, as they read one of those
    valueless: HashSet<DeclKey>,
    /// The names whose evaluation prints, sets a register, draws or reaches the world outside
    /// the check
    effectful_names: HashSet<String>,
    /// The uncached invocation of each copy startup computes for its own module alone, which the
    /// texts copied with it read, as TLC points them at the definition it never computed
    at_use: HashMap<OpId, OpId>,
    /// The definition each occurrence of an [ambiguous](Self::ambiguous) name reads
    shared: HashMap<SiteId, OpId>,
    vars: HashMap<String, u32>,
    var_names: Vec<String>,
    /// The plan's values by their ids, then each table's function, by the same ids as the
    /// resolver and the final program
    const_table: Vec<Value>,
    /// The function from argument tuples holding each cfg table
    table_values: HashMap<TableId, ConstId>,
    /// What TLC prints applying each cfg table to the wrong number of arguments
    table_arity_errors: HashMap<TableId, Arc<str>>,
    /// What the cfg binds, whose root table every cfg field naming a definition reads
    plan: &'a InitialBindings,
    /// The ordinary definition and the uncached invocation of each written definition a
    /// replacement binds
    written_ops: HashMap<WrittenOpId, WrittenOp>,
    skipped: HashSet<String>,
    /// Each use bound to its source declaration after all copies have been made
    references: References,
    /// Each loaded definition that reads another definition of a name than the loaded one, with
    /// the name. One namespace cannot hold both, so a use of it is refused
    unloaded: HashMap<OpId, String>,
    /// Whether a standard module the interpreter skips is loaded, whose definitions a cfg
    /// name the spec does not define may be
    proof: bool,
    /// The definitions an INSTANCE expansion makes for its substitutions
    substitutions: HashSet<String>,
    standard: StandardScope,
    cfg_budget: Budget<'static>,
    /// The TLC errors the cfg's own values raise, scheduled in [`Self::startup`]
    cfg_faults: CfgFaults,
    interner: Interner,
    /// The strings the resolved program states, named as the resolver meets them
    names: NameTable,
    /// What the plan's lookup of each loaded definition where its module wrote it finds,
    /// where a cfg binding on its declaration or body puts something in its place
    rebound: HashMap<OpId, Resolution>,
    /// SANY's level of each zero-argument definition, by the loaded module it is in scope of
    /// and its name there (0 constant, 1 state, 2 action, 3 temporal)
    sany_levels: HashMap<(String, String), u8>,
    /// Each definition a module other than the root sees alone renamed apart, by its new
    /// name: that module and the definition's name there
    renamed: HashMap<String, (String, String)>,
    /// Each uncached invocation of a written definition, with the definition it invokes
    replaced_defs: HashMap<OpId, OpId>,
    /// Resolved `(origin_module, origin_name)` targets overridden in `cfg.constants`, including
    /// overrides scoped to inheriting modules, so `LET INSTANCE` bindings never bypass them
    cfg_overrides: HashSet<(Option<String>, String)>,
    /// The parsed syntax trees of the loaded modules beyond the standard ones, nested ones
    /// too, by name, which say where a lowered expression is written ([`Self::locate`])
    parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
}

/// What a cfg replacement of a standard operator, `Seq <- LimitedSeq`, may reach
struct StandardScope {
    /// The loaded library modules beyond the standard ones: TLC computes some of their
    /// operators in Java, past a replacement of a standard operator their definitions read,
    /// where the interpreter may evaluate the definition
    library: HashSet<String>,
}

impl<'a> Loader<'a> {
    fn new(
        modules: &'a [Module],
        bindings: &bindings::Bindings<'a>,
        scoping: Scoping,
        locals: &HashSet<String>,
        standard: StandardScope,
        interner: Interner,
        integers: crate::IntegerPolicy,
    ) -> L<Self> {
        let Scoping {
            skipped,
            renamed,
            option_only,
            startup_order,
            instantiated:
                Instantiated {
                    modules: instantiated,
                    unassigned,
                    valueless,
                },
            ..
        } = scoping;
        let cfg_overrides = bindings.let_overrides();
        // reading the cfg already bounded the sets it writes
        let mut cfg_budget = Budget::outside_eval(integers);
        cfg_budget.max_set_size = u64::MAX;
        let mut l = Loader {
            modules,
            option_only,
            defs: Vec::new(),
            rewritten: HashMap::new(),
            origins: Vec::new(),
            copied: Vec::new(),
            homes: Vec::new(),
            scopes: Vec::new(),
            index: HashMap::new(),
            ambiguous: HashMap::new(),
            held: HashMap::new(),
            declared: HashMap::new(),
            declarations: Vec::new(),
            turns: Vec::new(),
            startup_order,
            unassigned,
            valueless,
            effectful_names: HashSet::new(),
            at_use: HashMap::new(),
            shared: HashMap::new(),
            vars: HashMap::new(),
            var_names: Vec::new(),
            const_table: Vec::new(),
            table_values: HashMap::new(),
            table_arity_errors: HashMap::new(),
            plan: bindings.plan,
            written_ops: HashMap::new(),
            skipped,
            references: References::default(),
            unloaded: HashMap::new(),
            proof: false,
            substitutions: HashSet::new(),
            standard,
            interner,
            cfg_budget,
            cfg_faults: CfgFaults::default(),
            names: NameTable::default(),
            rebound: HashMap::new(),
            sany_levels: HashMap::new(),
            renamed,
            replaced_defs: HashMap::new(),
            cfg_overrides,
            parsed: HashMap::new(),
        };
        let replaced = bindings.replacements();
        let reaching = |leaf: &dyn Fn(&BuiltinId) -> bool| {
            effects::names_reaching(modules, &l.standard.library, &replaced, leaf)
        };
        let effect = |bi: &BuiltinId| effects::is_effect_bi(bi) || effects::is_draw_bi(bi);
        let effectful = reaching(&effect);
        let shown = reaching(&|bi| effect(bi) || effects::makes_strings_bi(bi, &l.interner));
        let names = LoadedNames::of(modules, &l.renamed, &l.standard.library, shown, |n| {
            bindings.cfg_use(n)
        });
        l.effectful_names = effectful.into_iter().map(str::to_owned).collect();
        if let Some(d) = modules
            .iter()
            .flat_map(|m| &m.defs)
            .find(|d| names.declares(&d.name))
        {
            return Err(unsupported(format!(
                "{} is both declared and defined by the loaded modules",
                d.name
            )));
        }
        let mut declarations: Vec<_> = (modules.iter().zip(names.into_declarations()))
            .enumerate()
            .collect();
        // the definitions the spec's own modules hold stand for their declarations first
        declarations.rotate_left(instantiated.len());
        for (mi, (m, declarations)) in declarations {
            let only_instantiated = mi < instantiated.len();
            for declaration in declarations {
                let is_copy = declaration.is_copy();
                let (d, origin) = (declaration.def, declaration.origin);
                let declared = l.declaration(m, d, &origin);
                if only_instantiated
                    && declared.key.is_none()
                    && (l.plan.symbol(&declared.module, &declared.name)).is_some()
                {
                    continue;
                }
                let (op, as_first) = match &declaration.place {
                    Place::Again(Repeat::SameMeaning) => (Some(l.index[&d.name]), true),
                    // each module reads its own, which the name alone does not tell apart
                    Place::Again(Repeat::Distinct(why)) => {
                        l.ambiguous
                            .entry(d.name.clone())
                            .or_insert_with(|| why.refusal(&d.name));
                        (None, *why == Difference::Binding)
                    }
                    Place::First => (None, true),
                };
                let op = op.unwrap_or_else(|| {
                    let id = OpId::from_index(l.defs.len());
                    // the bodies SANY's scope of the module holding the declaration gives it
                    let r = bindings.plan.lookup(LookupSite::Occurrence {
                        module: &declared.module,
                        name: &declared.name,
                    });
                    let rebound = match r.source {
                        Source::Declaration(_) => true,
                        Source::Body(b) => {
                            bindings.plan.bodies().at(b).source() != BodySource::Java
                        }
                        Source::Builtin | Source::Written | Source::Nothing => false,
                    };
                    if rebound {
                        l.rebound.insert(id, r);
                    }
                    l.index.entry(d.name.clone()).or_insert(id);
                    l.defs.push(d.clone());
                    l.origins.push(origin.clone());
                    l.copied.push(is_copy);
                    l.homes.push(Some(mi));
                    l.declarations.push(None);
                    l.turns.push(None);
                    id
                });
                if let Some(key) = declared.key {
                    l.declared.insert(key, op);
                    l.declarations[op.index()].get_or_insert(key);
                    let turns = [l.turns[op.index()], l.startup_order.turn(key)];
                    l.turns[op.index()] = turns.into_iter().flatten().min();
                }
                l.held.entry(d.name.clone()).or_default().push(Holding {
                    home: mi,
                    origin,
                    op,
                    as_first,
                });
            }
            for v in &m.variables {
                if !l.vars.contains_key(v) {
                    l.vars.insert(v.clone(), l.var_names.len() as u32);
                    l.var_names.push(v.clone());
                }
            }
        }
        // a LOCAL definition named like a standard operator is its own module's, and the
        // standard one everyone else's, which one namespace cannot tell apart where a binder
        // kept the definition from being renamed
        for n in locals
            .iter()
            .filter(|n| is_standard_op(n) && l.index.contains_key(*n))
        {
            l.ambiguous.insert(
                n.clone(),
                format!("{n}, which a module defines LOCALly while others read the standard {n}"),
            );
        }
        l.bind_constants()?;
        Ok(l)
    }

    /// The declaration of `d`, which module `m` holds and was written as `origin`, that no
    /// definition is loaded for yet: the one SANY's scope of `m` selects, or the one an INSTANCE
    /// copied where that scope leaves the copy out, as it does a LOCAL definition's or one whose
    /// name `m` had already
    fn declaration(&self, m: &Module, d: &Def, origin: &(String, String)) -> Declared {
        let (scope, name) = match self.renamed.get(&d.name) {
            Some((owner, x)) => (owner.as_str(), x.as_str()),
            None => (m.name.as_str(), d.name.as_str()),
        };
        let own = self.plan.symbol(scope, name);
        let copied = (d.origin.as_ref()).map(|from| match &from.copied_by {
            Some(by) if *by != m.name => (by.as_str(), name),
            Some(_) | None => (from.module.as_str(), from.name.as_str()),
        });
        let free = |s: &&SanySymbol| {
            s.written() == Some((origin.0.as_str(), origin.1.as_str()))
                && !self.declared.contains_key(&s.key())
        };
        let selected = own.filter(free);
        let source = copied
            .filter(|_| selected.is_none())
            .and_then(|(by, x)| Some((by, x, self.plan.symbol(by, x).filter(free)?)));
        let (module, name, key) = match (own, source) {
            (Some(_), Some((by, x, s))) => (by, x, Some(s.key())),
            (None, Some((_, _, s))) => (scope, name, Some(s.key())),
            (_, None) => (scope, name, selected.map(SanySymbol::key)),
        };
        Declared {
            module: module.to_owned(),
            name: name.to_owned(),
            key,
        }
    }

    /// The value `v` writes, as TLC keeps it for `holder`
    fn cfg_value(&self, v: &cfg::Value, holder: DeclKind) -> R<Value> {
        let parts = |xs: &[cfg::Value]| {
            xs.iter()
                .map(|x| self.cfg_value(x, holder))
                .collect::<R<Vec<_>>>()
        };
        Ok(match v {
            cfg::Value::Int(n) => Value::Int(*n),
            cfg::Value::Str(s) => Value::Str(self.interner.atom(s)),
            cfg::Value::Bool(b) => Value::Bool(*b),
            cfg::Value::Model(m) => Value::Model(self.interner.atom(m)),
            cfg::Value::Set(xs) => match holder {
                DeclKind::Constant => Value::set(parts(xs)?, self.cfg_budget, true),
                DeclKind::Definition => self.written_set(parts(xs)?),
            }?,
            cfg::Value::Tuple(xs) => Value::seq(parts(xs)?, self.cfg_budget)?,
        })
    }

    /// The set a cfg gives a definition: listed where its entries are distinct, and otherwise
    /// every entry as written, which TLC sorts only where something first reads their order
    fn written_set(&self, entries: Vec<Value>) -> R<Value> {
        // comparing an entry would normalize the sets in it
        if !entries.iter().any(holds_unsorted)
            && let Ok(Value::Set(listed)) = Value::set(entries.clone(), self.cfg_budget, false)
            && listed.len() == entries.len()
        {
            return Ok(Value::Set(listed));
        }
        Value::enumeration(entries, self.cfg_budget)
    }

    /// What TLC's root table (`defns`) holds for the name `n` a cfg field gives: the plan's
    /// root lookup, as the loaded program implements it. Every cfg field reads a name here
    fn root_name(&self, n: &str) -> L<RootName<'_>> {
        let definition = |id: OpId| RootName::Definition(id, &self.defs[id.index()]);
        Ok(match self.plan.lookup(LookupSite::Root(n)).meaning {
            Meaning::Own(key) => definition(self.own_definition(key, n)?),
            Meaning::Written(w) => definition(self.invocation(w).ok_or_else(|| {
                unsupported(format!(
                    "the replacement of {n}, which no loaded definition computes"
                ))
            })?),
            Meaning::Value(c) => {
                let v = &self.const_table[c.index()];
                let mut shown = String::new();
                v.write_tla(&mut shown);
                RootName::Value(Held {
                    is_true: matches!(v, Value::Bool(true)),
                    shown,
                })
            }
            Meaning::Native(java) => RootName::Value(Held {
                is_true: false,
                shown: method_value(java),
            }),
            Meaning::Table(t) => RootName::Value(Held {
                is_true: false,
                shown: self.table_shown(t).map_err(value_err)?,
            }),
            Meaning::Variable(_) | Meaning::Absent => RootName::Undefined,
        })
    }

    /// The loaded definition that implements the declaration `key`, which the root's scope
    /// selects for `n`: the one loaded under `n` whose text is the declaration's
    fn own_definition(&self, key: DeclKey, n: &str) -> L<OpId> {
        let name = bindings::lowered(n);
        let written = self.plan.declaration(key).written();
        if let Some(why) = self.ambiguous.get(name) {
            return (self.implementation(name, key, None)).ok_or_else(|| unsupported(why.clone()));
        }
        self.index
            .get(name)
            .copied()
            .filter(|id| {
                let (m, x) = &self.origins[id.index()];
                written.is_none_or(|(wm, wx)| wm == m && wx == x)
            })
            .ok_or_else(|| {
                unsupported(format!(
                    "the definition {n}, which no loaded definition computes"
                ))
            })
    }

    /// What the name `n` a cfg finalizer field gives stands for, as TLC's lookup finds it
    fn cfg_target(&self, n: &str) -> L<CfgTarget> {
        Ok(match self.root_name(n)? {
            RootName::Definition(id, d) if d.params.is_empty() => CfgTarget::Definition(id),
            RootName::Definition(..) => CfgTarget::Parameterized,
            RootName::Value(_) => CfgTarget::Constant,
            RootName::Undefined => CfgTarget::Undefined,
        })
    }

    /// The definition the root name `n` stands for, none where TLC's table holds a value or
    /// nothing in its place
    fn root_definition(&self, n: &str) -> Option<(OpId, &Arc<Def>)> {
        match self.root_name(n).ok()? {
            RootName::Definition(id, d) => Some((id, d)),
            RootName::Value(_) | RootName::Undefined => None,
        }
    }

    /// Where the expression `a`, part of a definition's body, is written, as SANY's `toString`
    /// of it gives it, `line a, col b to line c, col d of module M`, which TLC names a
    /// PROPERTY's conjunct by
    fn locate(&self, a: &Ast) -> Option<String> {
        self.defs
            .iter()
            .zip(&self.origins)
            .find_map(|(d, (m, n))| lower::locate(self.parsed.get(m)?, n, &d.body, a))
    }

    /// Whether definition `id` was written in a standard or library module warpspec bundles,
    /// some of whose operators TLC computes in Java rather than by their definitions
    fn library_def(&self, id: OpId) -> bool {
        self.standard.library.contains(&self.origins[id.index()].0)
    }

    /// Whether TLC computes definition `id` in Java, so its lookup of the name finds a method
    /// and no definition; a library module may write others, such as `RTnow` of RealTime, and a
    /// spec may give a definition of its own the name of a method
    fn java_def(&self, id: OpId) -> bool {
        let (module, name) = &self.origins[id.index()];
        let arity = lower::pinst::written_arity(&self.defs[id.index()]);
        warpspec_sema::overrides::installed(module, name, arity)
    }

    /// The definition the occurrence `n` of the lowered trees reads: the binding pass's target
    /// where a cfg binding or Java method changes it, else the declaration as its module
    /// wrote it; none for a variable, a value, a method or a table
    fn site_def(&self, n: &lower::Name) -> Result<Option<(OpId, &Arc<Def>)>, ReferenceError> {
        let id = match self.references.occurrence(n)? {
            Occurrence::Bound(b) => match b.target {
                Target::Operator(id) => id,
                Target::Native(..) | Target::Value(_) | Target::Table { .. } => return Ok(None),
            },
            Occurrence::Variable(_) | Occurrence::Undefined => return Ok(None),
            Occurrence::Global if self.ambiguous.contains_key(n.as_str()) => return Ok(None),
            Occurrence::Global => match self.index.get(n.as_str()) {
                Some(&id) => id,
                None => return Ok(None),
            },
        };
        Ok(Some((id, &self.defs[id.index()])))
    }

    /// Whether the cfg binds the loaded definition `id` to something other than its written
    /// body: a `<-`, value or table on its declaration, or a module-scoped value or `<-` on
    /// the body it reads
    fn cfg_rebinds(&self, id: OpId) -> bool {
        self.rebound.contains_key(&id)
    }

    /// Refuses the CONSTRAINT or ACTION_CONSTRAINT `field` naming `n`, the definition `id`,
    /// where a module-scoped binding on its body is read elsewhere, by an occurrence in the
    /// spec or by the reference a cfg `_POSSIBLE` in `possible` makes: TLC stores the
    /// constraint on the definition's node in the binding's place, which no engine reproduces
    fn constraint_keeps_bindings(
        &self,
        field: &'static str,
        n: &cfg::Name,
        id: OpId,
        possible: &[cfg::Name],
    ) -> L<()> {
        let read = |source: Source| {
            self.references.reads(source)
                || possible.iter().any(|p| {
                    let r = self.plan.lookup(LookupSite::Generated(p.as_str()));
                    r.source == source
                })
        };
        match self.rebound.get(&id) {
            Some(r) if matches!(r.source, Source::Body(_)) && read(r.source) => Err(unsupported(
                PlanRefusal::ConstraintOverScopedBinding {
                    field,
                    name: n.name.clone(),
                }
                .to_string(),
            )),
            Some(_) | None => Ok(()),
        }
    }

    /// Whether definition `id` is a statement ([`Self::is_statement`]) of the module it is in.
    /// Startup skips every such definition, and the same test keeps it from holding a value
    /// (`OpDef::kept`), so a statement reaching `TLCSet` runs at each use as TLC's does
    fn statement(&self, id: usize) -> bool {
        self.homes[id].is_some_and(|mi| self.is_statement(&self.modules[mi], &self.defs[id]))
    }

    /// Whether `d` of module `m` is a named theorem's statement, `T!:`, the name `T` that
    /// reads it, a named assumption, or a subexpression selection (`T!1`, `A!1`, `Op!1`, ...)
    /// lowered from one, none of which is an operator definition TLC computes at startup
    fn is_statement(&self, m: &Module, d: &Def) -> bool {
        let is_thm = |name: &str| {
            m.defs
                .iter()
                .any(|t| t.name == format!("{name}{}", lower::THEOREM_STATEMENT))
        };
        let is_assume = |name: &str| m.assumes.iter().any(|a| a.name.as_deref() == Some(name));
        if d.name.ends_with(lower::THEOREM_STATEMENT)
            || is_assume(&d.name)
            || m.defs.iter().any(|t| {
                t.name == format!("{}{}", d.name, lower::THEOREM_STATEMENT) && t.body == d.body
            })
        {
            return true;
        }
        let mut rest = d.name.as_str();
        while let Some((prefix, _)) = rest.rsplit_once('!') {
            if is_thm(prefix) || is_assume(prefix) || m.defs.iter().any(|x| x.name == prefix) {
                return true;
            }
            rest = prefix;
        }
        false
    }

    /// Whether startup computes the constant `id` for the module whose INSTANCE copied it, which
    /// the texts copied with it may each compute again, and show it
    fn read_past_startup(&self, id: OpId) -> bool {
        let d = &self.defs[id.index()];
        let constant = self.declarations[id.index()]
            .and_then(|key| self.plan.declaration(key).level())
            == Some(warpspec_syntax::resolved::Level::Constant);
        constant
            && d.params.is_empty()
            && d.origin.is_some()
            && self.turns[id.index()].is_some()
            && self.effectful_names.contains(&d.name)
    }

    /// Whether a use of the declaration `key` reads the value startup computed
    fn kept_at_startup(&self, key: DeclKey) -> bool {
        self.startup_order.turn(key).is_some() && !self.valueless.contains(&key)
    }

    /// Pushes the uncached invocation of the definition `of`, a copy of its tree under its
    /// name that no name of the index reaches, and returns its id
    fn push_invocation(&mut self, of: OpId) -> OpId {
        let id = OpId::from_index(self.defs.len());
        let d = &self.defs[of.index()];
        let copy = Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body: d.body.clone(),
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        };
        self.defs.push(Arc::new(copy));
        let origin = self.origins[of.index()].clone();
        self.origins.push(origin);
        self.copied.push(false);
        self.homes.push(None);
        self.declarations.push(None);
        self.turns.push(None);
        let scope = self.scopes[of.index()].clone();
        self.scopes.push(scope);
        self.replaced_defs.insert(id, of);
        id
    }

    /// Share a helper's syntax with Java while keeping a separate compiled body
    fn java_helper(&mut self, source: usize) -> OpId {
        let id = OpId::from_index(self.defs.len());
        self.defs.push(self.defs[source].clone());
        self.origins.push(self.origins[source].clone());
        self.copied.push(false);
        self.homes.push(None);
        self.declarations.push(None);
        self.turns.push(None);
        self.scopes.push(self.scopes[source].clone());
        id
    }

    /// The definition a name `n` means past the cfg's replacements, as the compiler resolves
    /// it, unless two loaded modules define it differently
    fn resolve_op(&self, n: &lower::Name) -> Result<Option<OpId>, ReferenceError> {
        Ok(self.site_def(n)?.map(|(id, _)| id))
    }

    /// The definition as the spec wrote it that the root name `name` stands for, through any
    /// cfg replacement
    fn written_definition(&self, name: &str) -> Option<OpId> {
        let (id, _) = self.root_definition(name)?;
        Some(self.replaced_defs.get(&id).copied().unwrap_or(id))
    }

    /// Source location metadata for operator definition `name` in `TLCGet("spec")`.
    fn def_spec_entry(&self, name: &str) -> Option<SpecEntry> {
        let id = self.written_definition(name)?;
        let eff = self.defs[id.index()].name.as_str();
        if QualifiedName::parse(eff).is_qualified() {
            return None;
        }
        let home = self.homes[id.index()]?;
        let m = &self.modules[home];
        if self.defs[id.index()].origin.is_some() {
            return None;
        }
        let range = m.body_ranges.get(eff)?;
        Some(SpecEntry {
            name: eff.to_string(),
            loc: SpecLoc {
                module: m.name.clone(),
                begin_line: range.begin_line,
                begin_col: range.begin_col,
                end_line: range.end_line,
                end_col: range.end_col,
            },
        })
    }
}

/// Whether `a` names `n` anywhere, applied or not
fn mentions(a: &Ast, n: &str) -> bool {
    match a {
        Ast::Ident(x) | Ast::Apply(x, _) if x == n => true,
        _ => lower::children(a).into_iter().any(|c| mentions(c, n)),
    }
}

/// Collects every identifier and applied operator name referenced inside `a`
fn collect_ast_names<'a>(a: &'a Ast, out: &mut HashSet<&'a str>) {
    match a {
        Ast::Ident(x) | Ast::Apply(x, _) => {
            out.insert(x);
        }
        _ => {}
    }
    for c in lower::children(a) {
        collect_ast_names(c, out);
    }
}

/// Why a use of `name` is refused where two loaded modules define it apart
fn distinct_declarations(name: &str) -> String {
    format!("distinct declarations of {name} in the loaded modules")
}

/// Whether `n` is an operator symbol, such as `+` or `\ominus`, rather than an identifier
fn is_symbol(n: &str) -> bool {
    n.starts_with('\\') || !n.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// Whether `n` is an operator of the standard modules a cfg may name as a replacement
fn is_standard_op(n: &str) -> bool {
    BuiltinId::named(n).is_some()
}

#[cfg(test)]
mod tests {
    use warpspec_sema::plan::StartupStep;
    use warpspec_sema::scopes::Scopes;
    use warpspec_sema::{LoadedModules, SpecProcessor};
    use warpspec_syntax::{Library, check_file};

    use super::apart::Apart;
    use super::passed_operators::PassedOperators;
    use super::*;

    #[test]
    fn a_java_helper_cannot_rebind_the_original_copied_reference() {
        let dir = std::env::temp_dir().join(format!("warpspec-java-helper-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.tla");
        std::fs::write(&path, "---- MODULE M ----\nEXTENDS Z\nVARIABLE x\nI == INSTANCE Z\nInit == x = I!F\nInv == x = 2 /\\ I!G = 1\nNext == UNCHANGED x\n====\n").unwrap();
        let lib = Library::default().with_module("Z", "---- MODULE Z ----\nG == 1\nF == G\n====\n");
        let checked = check_file(&path, &lib);
        std::fs::remove_dir_all(dir).unwrap();
        let sources: HashMap<_, _> = checked
            .sources()
            .iter()
            .map(|f| {
                (
                    f.name.to_string(),
                    lower::lower(&f.module).map_err(|e| e.to_string()),
                )
            })
            .collect();
        let standard = HashMap::new();
        let scopes = Scopes::new(&sources, &standard, "M");
        let cfg = warpspec_sema::cfg::from_config(
            cfg::parse(
                "M.cfg",
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G = 2\n",
            )
            .unwrap(),
        )
        .unwrap();
        let loaded: Vec<String> = checked
            .sources()
            .iter()
            .map(|f| f.name.to_string())
            .collect();
        let sany = LoadedModules::of(&checked.spec().unwrap(), &loaded).unwrap();
        let plan = SpecProcessor::plan(sany, &cfg.base, &cfg.scoped_values).unwrap();
        let bindings = bindings::Bindings::new(&scopes, &plan, &HashSet::new());
        let z = sources["Z"].clone().unwrap();
        let mut m = sources["M"].clone().unwrap();
        let copied = lower::expand(&m.instances[0], std::slice::from_ref(&z)).unwrap();
        m.defs.extend(copied.defs);
        let modules = [z, m];
        let mut loader = Loader::new(
            &modules,
            &bindings,
            Scoping::default(),
            &HashSet::new(),
            StandardScope {
                library: HashSet::new(),
            },
            Interner::default(),
            crate::IntegerPolicy::Math,
        )
        .unwrap();
        loader.bind_scopes(&Apart::new());
        let source = loader.index["I!F"].index();
        let helper = loader.java_helper(source);
        assert!(Arc::ptr_eq(
            &loader.defs[source],
            &loader.defs[helper.index()]
        ));
        let Meaning::Value(value) = plan.lookup(LookupSite::Root("G")).meaning else {
            panic!("the cfg gives G a value")
        };
        let refs = (bindings.references(&loader, &loader.index).unwrap()).references;
        let Ast::Ident(site) = &loader.defs[source].body else {
            panic!("expected I!G")
        };
        let Ok(Occurrence::Bound(bound)) = refs.occurrence(site) else {
            panic!("the copy's I!G is bound")
        };
        assert_eq!(
            bound.target,
            Target::Value(ConstId::from_index(value.index()))
        );
    }

    /// `body` under a LET of `defs`, as [`PassedOperators`] rewrites it where PJ is a library
    /// module
    fn passed_operators(tag: &str, defs: Vec<Def>, body: Ast) -> L<Option<Ast>> {
        let dir =
            std::env::temp_dir().join(format!("warpspec-passed-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.tla");
        std::fs::write(
            &path,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        )
        .unwrap();
        let checked = check_file(&path, &Library::default());
        std::fs::remove_dir_all(dir).unwrap();
        let file = &checked.sources()[0];
        let module = lower::lower(&file.module).unwrap();
        let sources = HashMap::from([("M".to_string(), Ok(module.clone()))]);
        let standard = HashMap::new();
        let scopes = Scopes::new(&sources, &standard, "M");
        let cfg = cfg::parse("M.cfg", "INIT Init\nNEXT Next\n").unwrap();
        let cfg = warpspec_sema::cfg::from_config(cfg).unwrap();
        let sany = LoadedModules::of(&checked.spec().unwrap(), &["M".to_string()]).unwrap();
        let plan = SpecProcessor::plan(sany, &cfg.base, &cfg.scoped_values).unwrap();
        let bindings = bindings::Bindings::new(&scopes, &plan, &HashSet::new());
        let modules = [module];
        let loader = Loader::new(
            &modules,
            &bindings,
            Scoping::default(),
            &HashSet::new(),
            StandardScope {
                library: HashSet::from(["PJ".to_string()]),
            },
            Interner::default(),
            crate::IntegerPolicy::Math,
        )
        .unwrap();
        let defs = defs.into_iter().map(Arc::new).collect();
        PassedOperators::expression(&loader, "Inv", &Ast::Let(defs, Box::new(body)), |_| {})
    }

    /// A LET definition an expansion makes
    fn expanded(name: &str, params: &[&str], body: Ast, instance: lower::InstanceRole) -> Def {
        Def {
            name: name.into(),
            params: params.iter().map(|p| (*p).to_string()).collect(),
            op_arity: vec![0; params.len()],
            body,
            in_recursive: false,
            origin: Some(Arc::new(lower::CopyOrigin::of("PJ", "S"))),
            instance,
        }
    }

    fn ident(name: &str) -> Ast {
        Ast::Ident(lower::Name::new(name))
    }

    fn apply(name: &str, args: Vec<Ast>) -> Ast {
        Ast::Apply(lower::Name::new(name), args)
    }

    #[test]
    fn substitutions_that_lead_back_to_themselves_name_no_operator() {
        let helper = |i: usize| format!("I{i}!__sub_F");
        let chain = |ends: Vec<Ast>| {
            let defs = ends.into_iter().enumerate().map(|(i, body)| {
                expanded(&helper(i), &[], body, lower::InstanceRole::Substitution)
            });
            passed_operators(
                "cycle",
                defs.collect(),
                apply("Fold", vec![ident(&helper(0))]),
            )
        };
        for steps in 1..=3 {
            let cycle = (0..steps).map(|i| ident(&helper((i + 1) % steps)));
            let read = chain(cycle.collect());
            assert!(matches!(read, Ok(None)), "{steps} steps: {read:?}");
        }

        // a chain as long that ends in a literal operator still passes the literal
        let literal = expanded("G", &["a", "b"], Ast::Num(0), lower::InstanceRole::Plain);
        let mut defs: Vec<_> = (0..3)
            .map(|i| {
                let next = if i == 2 { "G".into() } else { helper(i + 1) };
                expanded(
                    &helper(i),
                    &[],
                    ident(&next),
                    lower::InstanceRole::Substitution,
                )
            })
            .collect();
        defs.push(Def {
            origin: None,
            ..literal
        });
        let read = passed_operators("cycle", defs, apply("Fold", vec![ident(&helper(0))]));
        let Ok(Some(Ast::Let(_, body))) = read else {
            panic!("expected a rewritten LET: {read:?}")
        };
        let lambda = Ast::Lambda(vec!["a".into(), "b".into()], Box::new(Ast::Num(0)));
        assert_eq!(*body, apply("Fold", vec![lambda]));
    }

    #[test]
    fn a_library_call_short_of_its_instance_parameters_is_a_fault() {
        let call = |args| {
            let s = expanded(
                "I!S",
                &["I!/m", "I!/n", "a"],
                ident("a"),
                lower::InstanceRole::SubstitutedCopy,
            );
            passed_operators("arity", vec![s], apply("I!S", args))
        };
        let read = call(vec![Ast::Num(1), Ast::Num(2), Ast::Num(3)]);
        let Ok(Some(Ast::Let(defs, body))) = read else {
            panic!("expected a rewritten LET: {read:?}")
        };
        assert_eq!(defs[0].params, ["a"]);
        assert_eq!(*body, apply("I!S", vec![Ast::Num(3)]));

        // one argument would fit the definition once it drops its instance parameters
        let Err(Stop::Fault(why)) = call(vec![Ast::Num(3)]) else {
            panic!("a malformed call is no refusal")
        };
        assert_eq!(why, "Inv: I!S takes 3 arguments but is given 1");
    }

    fn load_case(
        tag: &str,
        files: &[(&str, &str)],
        main: &str,
        cfg: &str,
    ) -> Result<Program, Stop> {
        let dir =
            std::env::temp_dir().join(format!("warpspec-interp-load-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create tempdir");
        for (name, body) in files {
            std::fs::write(dir.join(format!("{name}.tla")), body).expect("write tla");
        }
        let spec = dir.join(format!("{main}.tla"));
        let cfg_path = dir.join(format!("{main}.cfg"));
        std::fs::write(&cfg_path, cfg).expect("write cfg");
        let res = load(
            &spec,
            &cfg_path,
            &Options {
                ..Options::default()
            },
            LoadMode::Bfs,
        );
        let _ = std::fs::remove_dir_all(&dir);
        res
    }

    #[test]
    fn extended_constant_sub_with_unseeded_random_and_to_string_is_refused() {
        let base =
            "---- MODULE Base ----\nEXTENDS Naturals, TLC\nCONSTANT S\nTest == S = S\n====\n";
        let main = "---- MODULE M ----\nEXTENDS Base\nDraw == ToString(RandomElement(1..4))\nASSUME Test\n====\n";
        let err = match load_case(
            "random_to_string",
            &[("Base", base), ("M", main)],
            "M",
            "CONSTANT S <- Draw\n",
        ) {
            Err(e) => e,
            Ok(_) => panic!("expected refusal when random draw creates strings across modules"),
        };
        assert!(
            matches!(err, Stop::Unsupported(ref m) if m.contains("for the constant S of the extended module Base")),
            "{err:?}"
        );
    }

    #[test]
    fn theorem_and_assume_selections_and_other_module_theorems_are_scoped_cleanly() {
        let base =
            "---- MODULE Base ----\nEXTENDS Naturals, TLC\nTHEOREM Foo == PrintT(\"foo\")\n====\n";
        let main = "---- MODULE M ----\nEXTENDS Naturals, TLC\nB == INSTANCE Base\nVARIABLE x\nTHEOREM T == PrintT(\"t1\") /\\ PrintT(\"t2\")\nASSUME A == PrintT(\"a1\") /\\ PrintT(\"a2\")\nFoo == PrintT(\"foo\")\nDef == PrintT(\"d1\") /\\ PrintT(\"d2\")\nInit == x = 0 /\\ (IF x = 1 THEN T!1 /\\ A!1 /\\ Def!1 ELSE TRUE)\nNext == x' = x\n====\n";
        let prog = load_case(
            "theorem_scope",
            &[("Base", base), ("M", main)],
            "M",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("loads");
        let defined_at_startup: Vec<&str> = prog
            .plan
            .startup
            .steps
            .iter()
            .filter_map(|s| match s {
                StartupStep::Define(d, _) => Some(prog.hir.ops[d.op].name.as_str()),
                _ => None,
            })
            .collect();
        assert!(
            defined_at_startup.contains(&"Foo"),
            "{defined_at_startup:?}"
        );
        assert!(
            defined_at_startup.contains(&"Def"),
            "{defined_at_startup:?}"
        );
        for skipped in ["T", "T!:", "T!1", "A", "A!1", "Def!1", "B!Foo", "B!Foo!:"] {
            assert!(
                !defined_at_startup.contains(&skipped),
                "{skipped} must not run at startup: {defined_at_startup:?}"
            );
        }
    }

    #[test]
    fn unscoped_cfg_overrides_follow_tlc_instance_declaration_scoping() {
        type InstCase = (
            &'static str,
            &'static [(&'static str, &'static str)],
            &'static str,
            &'static str,
        );
        let cases: &[InstCase] = &[
            (
                "named_separate",
                &[
                    ("Inner", "---- MODULE Inner ----\nVal == 1\n====\n"),
                    (
                        "NamedSeparate",
                        "---- MODULE NamedSeparate ----\nVARIABLE x\nVal == 2\nI == INSTANCE Inner\nInit == x = <<Val, I!Val>>\nNext == UNCHANGED x\nInv == x = <<99, 1>>\n====\n",
                    ),
                ],
                "NamedSeparate",
                "CONSTANT Val = 99\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
            (
                "named_shared_base",
                &[
                    ("Base", "---- MODULE Base ----\nVal == 1\n====\n"),
                    (
                        "Other",
                        "---- MODULE Other ----\nEXTENDS Base\nRead == Val\n====\n",
                    ),
                    (
                        "NamedSharedBase",
                        "---- MODULE NamedSharedBase ----\nEXTENDS Base\nVARIABLE x\nI == INSTANCE Other\nInit == x = <<Val, I!Val, I!Read>>\nNext == UNCHANGED x\nInv == x = <<99, 1, 99>>\n====\n",
                    ),
                ],
                "NamedSharedBase",
                "CONSTANT Val = 99\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
            (
                "named_replace",
                &[
                    (
                        "Inner",
                        "---- MODULE Inner ----\nVARIABLE x\nInit == x = 1\n====\n",
                    ),
                    (
                        "NamedReplace",
                        "---- MODULE NamedReplace ----\nVARIABLE x\nInit == x = 2\nMCInit == x = 3\nI == INSTANCE Inner\nNext == UNCHANGED x\nInv == x = 3 /\\ ~I!Init\n====\n",
                    ),
                ],
                "NamedReplace",
                "CONSTANT Init <- MCInit\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
        ];
        for (tag, files, main, cfg) in cases {
            let dir = std::env::temp_dir()
                .join(format!("warpspec-interp-inst-{tag}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("create tempdir");
            for (name, body) in *files {
                std::fs::write(dir.join(format!("{name}.tla")), body).expect("write tla");
            }
            let spec = dir.join(format!("{main}.tla"));
            let cfg_path = dir.join(format!("{main}.cfg"));
            std::fs::write(&cfg_path, cfg).expect("write cfg");
            let res = crate::check(
                &spec,
                &cfg_path,
                &Options::default(),
                crate::Limits::default(),
            );
            let _ = std::fs::remove_dir_all(&dir);
            let run = res.unwrap_or_else(|e| panic!("{tag}: {e:?}"));
            assert_eq!(
                run.verdict,
                crate::Verdict::Passed,
                "{tag}: {:?}",
                run.verdict
            );
            assert_eq!(
                (run.stats.distinct, run.stats.generated, run.stats.depth),
                (1, 2, 1),
                "{tag}"
            );
        }
    }

    #[test]
    fn unused_unbounded_choose_in_startup_is_ignored_like_tlc_and_evaluated_one_raises() {
        let dir =
            std::env::temp_dir().join(format!("warpspec-interp-unbounded-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create tempdir");
        std::fs::write(
            dir.join("Inner.tla"),
            "---- MODULE Inner ----\nCONSTANT V\nNone == CHOOSE v : v \\notin V\n====\n",
        )
        .expect("write Inner");
        std::fs::write(
            dir.join("Unused.tla"),
            "---- MODULE Unused ----\nCONSTANT V\nVARIABLE x\nP == INSTANCE Inner\nNone == CHOOSE v : v \\notin V\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        )
        .expect("write Unused");
        std::fs::write(
            dir.join("Unused.cfg"),
            "CONSTANT V = {1}\nCONSTANT None = None\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write Unused cfg");
        let run = crate::check(
            &dir.join("Unused.tla"),
            &dir.join("Unused.cfg"),
            &Options::default(),
            crate::Limits::default(),
        )
        .expect("unused P!None must not refuse startup");
        assert_eq!(run.verdict, crate::Verdict::Passed);
        assert_eq!(
            (run.stats.distinct, run.stats.generated, run.stats.depth),
            (1, 2, 1)
        );

        std::fs::write(
            dir.join("Used.tla"),
            "---- MODULE Used ----\nEXTENDS TLC\nVARIABLE x\nBad == CHOOSE v : PrintT(\"nope\") /\\ v # 1\nInit == x = Bad\nNext == UNCHANGED x\n====\n",
        )
        .expect("write Used");
        std::fs::write(
            dir.join("Used.cfg"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write Used cfg");
        let run = crate::check(
            &dir.join("Used.tla"),
            &dir.join("Used.cfg"),
            &Options::default(),
            crate::Limits::default(),
        )
        .expect("evaluated unbounded CHOOSE returns TLC eval verdict");
        assert!(
            matches!(run.verdict, crate::Verdict::InitError { .. }),
            "expected InitError, got {:?}",
            run.verdict
        );
        assert!(
            run.prints.is_empty(),
            "body must not evaluate: {:?}",
            run.prints
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn constant_view_check_matches_tlc_state_level_builtins() {
        let print_t = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' = x\nV == PrintT(1)\n====\n";
        let prog = load_case(
            "const_view_printt",
            &[("M", print_t)],
            "M",
            "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("the VIEW is checked after startup");
        assert!(matches!(prog.plan.startup.steps.last(),Some(StartupStep::View(r)) if r.name=="V"));

        let tlc_get = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' = x\nV == TLCGet(\"level\")\n====\n";
        load_case(
            "state_view_tlcget",
            &[("M", tlc_get)],
            "M",
            "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("TLCGet VIEW is accepted by TLC");
    }

    #[test]
    fn non_bfs_modes_refuse_possible() {
        let dir = std::env::temp_dir().join(format!(
            "warpspec_interp_non_bfs_possible_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let spec = dir.join("M.tla");
        let cfg = dir.join("M.cfg");
        std::fs::write(
            &spec,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nNever == x = 1\n====\n",
        )
        .expect("write spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n_POSSIBLE Never\n").expect("write cfg");

        let conform_err = crate::conform(
            &spec,
            &cfg,
            &crate::ConformOptions {
                log_text: "{\"x\": 0}\n".into(),
                hidden: 0,
                stutter: false,
                invariants: true,
                max_frontier: 16,
                nearest: 0,
                behavior: false,
            },
            crate::RunConfig::recorded(Options::default(), crate::Limits::default()),
        )
        .expect_err("conform must refuse _POSSIBLE");
        assert!(
            matches!(
                conform_err,
                crate::ConformStop::Stop(Stop::Unsupported(ref m)) if m.contains("_POSSIBLE")
            ),
            "{conform_err:?}"
        );

        let sim_err = crate::simulate(
            &spec,
            &cfg,
            &crate::SimOptions {
                traces: 1,
                depth: 2,
                seed: 1,
                startup_seed: 1,
                replay: None,
                refuse_draws: false,
                file: None,
                workers: 1,
                per_worker: None,
            },
            crate::RunConfig::recorded(Options::default(), crate::Limits::default()),
        )
        .expect_err("simulate must refuse _POSSIBLE");
        assert!(
            matches!(sim_err, Stop::Unsupported(ref m) if m.contains("_POSSIBLE")),
            "{sim_err:?}"
        );

        let cont_opts = Options {
            continue_search: true,
            ..Options::default()
        };
        let cont_err = crate::check(&spec, &cfg, &cont_opts, crate::Limits::default())
            .expect_err("--continue must refuse _POSSIBLE");
        assert!(
            matches!(cont_err, Stop::Unsupported(ref m) if m.contains("_POSSIBLE")),
            "{cont_err:?}"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loaded_hir_records_substitution_boundary_references_across_instances_and_spec_close() {
        use warpspec_sema::hir::{Entry, Expr, ExprKind, Reference};

        fn collect_unchanged_calls(e: &Expr, out: &mut Vec<(Option<Reference>, usize)>) {
            match &e.kind {
                ExprKind::Unchanged(inner) => match &inner.kind {
                    ExprKind::Call(_, args) | ExprKind::CallLocal(_, args) => {
                        out.push((inner.reference(), args.len()));
                    }
                    ExprKind::Local(_) => {
                        out.push((inner.reference(), 0));
                    }
                    _ => collect_unchanged_calls(inner, out),
                },
                ExprKind::And(xs) | ExprKind::Or(xs) | ExprKind::Tuple(xs) => {
                    for x in xs {
                        collect_unchanged_calls(x, out);
                    }
                }
                ExprKind::Let(group, body) => {
                    for d in &group.defs {
                        collect_unchanged_calls(&d.body, out);
                    }
                    collect_unchanged_calls(body, out);
                }
                ExprKind::SquareAct(a, _) | ExprKind::AngleAct(a, _) | ExprKind::Label(a) => {
                    collect_unchanged_calls(a, out);
                }
                ExprKind::If(c, t, f) => {
                    collect_unchanged_calls(c, out);
                    collect_unchanged_calls(t, out);
                    collect_unchanged_calls(f, out);
                }
                _ => {}
            }
        }

        // 1. Module INSTANCE and nested INSTANCE: outside writes Substituted (including implicit
        //    variable substitution `Plain == INSTANCE Leaf`), inside writes Direct, and a plain
        //    root operator stays Direct
        let leaf =
            "---- MODULE Leaf ----\nVARIABLE v\nvars == <<v>>\nInnerStep == UNCHANGED vars\n====\n";
        let mid = "---- MODULE Mid ----\nVARIABLE u\nInner == INSTANCE Leaf WITH v <- u\nMidStep == UNCHANGED Inner!vars\n====\n";
        let root = "---- MODULE Root ----\nVARIABLES x, v\nOuter == INSTANCE Mid WITH u <- x\nPlain == INSTANCE Leaf\nLocalVars == <<x>>\nInit == x = 0 /\\ v = 0\nNext == UNCHANGED Outer!Inner!vars \\/ Outer!MidStep \\/ Outer!Inner!InnerStep \\/ UNCHANGED Plain!vars \\/ UNCHANGED LocalVars\n====\n";
        let prog = load_case(
            "hir_ref_nested",
            &[("Leaf", leaf), ("Mid", mid), ("Root", root)],
            "Root",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("loads nested instance");

        fn find_op<'a>(p: &'a Program, name: &str) -> &'a warpspec_sema::hir::OpDef {
            p.hir
                .ops
                .iter()
                .find(|(_, op)| op.name == name)
                .map(|(_, op)| op)
                .unwrap_or_else(|| panic!("missing op {name}"))
        }
        let next_op = find_op(&prog, "Next");
        let mut root_unchanged = Vec::new();
        collect_unchanged_calls(&next_op.body, &mut root_unchanged);
        assert_eq!(
            root_unchanged,
            vec![
                (
                    Some(Reference {
                        entry: Entry::Substituted,
                        synthetic_args: 0,
                    }),
                    0
                ),
                (
                    Some(Reference {
                        entry: Entry::Substituted,
                        synthetic_args: 0,
                    }),
                    0
                ),
                (
                    Some(Reference {
                        entry: Entry::Direct,
                        synthetic_args: 0,
                    }),
                    0
                ),
            ]
        );
        let mut mid_step = Vec::new();
        collect_unchanged_calls(&find_op(&prog, "Outer!MidStep").body, &mut mid_step);
        assert_eq!(
            mid_step,
            vec![(
                Some(Reference {
                    entry: Entry::Substituted,
                    synthetic_args: 0,
                }),
                0
            )]
        );
        let mut inner_step = Vec::new();
        collect_unchanged_calls(
            &find_op(&prog, "Outer!Inner!InnerStep").body,
            &mut inner_step,
        );
        assert_eq!(
            inner_step,
            vec![(
                Some(Reference {
                    entry: Entry::Direct,
                    synthetic_args: 0,
                }),
                0
            )]
        );

        // 2. SPECIFICATION closing with unread LET INSTANCE defs pruned by spec_close:
        //    Keep == UNCHANGED J!vars retains Entry::Substituted with synthetic_args == args.len()
        //    while internal I!SpecD keeps Entry::Direct
        let spec_leaf = "---- MODULE L ----\nVARIABLE v\nvars == <<v>>\nSpecD == v = 0 /\\ [][UNCHANGED vars]_v\n====\n";
        let spec_main = "---- MODULE M ----\nVARIABLE x\nS_Pruned == LET J == INSTANCE L WITH v <- x\n                Extra == J!vars\n                Keep == UNCHANGED J!vars\n            IN x = 0 /\\ [][Keep]_x\n====\n";
        let pruned_prog = load_case(
            "hir_ref_spec_close_pruned",
            &[("L", spec_leaf), ("M", spec_main)],
            "M",
            "SPECIFICATION S_Pruned\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("loads pruned spec_close");
        let next_expr = pruned_prog.plan.next.as_ref().expect("next expression");
        let mut found = Vec::new();
        collect_unchanged_calls(next_expr, &mut found);
        if let ExprKind::Call(op_id, _) = &next_expr.kind {
            collect_unchanged_calls(&pruned_prog.hir.ops[*op_id].body, &mut found);
        } else if let ExprKind::SquareAct(act, _) = &next_expr.kind
            && let ExprKind::Call(op_id, _) = &act.kind
        {
            collect_unchanged_calls(&pruned_prog.hir.ops[*op_id].body, &mut found);
        }
        assert!(
            !found.is_empty(),
            "expected UNCHANGED reference in closed Keep: {next_expr:?}"
        );
        for (r, argc) in &found {
            let r = r.expect("reference metadata present");
            assert_eq!(r.entry, Entry::Substituted, "Keep must keep Substituted");
            assert!(
                r.is_written_nullary(*argc),
                "synthetic_args must match args.len(): {r:?} vs {argc}"
            );
        }

        // 3. Hygiene-renamed parameterized SPECIFICATION with internal UNCHANGED vars
        let spec_internal = "---- MODULE M ----\nVARIABLE x\nWrap(a) == LET I == INSTANCE L WITH v <- a IN I!SpecD\nS == Wrap(x)\n====\n";
        let internal_prog = load_case(
            "hir_ref_spec_close_internal",
            &[("L", spec_leaf), ("M", spec_internal)],
            "M",
            "SPECIFICATION S\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("loads internal spec_close");
        let next_expr = internal_prog.plan.next.as_ref().expect("next expression");
        let mut internal_found = Vec::new();
        collect_unchanged_calls(next_expr, &mut internal_found);
        if let ExprKind::SquareAct(act, _) = &next_expr.kind
            && let ExprKind::Call(op_id, _) = &act.kind
        {
            collect_unchanged_calls(&internal_prog.hir.ops[*op_id].body, &mut internal_found);
        } else if let ExprKind::Call(op_id, _) = &next_expr.kind {
            collect_unchanged_calls(&internal_prog.hir.ops[*op_id].body, &mut internal_found);
        }
        assert!(
            !internal_found.is_empty(),
            "expected UNCHANGED reference in closed internal SpecD: {next_expr:?}"
        );
        for (r, argc) in &internal_found {
            let r = r.expect("reference metadata present");
            assert_eq!(r.entry, Entry::Direct, "internal SpecD must stay Direct");
            assert!(
                r.is_written_nullary(*argc),
                "synthetic_args must match args.len(): {r:?} vs {argc}"
            );
        }
    }
}
