//! Bind the names that cfg processing can change to the declaration SANY selects for each
//! occurrence, preserving the writer across expansion

use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use hashbrown::HashTable;
use warpspec_sema::binding::{
    Binding, BodySource, BuiltinConstant, DeclKind, DeclSource, InitialBindings, LookupSite,
    Meaning, PlanValue, Resolution, Source, TableId, WrittenOpId,
};
use warpspec_sema::cfg::Table;
use warpspec_sema::hir::{BuiltinId, ConstId, OpId, VarId};
use warpspec_sema::overrides::JavaOverride;
use warpspec_sema::resolve::{References, SiteBinding, Target};
use warpspec_sema::scopes::Scopes;
use warpspec_syntax::lower::{
    self, Ast, Instance, InternalRef, Module, Name, QualifiedName, SiteId,
};
use warpspec_syntax::resolved::DeclKey;

use super::repeats::CfgUse;
use super::{
    ConfigFault, Holding, L, Loader, config, distinct_declarations, refused_reference, unsupported,
    value_err,
};
use crate::error::{Fault, R};
use crate::value::{Dom, Items, Value};

/// The lowered spelling of a name SANY spells canonically, which the loaded definitions
/// are indexed by
pub(super) fn lowered(name: &str) -> &str {
    lower::spelling(name).unwrap_or(name)
}

pub(super) struct Bindings<'a> {
    scopes: &'a Scopes<'a>,
    pub(super) plan: &'a InitialBindings,
    /// The spellings of the declarations and bodies the cfg binds, which lowering makes
    /// ordinary sites and an INSTANCE substitutes at the instantiating module, so the binding
    /// pass looks each occurrence up where it is written. It decides no meaning
    cfg_names: HashSet<String>,
    /// The constants no cfg value reaches, which modules only `-postCondition` loads declare,
    /// each with its spelling
    undefined: HashMap<DeclKey, String>,
}

impl<'a> Bindings<'a> {
    /// The bindings of `plan`, where the spec sees none of the modules named in `option_only`
    pub(super) fn new(
        scopes: &'a Scopes<'a>,
        plan: &'a InitialBindings,
        option_only: &HashSet<String>,
    ) -> Self {
        let cfg_names = plan
            .declarations()
            .iter()
            .map(|(_, d)| lowered(d.name()).to_owned())
            .chain(
                plan.bodies()
                    .iter()
                    .filter(|(_, b)| b.source() != BodySource::Java)
                    .map(|(_, b)| lowered(b.name()).to_owned()),
            )
            .collect();
        let undefined = plan
            .modules()
            .constants()
            .filter(|(owner, ..)| option_only.contains(*owner))
            .map(|(_, key, name)| (key, name.to_owned()))
            .collect();
        Self {
            scopes,
            plan,
            cfg_names,
            undefined,
        }
    }

    /// Whether the cfg binds a declaration or body spelled `name`, which lowering keeps an
    /// ordinary site of
    pub(super) fn affects(&self, name: &str) -> bool {
        self.cfg_names.contains(name)
    }

    /// What the cfg does to the name `name`
    pub(super) fn cfg_use(&self, name: &str) -> CfgUse {
        let replaces_body = self
            .plan
            .bodies()
            .iter()
            .any(|(_, b)| b.source() != BodySource::Java && lowered(b.name()) == name);
        match (replaces_body, self.affects(name)) {
            (true, _) => CfgUse::Body,
            (false, true) => CfgUse::Declaration,
            (false, false) => CfgUse::Unbound,
        }
    }

    /// Give implicit arguments the same caller-owned substitution site as explicit WITH
    pub(super) fn implicit(&self, inst: &mut Instance, group: &[Module]) {
        for m in group {
            for n in m.constants.iter().chain(&m.variables) {
                if inst.params.iter().any(|(p, _)| p == n) {
                    continue;
                }
                let at = inst.subs.iter().position(|(s, _)| s == n);
                let itself = at.is_none_or(|i| matches!(&inst.subs[i].1, Ast::Ident(y) if y == n));
                if !itself || !(self.affects(n) || self.undefined.values().any(|u| u == n)) {
                    continue;
                }
                // expansion leaves calls through a bare `F <- F` in the declaring module,
                // but the caller owns the configured operator, even across nested instances
                let own = caller_operator(n, lower::constant_arity(group, n));
                match at {
                    Some(i) => inst.subs[i].1 = own,
                    None => inst.subs.push((n.clone(), own)),
                }
            }
        }
    }

    pub(super) fn let_overrides(&self) -> HashSet<(Option<String>, String)> {
        let root = self
            .plan
            .declarations()
            .iter()
            .filter(|(_, d)| {
                d.source() != DeclSource::Replacement
                    || self.scopes.let_operator(lowered(d.name())).is_none()
            })
            .map(|(_, d)| (None, lowered(d.name())));
        let scoped = self
            .plan
            .bodies()
            .iter()
            .filter(|(_, b)| b.source() != BodySource::Java)
            .map(|(_, b)| (Some(b.module()), lowered(b.name())));
        self.scopes.let_instance_cfg_overrides(root.chain(scoped))
    }

    /// The walk that binds occurrences, before any is bound
    fn sites<'s>(
        &'s self,
        loader: &'s Loader<'s>,
        written: &'s HashMap<String, OpId>,
    ) -> Sites<'s> {
        let mut sites = Sites {
            bindings: self,
            loader,
            written,
            refs: References::new(
                loader
                    .vars
                    .iter()
                    .map(|(n, &i)| (n.clone(), VarId::from_index(i as usize)))
                    .collect(),
            ),
            internal: HashMap::new(),
            copied_into: None,
            lets: Vec::new(),
            shared: HashMap::new(),
            misread: BTreeSet::new(),
            unloaded: None,
        };
        for name in &self.cfg_names {
            sites.refs.require_bound(name);
        }
        for name in self.undefined.values() {
            sites.refs.require_seen(name);
        }
        sites
    }

    /// The definitions the cfg puts in the place of each name, by the lowered spelling of both
    pub(super) fn replacements(&self) -> HashMap<String, Vec<String>> {
        let plan = self.plan;
        let declarations = (plan.declarations().iter()).map(|(_, d)| (d.name(), d.binding()));
        let bodies = plan.bodies().iter().map(|(_, b)| (b.name(), b.binding()));
        let mut replaced: HashMap<String, Vec<String>> = HashMap::new();
        for (name, binding) in declarations.chain(bodies) {
            if let Binding::Definition(w) = binding {
                let by = lowered(plan.written().get(w).name()).to_owned();
                replaced
                    .entry(lowered(name).to_owned())
                    .or_default()
                    .push(by);
            }
        }
        replaced
    }

    /// Binds every name occurrence of the loaded definitions and ASSUMEs to what the plan's
    /// lookup of it where it is written means, wherever a cfg binding or a Java method
    /// changes what its module wrote
    pub(super) fn references(
        &self,
        loader: &Loader<'_>,
        written: &HashMap<String, OpId>,
    ) -> L<Bound> {
        let mut sites = self.sites(loader, written);
        let mut unloaded = HashMap::new();
        for (i, (d, (owner, _))) in loader.defs.iter().zip(&loader.origins).enumerate() {
            let source = loader
                .replaced_defs
                .get(&OpId::from_index(i))
                .map_or(i, |id| id.index());
            // java helpers share the original Arc and compile with empty references
            // only a cfg copy owns a new tree that needs its source's internal edges
            if loader.homes[source].is_none() {
                continue;
            }
            sites.copied_into = None;
            if let Some(copied) = &loader.defs[source].origin {
                sites.copied_into = loader.homes[source];
                let edges = copied.reads.iter().map(|r| (r.names.as_str(), r));
                sites.internal.extend(edges);
            }
            sites.visit(owner, &d.body)?;
            unloaded.extend(sites.unloaded.take().map(|n| (OpId::from_index(i), n)));
            sites.internal.clear();
        }
        sites.copied_into = None;
        for m in loader.modules {
            for a in &m.assumes {
                sites.visit(&m.name, &a.expr)?;
                if let Some(n) = sites.unloaded.take() {
                    return Err(unsupported(distinct_declarations(&n)));
                }
            }
        }
        Ok(Bound {
            references: sites.refs,
            shared: sites.shared,
            misread: sites.misread,
            unloaded,
        })
    }
}

struct Sites<'a> {
    bindings: &'a Bindings<'a>,
    loader: &'a Loader<'a>,
    written: &'a HashMap<String, OpId>,
    refs: References,
    internal: HashMap<&'a str, &'a InternalRef>,
    /// The loaded module whose INSTANCE copied the text being walked, by its place, none for a
    /// text where its module wrote it
    copied_into: Option<usize>,
    /// The LET definitions around the occurrence, innermost last, each with whether it only
    /// passes on a constant left undefined
    lets: Vec<(String, bool)>,
    /// The definition each occurrence of an [ambiguous](Loader::ambiguous) name reads
    shared: HashMap<SiteId, OpId>,
    /// The names that an occurrence reads another definition of than the loaded one, which the
    /// loader does not know to be [shared](Loader::ambiguous)
    misread: BTreeSet<String>,
    /// A name the cfg binds that an occurrence reads another definition of than the loaded one,
    /// since the last time it was taken
    unloaded: Option<String>,
}

/// What the occurrences of the loaded trees read
pub(super) struct Bound {
    pub(super) references: References,
    /// The definition each occurrence of an [ambiguous](Loader::ambiguous) name reads
    pub(super) shared: HashMap<SiteId, OpId>,
    /// The names some occurrence reads another definition of than the loaded one, which the
    /// loader does not know to be [shared](Loader::ambiguous)
    pub(super) misread: BTreeSet<String>,
    /// Each loaded definition that reads another definition of a name the cfg binds than the
    /// loaded one, with the name
    pub(super) unloaded: HashMap<OpId, String>,
}

impl<'a> Sites<'a> {
    fn visit(&mut self, owner: &str, a: &Ast) -> L<()> {
        if let Ast::Let(defs, body) = a {
            let around = self.lets.len();
            for d in defs {
                let from = d.origin.as_ref().map_or(owner, |from| from.module.as_str());
                let undefined =
                    lower::passed_operator(d).is_some_and(|g| self.reads_undefined(from, g));
                self.lets.push((d.name.clone(), undefined));
            }
            for d in defs {
                let from = d.origin.as_ref().map_or(owner, |from| from.module.as_str());
                self.visit(from, &d.body)?;
            }
            self.visit(owner, body)?;
            self.lets.truncate(around);
            return Ok(());
        }
        if let Ast::Ident(name) | Ast::Apply(name, _) = a {
            self.bind(owner, name)?;
        }
        for child in lower::children(a) {
            self.visit(owner, child)?;
        }
        Ok(())
    }

    /// The module whose scope selects the declaration the occurrence `name` written in module
    /// `owner` denotes, and its name there
    fn writer<'n>(&self, owner: &'n str, name: &'n str) -> (&'n str, &'n str)
    where
        'a: 'n,
    {
        let loader = self.loader;
        // expansion qualifies an internal edge but the edge still denotes its source declaration
        if let Some(&edge) = self.internal.get(name) {
            let source = edge.copied_by.as_ref().unwrap_or(&edge.module);
            let original = loader
                .renamed
                .get(&edge.name)
                .map_or(&edge.name, |(_, n)| n);
            (source.as_str(), original.as_str())
        } else if let Some((module, original)) = loader.renamed.get(name) {
            (module.as_str(), original.as_str())
        } else {
            (owner, name)
        }
    }

    /// Whether `name`, written in module `owner`, reads a constant left undefined, itself or as
    /// what INSTANCEs substitute for a constant of theirs, which TLC resolves to the constant
    /// passed rather than to a definition around it
    fn reads_undefined(&self, owner: &str, name: &str) -> bool {
        let Bindings {
            plan, undefined, ..
        } = self.bindings;
        let unassigned = &self.loader.unassigned;
        if undefined.is_empty() && unassigned.is_empty() {
            return false;
        }
        let (module, original) = self.writer(owner, name);
        if plan.symbol(module, original).is_some_and(|s| {
            undefined.contains_key(&s.key())
                // what an INSTANCE copied reads what it substitutes for the constant
                || (self.copied_into.is_none() && unassigned.contains(&s.key()))
        }) {
            return true;
        }
        if let Some((_, undefined)) = self.lets.iter().rev().find(|(n, _)| n == name) {
            return *undefined;
        }
        let read = match self.loader.ambiguous.contains_key(name) {
            true => (plan.symbol(module, original))
                .and_then(|s| self.loader.implementation(name, s.key(), self.copied_into)),
            false => self.written.get(name).copied(),
        };
        read.is_some_and(|id| {
            let from = &self.loader.origins[id.index()].0;
            lower::passed_operator(&self.loader.defs[id.index()])
                .is_some_and(|g| g != name && self.reads_undefined(from, g))
        })
    }

    /// Binds the occurrence `name` written in module `owner` to what the plan's lookup of it
    /// there means. A declaration as its module wrote it is the loaded namespace's to
    /// implement, so only what a cfg binding or a Java method put in its place is recorded
    fn bind(&mut self, owner: &str, name: &Name) -> L<()> {
        if self.reads_undefined(owner, name) {
            return self.refs.leave_undefined(name).map_err(refused_reference);
        }
        let Bindings { scopes, plan, .. } = self.bindings;
        let (module, original) = self.writer(owner, name);
        if self.loader.ambiguous.contains_key(name.as_str())
            && let Some(function) = name.strip_suffix(lower::FUNCTION_APP)
        {
            let written = original
                .strip_suffix(lower::FUNCTION_APP)
                .unwrap_or(original);
            return self.bind_application(name, function, module, written);
        }
        let resolution = plan.lookup(LookupSite::Occurrence {
            module,
            name: original,
        });
        let rebound = match resolution.source {
            Source::Declaration(id) => {
                let d = plan.declarations().at(id);
                d.kind() == DeclKind::Definition || d.source() == DeclSource::Replacement
            }
            Source::Body(id) => plan.bodies().at(id).source() != BodySource::Java,
            // every occurrence of a name the cfg binds somewhere is recorded, so the resolver
            // never reads the bound declaration's in the place of another of its spelling
            Source::Written | Source::Nothing
                if self.spelled_like(name, original, |n| self.refs.requires_bound(n)) =>
            {
                return self.bind_written(owner, name, resolution);
            }
            Source::Written if let Some(id) = self.told_apart(name, resolution) => {
                return self.bind_to(name, resolution, Target::Operator(id));
            }
            Source::Builtin | Source::Written | Source::Nothing
                if self.spelled_like(name, original, |n| self.refs.requires_seen(n)) =>
            {
                return self.refs.read_as_written(name).map_err(refused_reference);
            }
            Source::Written => {
                if self.misreads(name, resolution) {
                    self.misread.insert(name.to_string());
                }
                return Ok(());
            }
            Source::Builtin | Source::Nothing => return Ok(()),
        };
        let target = match (resolution.meaning, rebound) {
            // a Java method TLC binds to a standard module's body is the module's own
            // operator, which the loaded namespace computes where no builtin does
            (Meaning::Native(java), false) => match self.loader.native_target(java, name) {
                Some(t) => t,
                None => return Ok(()),
            },
            _ => self.target(name, owner, resolution)?,
        };
        if let Some(edge) = self.internal.get(name.as_str())
            && let Some(&copied) = self.written.get(name.as_str())
            && let Some(arity) = scopes.arity(Some(&edge.module), &edge.name)
            && self.loader.defs[copied.index()].params.len() != arity
            && rebound
            // a value stands for the whole application, whatever arguments it passes
            && !matches!(target, Target::Value(_))
        {
            return Err(unsupported(format!(
                "parameterized instance changes the arguments to {name} in {owner}"
            )));
        }
        self.refs
            .bind(
                name,
                SiteBinding {
                    meaning: resolution.meaning,
                    source: resolution.source,
                    target,
                    rebound,
                },
            )
            .map_err(refused_reference)
    }

    /// Whether the occurrence `name`, whose declaration its writer names `original`, ends in
    /// a spelling the resolver `requires` every occurrence of to be recorded
    fn spelled_like(&self, name: &str, original: &str, requires: impl Fn(&str) -> bool) -> bool {
        let base = QualifiedName::parse(name).terminal();
        let renamed = self
            .loader
            .renamed
            .get(base)
            .map_or(base, |(_, n)| n.as_str());
        [name, original, base, renamed].into_iter().any(requires)
    }

    /// Records the occurrence `name` written in module `owner`, of a spelling the cfg binds
    /// elsewhere, that reads a declaration as written: a definition by the loaded copy of its
    /// text, a constant or a name the scope lacks by the lexical frames around it
    fn bind_written(&mut self, owner: &str, name: &Name, r: Resolution) -> L<()> {
        let Bindings { scopes, plan, .. } = self.bindings;
        let missing = || unsupported(format!("cannot bind {name} in module {owner}"));
        let symbol = match r.meaning {
            Meaning::Own(key) => plan.declaration(key),
            Meaning::Variable(_) => return Ok(()),
            Meaning::Absent
            | Meaning::Written(_)
            | Meaning::Value(_)
            | Meaning::Native(_)
            | Meaning::Table(_) => {
                return self
                    .refs
                    .require_local(name, owner)
                    .map_err(refused_reference);
            }
        };
        let target = match symbol.written() {
            Some((m, n)) if scopes.standard_module(m) => {
                let (bi, k) = builtin(n).ok_or_else(missing)?;
                Target::Native(bi, k)
            }
            Some(_)
                if self.written.contains_key(name.as_str())
                    || self.loader.declared.contains_key(&symbol.key()) =>
            {
                let Some(id) = self.reading(name, symbol.key()) else {
                    self.unloaded = Some(name.to_string());
                    return Ok(());
                };
                Target::Operator(id)
            }
            _ => {
                return self
                    .refs
                    .require_local(name, owner)
                    .map_err(refused_reference);
            }
        };
        self.bind_to(name, r, target)
    }

    /// What computes the declaration `key` for the occurrence `name`: the definition loaded for
    /// it, whose value startup keeps, or a copy's [uncached invocation](Loader::at_use) where
    /// startup keeps the value of that copy alone
    fn reading(&self, name: &str, key: DeclKey) -> Option<OpId> {
        let loader = self.loader;
        let kept = loader.kept_at_startup(key);
        let shown = |id: &OpId| {
            let d = &loader.defs[id.index()];
            d.params.is_empty() && loader.effectful_names.contains(&d.name)
        };
        if let Some(&id) = loader.declared.get(&key).filter(|id| kept && shown(id)) {
            return Some(id);
        }
        let id = loader
            .implementation(name, key, self.copied_into)
            .or_else(|| loader.declared.get(&key).copied())?;
        let uncached = loader.at_use.get(&id).copied().filter(|_| !kept);
        Some(uncached.unwrap_or(id))
    }

    /// What the occurrence `name` reads as its module wrote it, where the name alone does not
    /// say. None leaves the occurrence to the resolver, which refuses a shared name where the
    /// definition using it is reached
    fn told_apart(&self, name: &str, r: Resolution) -> Option<OpId> {
        let Meaning::Own(key) = r.meaning else {
            return None;
        };
        let id = self.reading(name, key)?;
        let by_name = self.loader.defs[id.index()].name == name
            && !self.loader.ambiguous.contains_key(name)
            && !self.loader.replaced_defs.contains_key(&id);
        (!by_name).then_some(id)
    }

    /// Binds the occurrence `name` of the application lowering made for the recursive function
    /// `function`, which module `module` names `written`, to that of the function it reads
    fn bind_application(
        &mut self,
        name: &Name,
        function: &str,
        module: &str,
        written: &str,
    ) -> L<()> {
        let r = self.bindings.plan.lookup(LookupSite::Occurrence {
            module,
            name: written,
        });
        let (Source::Written, Meaning::Own(key)) = (r.source, r.meaning) else {
            return Ok(());
        };
        let of = self.loader.implementation(function, key, self.copied_into);
        match of.and_then(|id| self.loader.application(id)) {
            Some(id) => self.bind_to(name, r, Target::Operator(id)),
            None => Ok(()),
        }
    }

    /// Whether the definition loaded under `name` is not the one the occurrence `name` reads,
    /// unless a frame around it binds the name
    fn misreads(&self, name: &str, r: Resolution) -> bool {
        let Meaning::Own(key) = r.meaning else {
            return false;
        };
        let Some((m, _)) = self.bindings.plan.declaration(key).written() else {
            return false;
        };
        !self.bindings.scopes.standard_module(m)
            && self.loader.index.contains_key(name)
            && !self.loader.ambiguous.contains_key(name)
            && (self.loader)
                .implementation(name, key, self.copied_into)
                .is_none()
    }

    /// Records that `target` computes the declaration the occurrence `name` reads as written
    fn bind_to(&mut self, name: &Name, r: Resolution, target: Target) -> L<()> {
        if let Target::Operator(id) = target
            && self.loader.ambiguous.contains_key(name.as_str())
        {
            self.shared.insert(name.site(), id);
        }
        self.refs
            .bind(
                name,
                SiteBinding {
                    meaning: r.meaning,
                    source: r.source,
                    target,
                    rebound: false,
                },
            )
            .map_err(refused_reference)
    }

    /// The loaded implementation of what a cfg binding or a Java method put in the place of
    /// the occurrence `name`
    fn target(&self, name: &str, owner: &str, r: Resolution) -> L<Target> {
        let missing = || unsupported(format!("cannot bind {name} in module {owner}"));
        Ok(match r.meaning {
            Meaning::Written(w) => Target::Operator(self.loader.invocation(w).ok_or_else(missing)?),
            Meaning::Value(c) => Target::Value(ConstId::from_index(c.index())),
            Meaning::Native(java) => self.loader.native_target(java, name).ok_or_else(missing)?,
            Meaning::Table(t) => self.loader.table_target(t).ok_or_else(missing)?,
            Meaning::Own(_) | Meaning::Variable(_) | Meaning::Absent => return Err(missing()),
        })
    }
}

/// The caller's `name`, of `arity` arguments, as an argument an INSTANCE substitutes: a
/// LAMBDA that applies it, or the name alone where it takes none
fn caller_operator(name: &str, arity: usize) -> Ast {
    let read = Name::new(name);
    if arity == 0 {
        return Ast::Ident(read);
    }
    let params: Vec<String> = (1..=arity).map(|i| format!("{name}!{i}")).collect();
    let args = params
        .iter()
        .map(|p| Ast::Ident(Name::new(p.as_str())))
        .collect();
    Ast::Lambda(params, Box::new(Ast::Apply(read, args)))
}

pub(super) fn builtin(name: &str) -> Option<(BuiltinId, usize)> {
    match lower::spelling(name) {
        Some("-.") => Some((BuiltinId::Neg, 1)),
        Some(symbol) => BuiltinId::infix(symbol).map(|bi| (bi, 2)),
        None => BuiltinId::named(name),
    }
}

impl Loader<'_> {
    /// The loaded definition that computes the declaration `key` where a text names it `name`.
    /// An INSTANCE can copy one declaration several times, and a text it copied into the module
    /// `copied_into` reads the copy made beside it
    pub(super) fn implementation(
        &self,
        name: &str,
        key: DeclKey,
        copied_into: Option<usize>,
    ) -> Option<OpId> {
        let (module, written) = self.plan.declaration(key).written()?;
        let copies = |home: Option<usize>| {
            (self.held.get(name).into_iter().flatten())
                .filter(move |h| home.is_none_or(|home| h.home == home))
                .filter(move |h| h.origin.0 == module && h.origin.1 == written)
        };
        let named = || {
            let id = *self.declared.get(&key)?;
            (self.defs[id.index()].name == name).then_some(id)
        };
        copied_into
            .and_then(|home| Holding::agreed(copies(Some(home))))
            .or_else(named)
            .or_else(|| Holding::agreed(copies(None)))
    }

    /// The application lowering made beside the recursive function `of`
    pub(super) fn application(&self, of: OpId) -> Option<OpId> {
        let of = self.replaced_defs.get(&of).copied().unwrap_or(of).index();
        let name = format!("{}{}", self.defs.get(of)?.name, lower::FUNCTION_APP);
        if !self.ambiguous.contains_key(&name) {
            return self.index.get(&name).copied();
        }
        let beside = (self.held.get(&name)?.iter())
            .filter(|h| Some(h.home) == self.homes[of] && h.origin.0 == self.origins[of].0);
        Holding::agreed(beside)
    }

    /// Find the loaded implementation of a Java method, including named copies
    fn native_definition(&self, id: JavaOverride, site: &str) -> Option<OpId> {
        let op = id.operator();
        self.origins
            .iter()
            .enumerate()
            .filter(|(i, (module, name))| {
                module == op.module
                    && name == op.name
                    && self.homes[*i].is_some()
                    && self.defs[*i].params.len() == op.arity
            })
            .min_by_key(|(i, _)| self.defs[*i].name != site)
            .map(|(i, _)| OpId::from_index(i))
    }

    /// The loaded definition of the Java method `java` by its own name
    pub(super) fn native_definition_named(&self, java: JavaOverride) -> Option<OpId> {
        self.native_definition(java, java.operator().name)
    }

    /// What computes the Java method `java` for the occurrence `site`: the evaluator's
    /// builtin, else the loaded definition of the module's that the evaluator computes as it
    pub(super) fn native_target(&self, java: JavaOverride, site: &str) -> Option<Target> {
        let op = java.operator();
        match builtin(op.name) {
            Some((bi, k)) => Some(Target::Native(bi, k)),
            None => self.native_definition(java, site).map(Target::Operator),
        }
    }

    /// The function from argument tuples that holds the table `t`, with the arity its rows
    /// take
    pub(super) fn table_target(&self, t: TableId) -> Option<Target> {
        let value = *self.table_values.get(&t)?;
        Some(Target::Table {
            table: t,
            value,
            arity: self.plan.table(t).arity,
        })
    }

    /// The uncached invocation of the written definition `w`'s body, which every use a
    /// replacement binds reads: TLC evaluates the definition it holds directly, past the
    /// value startup keeps for that definition's own name
    pub(super) fn invocation(&self, w: WrittenOpId) -> Option<OpId> {
        self.written_ops.get(&w).map(|op| op.invocation)
    }

    /// The table `t` as TLC's `OpRcdValue` shows it: every row the cfg wrote, repeats
    /// included, in its order, as its arguments followed by its value
    pub(super) fn table_shown(&self, t: TableId) -> R<String> {
        let mut out = String::from("{");
        for (i, (args, v)) in self.plan.table(t).rows.iter().enumerate() {
            out.push_str(if i == 0 { " <" } else { ", <" });
            for (j, a) in args.iter().chain([v]).enumerate() {
                if j > 0 {
                    out.push_str(", ");
                }
                self.cfg_value(a, DeclKind::Constant)?.write_tla(&mut out);
            }
            out.push('>');
        }
        out.push('}');
        Ok(out)
    }

    /// The name each installed value is known by in TLC's messages: the first declaration or
    /// body the cfg binds it to, a built-in constant's own, or a table's
    pub(super) fn const_names(&self) -> Vec<String> {
        let plan = self.plan;
        let mut names = vec![String::new(); self.const_table.len()];
        let bound = plan
            .declarations()
            .iter()
            .map(|(_, d)| (d.name(), d.binding()))
            .chain(plan.bodies().iter().map(|(_, b)| (b.name(), b.binding())));
        for (name, binding) in bound {
            if let Binding::Value(c) = binding
                && names[c.index()].is_empty()
            {
                names[c.index()] = lowered(name).to_string();
            }
        }
        for (c, v) in plan.values() {
            if let PlanValue::Builtin(b) = v {
                names[c.index()] = b.name().to_string();
            }
        }
        for (t, tbl) in plan.tables() {
            if let Some(c) = self.table_values.get(&t) {
                names[c.index()] = tbl.name.clone();
            }
        }
        names
    }

    /// The function from argument tuples a cfg table gives
    fn table_value(&self, table: &Table, holder: DeclKind) -> R<Value> {
        // OpRcdValue.eval reads the first matching argument tuple
        let mut seen = HashTable::<usize>::with_capacity(table.rows.len());
        let mut rows: Vec<(Value, Value)> = Vec::with_capacity(table.rows.len());
        for (args, v) in &table.rows {
            let args = warpspec_syntax::cfg::Value::Tuple(args.clone());
            let tuple = self.cfg_value(&args, DeclKind::Constant)?;
            let hash = tuple.hash64();
            if seen.find(hash, |&i| rows[i].0 == tuple).is_none() {
                seen.insert_unique(hash, rows.len(), |&i| rows[i].0.hash64());
                rows.push((tuple, self.cfg_value(v, holder)?));
            }
        }
        Value::fun(rows, Dom::Listed, self.cfg_budget)
    }

    /// Records the TLC error `fault` that a declared constant's value raises, which startup
    /// reports before anything can read the value returned in its place. SpecProcessor sorts
    /// no value the cfg gives a definition, so one there stays a refusal
    fn constant_fault(&mut self, holder: DeclKind, id: ConstId, fault: Fault) -> L<Value> {
        if holder != DeclKind::Constant || !fault.is_tlc_error() {
            return Err(value_err(fault));
        }
        self.cfg_faults
            .constants
            .insert(id, fault.message().to_string());
        Ok(Value::Set(Items::small(Vec::new())))
    }

    /// Install the plan's values by their ids, then each table as a function from argument
    /// tuples, and check that every definition and Java method the plan binds is loaded
    pub(super) fn bind_constants(&mut self) -> L<()> {
        let plan = self.plan;
        let mut table = Vec::new();
        for (c, v) in plan.values() {
            table.push(match v {
                PlanValue::Cfg(v) => {
                    let holder = plan.holder(Binding::Value(c));
                    self.cfg_value(v, holder).or_else(|f| {
                        self.constant_fault(holder, ConstId::from_index(c.index()), f)
                    })?
                }
                PlanValue::Builtin(BuiltinConstant::True) => Value::Bool(true),
                PlanValue::Builtin(BuiltinConstant::False) => Value::Bool(false),
                PlanValue::Builtin(BuiltinConstant::Boolean) => {
                    Value::set_sorted(Items::small(vec![Value::Bool(false), Value::Bool(true)]))
                }
            });
        }
        for (t, tbl) in plan.tables() {
            let holder = plan.holder(Binding::Table(t));
            let installed = ConstId::from_index(table.len());
            self.table_values.insert(t, installed);
            match self
                .table_value(tbl, holder)
                .and_then(|v| Ok((v, self.table_shown(t)?)))
            {
                Ok((v, shown)) => {
                    table.push(v);
                    self.table_arity_errors.insert(
                        t,
                        Arc::from(format!(
                            "Attempted to apply the operator {shown}\nwith wrong number of arguments."
                        )),
                    );
                }
                Err(f) => table.push(self.constant_fault(holder, installed, f)?),
            }
        }
        self.const_table = table;
        for (_, w) in plan.written().iter() {
            let by = lowered(w.name());
            if self.implementation(by, w.key(), None).is_none() {
                return Err(unsupported(format!("missing definition of {by}")));
            }
        }
        let natives = plan.declarations().iter().map(|(_, d)| d.binding()).chain(
            plan.bodies()
                .iter()
                .filter(|(_, b)| b.source() != BodySource::Java)
                .map(|(_, b)| b.binding()),
        );
        for binding in natives {
            // TLC takes a Java method of any arity on the right of a `<-`, and meets a
            // mismatch only where it applies the replaced operator
            if let Binding::Native(id) = binding {
                let op = id.operator();
                if self.native_target(id, op.name).is_none() {
                    return Err(unsupported(format!(
                        "missing implementation of {}!{}",
                        op.module, op.name
                    )));
                }
            }
        }
        // TLC's `initializeConstants` binds each constant's declaration, which the spec's
        // occurrences read, apart from the root table, where a loaded Java method of the same
        // name may sit over it
        let root = plan.root_module();
        for n in self
            .modules
            .iter()
            .filter(|m| !self.option_only.contains(&m.name))
            .flat_map(|m| &m.constants)
        {
            let occurrence = LookupSite::Occurrence {
                module: root,
                name: n,
            };
            if !matches!(plan.lookup(occurrence).source, Source::Declaration(_)) {
                return Err(config(
                    ConfigFault::General,
                    format!("the constant {n}, which the cfg gives no value"),
                ));
            }
        }
        Ok(())
    }
}
