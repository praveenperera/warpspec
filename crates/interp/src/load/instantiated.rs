//! What TLC's startup computes of the modules the spec only instantiates. TLC takes each loaded
//! module in turn, so it computes `Z`'s `S` beside the `I!S` that `I == INSTANCE Z` makes, and a
//! text copied with `I!S` reads `Z`'s. Only the copies reach the loaded namespace on their own, so
//! the definitions whose computation shows are loaded for `Z` too, under names no text can write

use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

use warpspec_sema::binding::{InitialBindings, LookupSite, Meaning, SanySymbol};
use warpspec_sema::hir::BuiltinId;
use warpspec_sema::scopes::StartupOrder;
use warpspec_syntax::lower::{self, Ast, CopyOrigin, Def, InternalRef, Module, Name};
use warpspec_syntax::resolved::{DeclKey, ModuleRef, SymbolKind};

use super::bindings::Bindings;
use super::modules::{LoadScope, load_module};
use super::{L, effects, unsupported};

/// The definitions loaded for the modules the spec only instantiates
#[derive(Default)]
pub(super) struct Instantiated {
    /// Those modules, with only the definitions loaded for them
    pub(super) modules: Vec<Module>,
    /// The constants they declare that no cfg value reaches
    pub(super) unassigned: HashSet<DeclKey>,
    /// The definitions of theirs that read one of those constants, which startup computes and
    /// keeps no value of
    pub(super) valueless: HashSet<DeclKey>,
}

/// The name the definition `x` of module `owner` is loaded by beside the copies of it
fn startup_name(x: &str, owner: &str) -> String {
    match x.strip_suffix(lower::FUNCTION_APP) {
        Some(function) => format!("{function}__startup_{owner}{}", lower::FUNCTION_APP),
        None => format!("{x}__startup_{owner}"),
    }
}

/// The names of `modules` whose computation reaches a builtin `shows` picks, where TLC computes
/// some of what a `library` module defines in Java
pub(super) fn names_showing(
    modules: &[Module],
    bindings: &Bindings<'_>,
    library: &HashSet<String>,
    shows: impl Fn(&BuiltinId) -> bool,
) -> HashSet<String> {
    effects::names_reaching(modules, library, &bindings.replacements(), shows)
        .into_iter()
        .map(str::to_owned)
        .collect()
}

/// A definition by the places of its module and of it there
type At = (usize, usize);

/// The modules only an INSTANCE reaches, each as if the spec extended it
struct Group<'a> {
    modules: Vec<Module>,
    plan: &'a InitialBindings,
    /// The name each definition renamed apart was written by, with its module
    renamed: &'a HashMap<String, (String, String)>,
    /// The definition of each declaration
    declared: HashMap<DeclKey, At>,
}

impl<'a> Group<'a> {
    fn of(
        modules: Vec<Module>,
        plan: &'a InitialBindings,
        renamed: &'a HashMap<String, (String, String)>,
    ) -> Self {
        let mut group = Self {
            modules,
            plan,
            renamed,
            declared: HashMap::new(),
        };
        for (m, module) in group.modules.iter().enumerate() {
            for (d, def) in module.defs.iter().enumerate() {
                if let Some(s) = group.symbol(&module.name, &def.name) {
                    group.declared.entry(s.key()).or_insert((m, d));
                }
            }
        }
        group
    }

    fn def(&self, (m, d): At) -> &Arc<Def> {
        &self.modules[m].defs[d]
    }

    /// The name `x` has where a module wrote it
    fn written<'n>(&'n self, x: &'n str) -> &'n str {
        self.renamed.get(x).map_or(x, |(_, n)| n)
    }

    fn symbol(&self, module: &str, x: &str) -> Option<&'a SanySymbol> {
        self.plan.symbol(module, self.written(x))
    }

    /// Whether the definition at `at` is a theorem's or an assumption's statement, which startup
    /// computes for no definition
    fn is_statement(&self, at: At) -> bool {
        let (m, name) = (&self.modules[at.0], &self.def(at).name);
        let statement = format!("{name}{}", lower::THEOREM_STATEMENT);
        name.ends_with(lower::THEOREM_STATEMENT)
            || m.defs.iter().any(|d| d.name == statement)
            || m.assumes.iter().any(|a| a.name.as_ref() == Some(name))
    }

    /// The definition the name `x` in the body of the one at `at` reads
    fn read(&self, at: At, x: &str) -> Option<At> {
        let (m, def) = (&self.modules[at.0], self.def(at));
        let beside = || Some((at.0, m.defs.iter().position(|d| d.name == x)?));
        let scope = match &def.origin {
            Some(from) if from.read(x).is_none() => &from.module,
            _ => &m.name,
        };
        let function = x.strip_suffix(lower::FUNCTION_APP);
        let declared = self
            .symbol(scope, function.unwrap_or(x))
            .filter(|s| s.kind() == SymbolKind::Definition)
            .and_then(|s| self.declared.get(&s.key()).copied());
        let Some((m, d)) = declared else {
            return beside();
        };
        match function {
            None => Some((m, d)),
            Some(_) => {
                let of = &self.modules[m];
                let app = format!("{}{}", of.defs[d].name, lower::FUNCTION_APP);
                Some((m, of.defs.iter().position(|d| d.name == app)?))
            }
        }
    }

    /// The constant without a cfg value that the name `x` in the body of the definition at `at`
    /// reads
    fn unassigned(&self, at: At, x: &str) -> Option<DeclKey> {
        let module = &self.modules[at.0].name;
        let s = self.symbol(module, x)?;
        let r = self.plan.lookup(LookupSite::Occurrence {
            module,
            name: self.written(x),
        });
        (s.kind() == SymbolKind::Constant && matches!(r.meaning, Meaning::Own(_)))
            .then_some(s.key())
    }

    /// The definition at `at` where each name of `reads` is the loaded name of what it reads
    fn loaded(&self, at: At, reads: &[(String, At)]) -> L<Arc<Def>> {
        let name = |at: At| startup_name(&self.def(at).name, &self.modules[at.0].name);
        let def = self.def(at);
        let mut body = def.body.clone();
        for (x, of) in reads {
            body = lower::rename(&body, x, &name(*of)).map_err(|why| {
                unsupported(format!(
                    "{}, which {} defines and only an INSTANCE reaches: {why}",
                    def.name, self.modules[at.0].name
                ))
            })?;
        }
        let renamed = |r: &InternalRef| InternalRef {
            names: (reads.iter())
                .find(|(x, _)| *x == r.names)
                .map_or_else(|| r.names.clone(), |(_, of)| name(*of)),
            ..r.clone()
        };
        let mut loaded = def.with_body(body);
        loaded.name = name(at);
        loaded.origin = (def.origin.as_ref()).map(|from| {
            Arc::new(CopyOrigin {
                reads: from.reads.iter().map(renamed).collect(),
                ..(**from).clone()
            })
        });
        Ok(Arc::new(loaded))
    }
}

impl Instantiated {
    /// Loads what startup computes of `candidates`, whose computation reaches a builtin `shows`
    /// picks, of the declarations no module of `spec` holds. TLC computes some of what a
    /// `library` module defines in Java
    pub(super) fn load<'m>(
        scope: &mut LoadScope<'_>,
        candidates: impl IntoIterator<Item = ModuleRef<'m>>,
        order: &StartupOrder,
        spec: &[Module],
        library: &HashSet<String>,
        shows: impl Fn(&BuiltinId) -> bool,
    ) -> L<Self> {
        let in_spec = |name: &str| spec.iter().any(|m| m.name == name);
        let mut modules = Vec::new();
        for m in candidates {
            // the uses of an instance that does not expand are refused where they are evaluated
            if !in_spec(m.name()) && !library.contains(m.name()) {
                let _ = load_module(scope, m.name(), &mut modules);
            }
        }
        modules.retain(|m| !in_spec(&m.name) && !library.contains(&m.name));
        let shown = names_showing(&modules, scope.bindings, library, shows);
        if shown.is_empty() {
            return Ok(Self::default());
        }
        let plan = scope.bindings.plan;
        let group = Group::of(modules, plan, &scope.scoping.renamed);
        let held: HashSet<DeclKey> = spec
            .iter()
            .flat_map(|m| m.defs.iter().map(move |d| (m, d)))
            .filter_map(|(m, d)| Some(group.symbol(&m.name, &d.name)?.key()))
            .collect();
        let mut work: VecDeque<At> = (group.declared.iter())
            .filter(|(key, at)| {
                let d = group.def(**at);
                d.params.is_empty()
                    && shown.contains(&d.name)
                    && order.turn(**key).is_some()
                    && !held.contains(*key)
                    && !group.is_statement(**at)
            })
            .map(|(_, at)| *at)
            .collect();
        let mut reads: HashMap<At, Vec<(String, At)>> = HashMap::new();
        let mut valueless: HashSet<At> = HashSet::new();
        let mut unassigned = HashSet::new();
        while let Some(at) = work.pop_front() {
            if reads.contains_key(&at) {
                continue;
            }
            let mut of = Vec::new();
            for x in lower::free_names_of(group.def(at)) {
                if let Some(read) = group.read(at, &x) {
                    work.push_back(read);
                    of.push((x, read));
                } else if let Some(constant) = group.unassigned(at, &x) {
                    if group.def(at).origin.is_some() {
                        return Err(unsupported(format!(
                            "{}, which startup computes for {} alone, where no cfg value reaches the constant {x} its INSTANCE passes on",
                            group.def(at).name,
                            group.modules[at.0].name
                        )));
                    }
                    unassigned.insert(constant);
                    valueless.insert(at);
                }
            }
            of.sort_unstable();
            reads.insert(at, of);
        }
        loop {
            let found: Vec<At> = (reads.iter())
                .filter(|(at, of)| {
                    !valueless.contains(*at) && of.iter().any(|(_, r)| valueless.contains(r))
                })
                .map(|(at, _)| *at)
                .collect();
            if found.is_empty() {
                break;
            }
            valueless.extend(found);
        }
        let mut loaded = Vec::new();
        let mut renamed = Vec::new();
        for (i, m) in group.modules.iter().enumerate() {
            let mut defs = Vec::new();
            for (j, d) in m.defs.iter().enumerate() {
                let Some(of) = reads.get(&(i, j)) else {
                    continue;
                };
                let def = group.loaded((i, j), of)?;
                let written = group.written(&d.name).to_owned();
                renamed.push((def.name.clone(), (m.name.clone(), written)));
                defs.push(def);
            }
            if !defs.is_empty() {
                loaded.push(Module {
                    name: m.name.clone(),
                    defs,
                    ..Module::default()
                });
            }
        }
        let valueless = (group.declared.iter())
            .filter(|(_, at)| valueless.contains(*at))
            .map(|(key, _)| *key)
            .collect();
        scope.scoping.renamed.extend(renamed);
        Ok(Self {
            modules: loaded,
            unassigned,
            valueless,
        })
    }
}

/// Points each text an INSTANCE copied into `modules` at the values startup keeps of what it
/// reads there, as TLC's copies read the instantiated module's own definitions. `renamed` gains
/// the names it reads them by
pub(super) fn read_originals(
    modules: &mut [Module],
    plan: &InitialBindings,
    order: &StartupOrder,
    valueless: &HashSet<DeclKey>,
    shown: &HashSet<String>,
    renamed: &mut HashMap<String, (String, String)>,
) {
    let mut kept: HashSet<DeclKey> = HashSet::new();
    for (m, d) in modules
        .iter()
        .flat_map(|m| m.defs.iter().map(move |d| (m, d)))
    {
        if !d.params.is_empty() || !shown.contains(&d.name) {
            continue;
        }
        let (module, name) = match renamed.get(&d.name) {
            Some((module, x)) => (module, x),
            None => (&m.name, &d.name),
        };
        kept.extend(
            (plan.symbol(module, name).map(SanySymbol::key))
                .filter(|key| order.turn(*key).is_some() && !valueless.contains(key)),
        );
    }
    if kept.is_empty() {
        return;
    }
    let mut originals = Originals {
        plan,
        kept,
        written: renamed.clone(),
        renamed,
    };
    for m in modules {
        for d in &mut m.defs {
            if let Some(read) = originals.definition(d) {
                *d = read;
            }
        }
        for a in &mut m.assumes {
            a.expr = originals.lets(&a.expr);
        }
    }
}

/// The walk of [`read_originals`]
struct Originals<'a> {
    plan: &'a InitialBindings,
    /// The declarations whose value startup keeps, where computing it again shows
    kept: HashSet<DeclKey>,
    /// The names the modules write apart already
    written: HashMap<String, (String, String)>,
    renamed: &'a mut HashMap<String, (String, String)>,
}

impl Originals<'_> {
    /// `d` reading the originals, none where nothing in it does
    fn definition(&mut self, d: &Def) -> Option<Arc<Def>> {
        let mut names = HashMap::new();
        for r in d.origin.iter().flat_map(|from| &from.reads) {
            let module = r.copied_by.as_ref().unwrap_or(&r.module);
            let x = self.written.get(&r.name).map_or(&r.name, |(_, x)| x);
            if (self.plan.symbol(module, x)).is_some_and(|s| self.kept.contains(&s.key())) {
                let name = startup_name(x, module);
                (self.renamed).insert(name.clone(), (module.clone(), x.clone()));
                names.insert(r.names.as_str(), name);
            }
        }
        let body = self.lets(&read_by(&d.body, &names));
        (body != d.body).then(|| Arc::new(d.with_body(body)))
    }

    /// `a` with the definitions of each LET reading the originals
    fn lets(&mut self, a: &Ast) -> Ast {
        let mut a = lower::map_children(a, &mut |c| self.lets(c));
        if let Ast::Let(defs, _) = &mut a {
            for d in defs {
                if let Some(read) = d.origin.is_some().then(|| self.definition(d)).flatten() {
                    *d = read;
                }
            }
        }
        a
    }
}

/// `a` where each name of `names` reads the definition without parameters it gives, past the
/// parameters an INSTANCE adds to its copy
fn read_by(a: &Ast, names: &HashMap<&str, String>) -> Ast {
    match a {
        Ast::Ident(n) | Ast::Apply(n, _) if let Some(name) = names.get(n.as_str()) => {
            Ast::Ident(Name::new(name.as_str()).with_origin(n.origin()))
        }
        _ if names.is_empty() => a.clone(),
        _ => lower::map_children(a, &mut |c| read_by(c, names)),
    }
}
