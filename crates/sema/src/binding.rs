//! What every name of the spec means once the cfg is bound, in TLC's order
//! (`SpecProcessor.processSpec`), owned once for every engine.
//!
//! [`InitialBindings`] is the only owner of name meaning. A consumer asks it one question,
//! [`InitialBindings::lookup`], for one [`LookupSite`], and gets one [`Resolution`]: what the
//! name means ([`Meaning`]) and which step of TLC's processing put it there ([`Source`]). No
//! consumer retries a lookup by spelling, reads a second table or guesses from a level.
//!
//! TLC answers two kinds of lookup:
//!
//! - a cfg field and the right side of a `<-` read TLC's root table (`defns`), filled by
//!   name ([`LookupSite::Root`]);
//! - an occurrence written in a module reads `SymbolNodeValueLookupProvider.lookup`: the
//!   value or definition the cfg set on the declaration SANY selects there, else the one set
//!   on the first body that declaration reads (outermost substituting bare `INSTANCE` wrapper
//!   first), else the declaration as written ([`LookupSite::Occurrence`]). TLC's generated
//!   `_POSSIBLE` module extends the root, so a reference it makes reads the root's scope that
//!   way too, after every config check ([`LookupSite::Generated`]).
//!
//! [`SpecProcessor::plan`] fills both tables in the order `processSpec` does:
//!
//! 1. TLC's predefined `TRUE`, `FALSE` and `BOOLEAN` (values) and `STRING` (the Java method
//!    `Strings.STRING`);
//! 2. the root module's values `X = v` and tables `F(a) = v` on the root's constants and
//!    definitions (`initializeConstants`), refusing a constant given neither a value nor a
//!    `<-` (2222);
//! 3. the module-scoped values `X = [M]v` on the bodies of `M`'s definitions, module by
//!    module in SANY's order, with no check of the name or the module
//!    (`initializeModConstants`);
//! 4. the Java methods of every loaded module TLC has a class for, those TLC loads itself to
//!    write a trace included, on their operators' bodies and by name in the root's table
//!    (`processModuleOverrides`), over any value there;
//! 5. the root module's replacements `X <- Y` on its constants, then its definitions
//!    (`getOverrides`): `Y` replaced itself (2223), `Y` undefined (2224), a definition `Y`
//!    of another arity than the definition `X` (2225), then any `X` never matched (2226);
//! 6. the module-scoped replacements `X <-[M] Y` on the bodies of `M`'s definitions, module
//!    by module in SANY's order (`getModOverrides`), with the same checks against the table
//!    step 5 left, a module's unmatched `X` reported once its definitions are done (2226);
//! 7. a module-scoped replacement naming no module of the spec (2245);
//! 8. declared constant arity checks run later, at the declaring module's startup step
//!
//! A replacement by a definition binds the definition's written body: TLC evaluates the
//! `OpDefNode` it holds directly, past any override of that definition's own body. Each such
//! definition gets a [`WrittenOpId`], apart from the definition every use of its name reads.
//! What startup folds into the root table afterwards is the interpreter's to record, by
//! declaration identity; the plan answers before any fold.
//!
//! The plan's identities have private constructors, so no engine can make a binding the cfg
//! did not:
//!
//! ```compile_fail
//! use warpspec_sema::binding::{Binding, WrittenOpId};
//! let _ = Binding::Definition(WrittenOpId(0));
//! ```

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::Arc;

use warpspec_syntax::lower::{QualifiedName, canonical_name};
use warpspec_syntax::resolved::{self, BodyKey, DeclKey, Level, SymbolKind};

use crate::cfg::{CfgBase, ScopedValue, Table, Value};
use crate::overrides::{JavaOverride, installed_method};

/// A definition whose written body a replacement binds, apart from the definition every use
/// of its name reads
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct WrittenOpId(u32);

/// A value the plan binds: the cfg's, or one of TLC's built-in constants
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConstId(u32);

impl ConstId {
    /// Its place among [`InitialBindings::values`]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// An operator table `F(a, b) = v` of the cfg
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TableId(u32);

/// A declaration of the root module's scope the cfg binds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RootDeclId(u32);

/// A definition body the cfg or a Java method binds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BodyId(u32);

/// What a declaration or a body reads in place of what its module wrote
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binding {
    /// The written body of a definition, through a `<-`
    Definition(WrittenOpId),
    /// A value, through `=` or a `<-` of a valued name or a built-in constant
    Value(ConstId),
    /// TLC's Java method
    Native(JavaOverride),
    /// An operator table `F(a, b) = v`
    Table(TableId),
}

impl Binding {
    fn meaning(self) -> Meaning {
        match self {
            Binding::Definition(w) => Meaning::Written(w),
            Binding::Value(c) => Meaning::Value(c),
            Binding::Native(j) => Meaning::Native(j),
            Binding::Table(t) => Meaning::Table(t),
        }
    }
}

/// TLC's built-in constants, which its table holds as values. `STRING` is not one: TLC
/// holds it as the Java method [`JavaOverride::Strings`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinConstant {
    True,
    False,
    Boolean,
}

impl BuiltinConstant {
    const ALL: [Self; 3] = [Self::True, Self::False, Self::Boolean];

    /// The name TLA+ writes it by
    pub fn name(self) -> &'static str {
        match self {
            Self::True => "TRUE",
            Self::False => "FALSE",
            Self::Boolean => "BOOLEAN",
        }
    }
}

/// A value a [`Meaning::Value`] holds
#[derive(Clone, Debug, PartialEq)]
pub enum PlanValue {
    /// The value the cfg wrote
    Cfg(Value),
    /// One of TLC's built-in constants
    Builtin(BuiltinConstant),
}

/// What a name means where it is looked up: the one answer every consumer reads
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Meaning {
    /// The declaration SANY selects, as its module wrote it: a definition, or a constant of
    /// an instantiated module, which the instance substitutes
    Own(DeclKey),
    /// The written body of a definition, which a `<-` put in the name's place
    Written(WrittenOpId),
    /// A value: the cfg's, or `TRUE`, `FALSE` or `BOOLEAN`
    Value(ConstId),
    /// A Java method's value, `STRING` included
    Native(JavaOverride),
    /// An operator table `F(a) = v`
    Table(TableId),
    /// A state variable, which only an occurrence reads; TLC's root table holds none
    Variable(DeclKey),
    /// Nothing: undefined, hidden from the root, or (for an occurrence) a name only the
    /// lexical frames around it can bind
    Absent,
}

/// Which step of TLC's processing put a [`Meaning`] where a lookup found it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// TLC's predefined `TRUE`, `FALSE`, `BOOLEAN` or `STRING`, which no module declares
    Builtin,
    /// The declaration as written, which nothing binds
    Written,
    /// A binding the cfg set on the declaration SANY selects: `X = v`, `F(a) = v` or `X <- Y`
    Declaration(RootDeclId),
    /// A binding on the first body layer that holds one
    Body(BodyId),
    /// No step: the lookup found nothing
    Nothing,
}

/// The one answer of [`InitialBindings::lookup`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resolution {
    /// What the name means
    pub meaning: Meaning,
    /// Which step put it there
    pub source: Source,
}

impl Resolution {
    const ABSENT: Resolution = Resolution {
        meaning: Meaning::Absent,
        source: Source::Nothing,
    };
}

/// Where a name is looked up, which decides the table TLC reads
#[derive(Clone, Copy, Debug)]
pub enum LookupSite<'n> {
    /// A cfg field, or the right side of a `<-`: TLC's root table (`defns`) as
    /// `processSpec` leaves it, before startup folds any definition
    Root(&'n str),
    /// A name written in module `module`'s body, in its lowered spelling
    Occurrence { module: &'n str, name: &'n str },
    /// A reference TLC's generated `_POSSIBLE` module makes to a cfg predicate: the root's
    /// scope read as an occurrence, once every config check has run
    Generated(&'n str),
}

/// A definition whose written body a replacement binds
#[derive(Clone, Debug)]
pub struct WrittenDefinition {
    name: String,
    arity: usize,
    level: Option<Level>,
    key: DeclKey,
}

impl WrittenDefinition {
    /// Its name in the root module's scope
    pub fn name(&self) -> &str {
        &self.name
    }

    /// How many arguments it takes
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// The level SANY gave its body, `None` where SANY did not level-check it
    pub fn level(&self) -> Option<Level> {
        self.level
    }

    /// Its declaration in the root module's scope
    pub fn key(&self) -> DeclKey {
        self.key
    }
}

/// The definitions replacements bind by their written bodies
#[derive(Clone, Debug, Default)]
pub struct WrittenDefinitions(Vec<WrittenDefinition>);

impl WrittenDefinitions {
    /// Every written definition, with its id
    pub fn iter(&self) -> impl Iterator<Item = (WrittenOpId, &WrittenDefinition)> {
        self.0
            .iter()
            .enumerate()
            .map(|(i, w)| (WrittenOpId(i as u32), w))
    }

    /// The written definition `id` names
    pub fn get(&self, id: WrittenOpId) -> &WrittenDefinition {
        &self.0[id.0 as usize]
    }

    fn intern(&mut self, def: &SanyDef) -> WrittenOpId {
        if let Some(i) = self.0.iter().position(|w| w.key == def.key) {
            return WrittenOpId(i as u32);
        }
        self.0.push(WrittenDefinition {
            name: def.name.clone(),
            arity: def.arity,
            level: def.level,
            key: def.key,
        });
        WrittenOpId(self.0.len() as u32 - 1)
    }
}

/// Whether a root declaration is a constant or a definition
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Constant,
    Definition,
}

/// How the cfg bound a root declaration
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclSource {
    /// `X = v`
    Value,
    /// `F(a) = v`
    Table,
    /// `X <- Y`
    Replacement,
}

/// A declaration of the root module's scope and what the cfg bound it to
#[derive(Clone, Debug)]
pub struct DeclarationBinding {
    name: String,
    kind: DeclKind,
    arity: usize,
    key: DeclKey,
    binding: Binding,
    source: DeclSource,
}

impl DeclarationBinding {
    /// The name the root module's scope gives it
    pub fn name(&self) -> &str {
        &self.name
    }

    /// A constant or a definition
    pub fn kind(&self) -> DeclKind {
        self.kind
    }

    /// How many arguments it takes
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// The declaration SANY's root scope selects for its name, which TLC sets the binding on
    pub fn key(&self) -> DeclKey {
        self.key
    }

    /// What the cfg bound it to
    pub fn binding(&self) -> Binding {
        self.binding
    }

    /// Which kind of cfg entry bound it
    pub fn source(&self) -> DeclSource {
        self.source
    }
}

/// The root declarations the cfg binds, in TLC's order
#[derive(Clone, Debug, Default)]
pub struct DeclarationBindings(Vec<DeclarationBinding>);

impl DeclarationBindings {
    /// Every bound root declaration, with its id
    pub fn iter(&self) -> impl Iterator<Item = (RootDeclId, &DeclarationBinding)> {
        self.0
            .iter()
            .enumerate()
            .map(|(i, d)| (RootDeclId(i as u32), d))
    }

    /// The bound root declaration `key` selects
    pub fn get(&self, key: DeclKey) -> Option<(RootDeclId, &DeclarationBinding)> {
        self.iter().find(|(_, d)| d.key == key)
    }

    /// The binding `id` names
    pub fn at(&self, id: RootDeclId) -> &DeclarationBinding {
        &self.0[id.0 as usize]
    }

    fn set(&mut self, entry: DeclarationBinding) -> RootDeclId {
        match self.0.iter().position(|d| d.key == entry.key) {
            Some(i) => {
                self.0[i] = entry;
                RootDeclId(i as u32)
            }
            None => {
                self.0.push(entry);
                RootDeclId(self.0.len() as u32 - 1)
            }
        }
    }
}

/// Where a body binding came from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodySource {
    /// `X = [M]v`
    ScopedValue,
    /// TLC's Java method
    Java,
    /// `X <-[M] Y`
    ScopedReplacement,
}

/// A body and what it reads in place of what its module wrote
#[derive(Clone, Debug)]
pub struct BodyBinding {
    body: BodyKey,
    module: String,
    name: String,
    source: BodySource,
    binding: Binding,
}

impl BodyBinding {
    /// The body, which every declaration sharing it reads
    pub fn body(&self) -> BodyKey {
        self.body
    }

    /// The module whose definition the setting entry named
    pub fn module(&self) -> &str {
        &self.module
    }

    /// The definition's name in that module's scope
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The step of TLC's processing that set it
    pub fn source(&self) -> BodySource {
        self.source
    }

    /// What the body reads
    pub fn binding(&self) -> Binding {
        self.binding
    }
}

/// The final binding of every bound body, the last TLC set
#[derive(Clone, Debug, Default)]
pub struct BodyBindings {
    records: Vec<BodyBinding>,
    active: HashMap<BodyKey, BodyId>,
}

impl BodyBindings {
    /// Every active binding in the order TLC installed it
    pub fn iter(&self) -> impl Iterator<Item = (BodyId, &BodyBinding)> {
        self.records.iter().enumerate().filter_map(|(i, b)| {
            let id = BodyId(i as u32);
            (self.active.get(&b.body) == Some(&id)).then_some((id, b))
        })
    }

    /// The immutable binding named by a resolution, even after a subsequent override
    pub fn at(&self, id: BodyId) -> &BodyBinding {
        &self.records[id.0 as usize]
    }

    fn reads(&self, layers: &[BodyKey]) -> Option<(BodyId, &BodyBinding)> {
        layers
            .iter()
            .find_map(|key| self.active.get(key).map(|&id| (id, self.at(id))))
    }

    fn set(&mut self, entry: BodyBinding) -> BodyId {
        let id = BodyId(self.records.len() as u32);
        self.active.insert(entry.body, id);
        self.records.push(entry);
        id
    }
}

/// Why the cfg cannot be bound
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanError {
    /// TLC's own configuration error, with its message (exit 151)
    Config(String),
    /// A binding TLC accepts but evaluates in a way no engine here reproduces
    Refusal(PlanRefusal),
}

/// A binding TLC accepts that no engine reproduces, refused before any answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanRefusal {
    /// A loaded module or a selected body has no resolved identity
    UnresolvedModule { module: String },
    /// Generating the tracking module installs a Java method over a scoped replacement
    PossibleRebind { module: String, name: String },
    /// Two distinct modules of one name, whose scopes one table by name cannot tell apart
    DuplicateModule { module: String },
    /// A state variable whose name TLC's root table holds for a loaded Java method, which
    /// TLC then reads in the variable's place
    VariableNamedLikeMethod {
        variable: String,
        module: &'static str,
        method: &'static str,
    },
    /// A replacement by a written definition another binding shares the body of, whose
    /// startup value TLC keeps on one but not the other
    SharedWrittenBody { replaced: String, by: String },
    /// A CONSTRAINT or ACTION_CONSTRAINT naming a definition whose body a module-scoped value
    /// or `<-` binds, which another reference reads: TLC's processing of the field stores the
    /// constraint on the definition's node in the binding's place, so those references then
    /// read the definition as written
    ConstraintOverScopedBinding { field: &'static str, name: String },
}

impl fmt::Display for PlanRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnresolvedModule { module } => write!(
                f,
                "the loaded module {module} has no resolved scope or body"
            ),
            Self::PossibleRebind { module, name } => write!(
                f,
                "_POSSIBLE reinstalls the Java method for {module}!{name} over a scoped override"
            ),
            Self::DuplicateModule { module } => write!(
                f,
                "two modules named {module}, whose scopes the cfg's bindings cannot tell apart"
            ),
            Self::VariableNamedLikeMethod {
                variable,
                module,
                method,
            } => write!(
                f,
                "the variable {variable}, whose name TLC's table holds for the Java method {module}!{method}, which TLC reads in the variable's place"
            ),
            Self::SharedWrittenBody { replaced, by } => write!(
                f,
                "the cfg replaces {replaced} by {by}, whose scoped body and written definition cannot share a startup value"
            ),
            Self::ConstraintOverScopedBinding { field, name } => write!(
                f,
                "the {field} {name}, whose body a module-scoped cfg binding binds where another reference reads it, which TLC's processing of the {field} discards"
            ),
        }
    }
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PlanError::Config(m) => f.write_str(m),
            PlanError::Refusal(r) => r.fmt(f),
        }
    }
}

impl std::error::Error for PlanError {}

/// A definition as SANY lists it in a module's `getOpDefs()`
#[derive(Clone, Debug)]
struct SanyDef {
    name: String,
    arity: usize,
    level: Option<Level>,
    key: DeclKey,
    body: Option<BodyKey>,
    /// LOCAL and outside the module's own scope: only a module it extends wrote it
    foreign_local: bool,
}

/// A constant as SANY's module table lists it
#[derive(Clone, Debug)]
struct SanyConstant {
    name: String,
    arity: usize,
    key: DeclKey,
}

/// A module as SANY's module table holds it
#[derive(Clone, Debug)]
struct SanyModule {
    name: String,
    constants: Vec<SanyConstant>,
    definitions: Vec<SanyDef>,
}

/// A name of a module's scope as SANY's symbol table resolves it, which is what every
/// reference written in that module reads
#[derive(Clone, Debug)]
pub struct SanySymbol {
    key: DeclKey,
    kind: SymbolKind,
    arity: usize,
    level: Option<Level>,
    exported: bool,
    layers: Vec<BodyKey>,
    written: Option<(String, String)>,
}

impl SanySymbol {
    /// Whether another module can import this name
    pub fn is_exported(&self) -> bool {
        self.exported
    }

    /// The declaration SANY selects
    pub fn key(&self) -> DeclKey {
        self.key
    }

    /// What it denotes
    pub fn kind(&self) -> SymbolKind {
        self.kind
    }

    /// The number of arguments it takes
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// The level SANY gave a definition's body, `None` for a declaration or where SANY did
    /// not level-check it
    pub fn level(&self) -> Option<Level> {
        self.level
    }

    /// For a definition, the module that wrote the text it copies and its name there, an
    /// operator symbol by its lowered spelling
    pub fn written(&self) -> Option<(&str, &str)> {
        self.written.as_ref().map(|(m, n)| (m.as_str(), n.as_str()))
    }

    /// For a definition, the bodies a use of it evaluates, its own first and then each
    /// instance substitution's it is copied through
    pub fn layers(&self) -> &[BodyKey] {
        &self.layers
    }
}

/// The modules SANY analyzed, in its order (dependencies first, the root last), with the
/// constants and definitions each module's scope lists in SANY's order, the resolved scope of
/// every module, inner modules included, and the modules TLC loads beside them
#[derive(Clone, Debug)]
pub struct LoadedModules {
    /// The modules TLC processes the cfg against, in SANY's order
    modules: Vec<SanyModule>,
    /// Which of them is the root
    root: usize,
    scopes: HashMap<String, HashMap<String, SanySymbol>>,
    /// Every declaration any scope selects, by its identity
    decls: HashMap<DeclKey, SanySymbol>,
}

impl LoadedModules {
    /// Resolve all modules in TLC order, without making implicit or generated names visible
    pub fn of(spec: &resolved::Spec<'_>, loaded: &[String]) -> Result<Self, PlanError> {
        let root = spec.root();
        let modules: Vec<SanyModule> = loaded
            .iter()
            .map(|name| {
                spec.modules().find(|m| m.name() == name).ok_or_else(|| {
                    PlanError::Refusal(PlanRefusal::UnresolvedModule {
                        module: name.clone(),
                    })
                })
            })
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .map(|m| SanyModule {
                name: m.name().to_string(),
                constants: m
                    .constants()
                    .into_iter()
                    .map(|c| SanyConstant {
                        key: c.key,
                        name: c.name,
                        arity: c.arity,
                    })
                    .collect(),
                definitions: m
                    .definitions()
                    .map(|d| SanyDef {
                        name: d.name().to_string(),
                        arity: d.arity(),
                        level: d.level(),
                        key: d.key(),
                        body: d.body_layers().first().copied(),
                        // a LOCAL definition the module's own scope selects, as a root's
                        // LOCAL INSTANCE brings in, is its own; one only an extended module
                        // wrote is not in its scope
                        foreign_local: d.is_local()
                            && m.symbol(d.name()).is_none_or(|s| s.key() != d.key()),
                    })
                    .collect(),
            })
            .collect();
        let root = modules
            .iter()
            .position(|m| m.name == root.name())
            .expect("TLC loads the root module it checks");
        let mut scopes = HashMap::new();
        let mut decls = HashMap::new();
        let mut seen: HashMap<String, resolved::ModuleRef<'_>> = HashMap::new();
        let mut pending: Vec<resolved::ModuleRef<'_>> = spec.modules().collect();
        while !pending.is_empty() {
            let mut inner = Vec::new();
            for m in pending {
                match seen.get(m.name()) {
                    Some(first) if *first == m => continue,
                    Some(_) => {
                        return Err(PlanError::Refusal(PlanRefusal::DuplicateModule {
                            module: m.name().to_string(),
                        }));
                    }
                    None => {}
                }
                seen.insert(m.name().to_string(), m);
                let scope = scope_of(m);
                for s in scope.values() {
                    decls.entry(s.key).or_insert_with(|| s.clone());
                }
                scopes.insert(m.name().to_string(), scope);
                inner.extend(m.inner_modules());
            }
            pending = inner;
        }
        Ok(LoadedModules {
            modules,
            root,
            scopes,
            decls,
        })
    }

    /// Module order used for substitutions and definition visits, including implicit modules
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.modules.iter().map(|m| m.name.as_str())
    }

    /// Every constant the modules declare, with the first module that lists it, which wrote it
    pub fn constants(&self) -> impl Iterator<Item = (&str, DeclKey, &str)> {
        let mut seen = HashSet::new();
        self.modules
            .iter()
            .flat_map(|m| {
                m.constants
                    .iter()
                    .map(|c| (m.name.as_str(), c.key, lowered(&c.name)))
            })
            .filter(move |(_, key, _)| seen.insert(*key))
    }

    /// First module whose constant table contains this exact declaration
    pub fn constant_owner(&self, key: DeclKey) -> Option<&str> {
        self.modules
            .iter()
            .find(|m| m.constants.iter().any(|c| c.key == key))
            .map(|m| m.name.as_str())
    }

    fn root(&self) -> &SanyModule {
        &self.modules[self.root]
    }

    /// What `name`, in its lowered spelling, denotes in module `module`'s body
    fn symbol(&self, module: &str, name: &str) -> Option<&SanySymbol> {
        self.scopes.get(module)?.get(&*sany_spelling(name))
    }
}

/// Every name module `m`'s body can name, by SANY's spelling
fn scope_of(m: resolved::ModuleRef<'_>) -> HashMap<String, SanySymbol> {
    m.symbols()
        .map(|(name, s)| {
            let def = s.definition();
            let written = def.and_then(|d| {
                let w = d.written();
                let module = w.defined_in()?.name().to_string();
                Some((module, lowered(w.name()).to_string()))
            });
            let symbol = SanySymbol {
                key: s.key(),
                kind: s.kind(),
                arity: s.arity(),
                level: def.and_then(|d| d.level()),
                exported: def.is_none_or(|d| !d.is_local()),
                layers: def.map(|d| d.body_layers()).unwrap_or_default(),
                written,
            };
            (name.to_string(), symbol)
        })
        .collect()
}

/// The lowered spelling of a name SANY spells canonically
fn lowered(name: &str) -> &str {
    warpspec_syntax::lower::spelling(name).unwrap_or(name)
}

/// Whether TLC has a Java class for module `m`, whose methods it binds by module and name
/// whatever copy of the module the spec loads: a modified copy is refused before any plan
/// (`shadow`) unless it is a [`crate::shadow::source_only_copy`] defining none of the module's
/// Java overrides, so every matching override here belongs to the built-in text or an identical
/// copy
fn java_module(m: &str) -> bool {
    crate::shadow::is_standard_module(m) || crate::shadow::is_java_bundled(m)
}

/// What a root table entry holds and which step put it there
#[derive(Clone, Copy, Debug)]
struct RootEntry {
    meaning: Meaning,
    source: Source,
}

/// What the cfg binds every declaration and body of the spec to, checked as TLC checks it,
/// with the SANY tables every lookup reads
#[derive(Clone, Debug)]
pub struct InitialBindings {
    sany: Arc<LoadedModules>,
    written: WrittenDefinitions,
    declarations: DeclarationBindings,
    bodies: BodyBindings,
    root: HashMap<String, RootEntry>,
    values: Vec<PlanValue>,
    builtins: [ConstId; 3],
    tables: Vec<Table>,
}

impl InitialBindings {
    /// The single graph that supplies both module order and declaration identity
    pub fn modules(&self) -> &Arc<LoadedModules> {
        &self.sany
    }

    /// Whether reloading module overrides would change a selected scoped body
    pub fn generated_conflict(&self) -> Option<PlanRefusal> {
        self.bodies.iter().find_map(|(_, b)| {
            (b.source == BodySource::ScopedReplacement
                && self.bodies.records.iter().any(|old| {
                    old.body == b.body && old.source == BodySource::Java && old.binding != b.binding
                }))
            .then(|| PlanRefusal::PossibleRebind {
                module: b.module.clone(),
                name: b.name.clone(),
            })
        })
    }

    /// What the name at `site` means: the one lookup every consumer reads
    pub fn lookup(&self, site: LookupSite<'_>) -> Resolution {
        match site {
            LookupSite::Root(name) => {
                self.root
                    .get(name)
                    .map_or(Resolution::ABSENT, |e| Resolution {
                        meaning: e.meaning,
                        source: e.source,
                    })
            }
            LookupSite::Occurrence { module, name } => self.occurrence(module, name),
            LookupSite::Generated(name) => {
                let root = &self.sany.root().name;
                if self.sany.scopes[root]
                    .get(name)
                    .is_some_and(SanySymbol::is_exported)
                {
                    self.occurrence(root, name)
                } else {
                    Resolution::ABSENT
                }
            }
        }
    }

    fn occurrence(&self, module: &str, name: &str) -> Resolution {
        let Some(symbol) = self.sany.symbol(module, name) else {
            return self.builtin(name).unwrap_or(Resolution::ABSENT);
        };
        if let Some((id, d)) = self.declarations.get(symbol.key) {
            return Resolution {
                meaning: d.binding.meaning(),
                source: Source::Declaration(id),
            };
        }
        if let Some((id, b)) = self.bodies.reads(&symbol.layers) {
            return Resolution {
                meaning: b.binding.meaning(),
                source: Source::Body(id),
            };
        }
        let meaning = match symbol.kind {
            SymbolKind::Variable => Meaning::Variable(symbol.key),
            SymbolKind::Constant | SymbolKind::Definition => Meaning::Own(symbol.key),
            // a theorem, an assumption or an instance's name, which no expression evaluates
            SymbolKind::Other => Meaning::Absent,
        };
        Resolution {
            meaning,
            source: Source::Written,
        }
    }

    /// TLC's predefined `TRUE`, `FALSE`, `BOOLEAN` or `STRING`, which no scope declares
    fn builtin(&self, name: &str) -> Option<Resolution> {
        let meaning = match name {
            "STRING" => Meaning::Native(JavaOverride::Strings),
            _ => {
                let i = BuiltinConstant::ALL.iter().position(|b| b.name() == name)?;
                Meaning::Value(self.builtins[i])
            }
        };
        Some(Resolution {
            meaning,
            source: Source::Builtin,
        })
    }

    /// The declaration `key` selects, as SANY resolved it
    pub fn declaration(&self, key: DeclKey) -> &SanySymbol {
        &self.sany.decls[&key]
    }

    /// The root module's name
    pub fn root_module(&self) -> &str {
        &self.sany.root().name
    }

    /// Whether `module` is one SANY analyzed, nested ones included
    pub fn has_module(&self, module: &str) -> bool {
        self.sany.scopes.contains_key(module)
    }

    /// The declaration module `module`'s scope selects for `name`, in its lowered spelling,
    /// whatever binds it
    pub fn symbol(&self, module: &str, name: &str) -> Option<&SanySymbol> {
        self.sany.symbol(module, name)
    }

    /// The definitions replacements bind by their written bodies
    pub fn written(&self) -> &WrittenDefinitions {
        &self.written
    }

    /// The root declarations the cfg binds
    pub fn declarations(&self) -> &DeclarationBindings {
        &self.declarations
    }

    /// The bodies the cfg or a Java method binds
    pub fn bodies(&self) -> &BodyBindings {
        &self.bodies
    }

    /// Every Java method TLC installed for the loaded modules, in the order it did, those a
    /// later scoped replacement covers included
    pub fn installed_methods(&self) -> impl Iterator<Item = JavaOverride> + '_ {
        self.bodies.records.iter().filter_map(|b| match b.binding {
            Binding::Native(id) if b.source == BodySource::Java => Some(id),
            Binding::Native(_) | Binding::Definition(_) | Binding::Value(_) | Binding::Table(_) => {
                None
            }
        })
    }

    /// The value `id` names
    pub fn value(&self, id: ConstId) -> &PlanValue {
        &self.values[id.0 as usize]
    }

    /// Whose value TLC keeps under `binding`: a declared constant's, which it normalizes in
    /// place at startup, repeated entries dropped at every depth, wherever one reads it, and
    /// otherwise a definition's, whose sets keep the entries the cfg wrote
    pub fn holder(&self, binding: Binding) -> DeclKind {
        let declared = self
            .declarations
            .iter()
            .any(|(_, d)| d.kind == DeclKind::Constant && d.binding == binding);
        if declared {
            DeclKind::Constant
        } else {
            DeclKind::Definition
        }
    }

    /// Every value the plan binds, with its id
    pub fn values(&self) -> impl Iterator<Item = (ConstId, &PlanValue)> {
        self.values
            .iter()
            .enumerate()
            .map(|(i, v)| (ConstId(i as u32), v))
    }

    /// The table `id` names
    pub fn table(&self, id: TableId) -> &Table {
        &self.tables[id.0 as usize]
    }

    /// Every table the plan binds, with its id
    pub fn tables(&self) -> impl Iterator<Item = (TableId, &Table)> {
        self.tables
            .iter()
            .enumerate()
            .map(|(i, t)| (TableId(i as u32), t))
    }

    /// Each definition a `<-` replaces by a definition where a module other than the root
    /// wrote it, as the replaced name, the module that wrote it and the replacing definition.
    /// TLC computes such a definition at startup in that module's place too, so the replacing
    /// definition runs once more than for a root definition the cfg replaces, which TLC
    /// computes nothing for
    pub fn replaced_outside_root(&self) -> impl Iterator<Item = (&str, &str, WrittenOpId)> + '_ {
        let root = self.sany.root().name.as_str();
        let declarations = self
            .declarations
            .iter()
            .filter(|(_, d)| d.kind == DeclKind::Definition)
            .map(move |(_, d)| (root, d.name.as_str(), d.binding));
        let bodies = self
            .bodies
            .iter()
            .filter(|(_, b)| b.source == BodySource::ScopedReplacement)
            .map(|(_, b)| (b.module.as_str(), b.name.as_str(), b.binding));
        declarations
            .chain(bodies)
            .filter_map(move |(scope, name, binding)| {
                let Binding::Definition(w) = binding else {
                    return None;
                };
                let symbol = self.sany.symbol(scope, name)?;
                let (module, _) = symbol.written()?;
                // TLC computes only a definition of no arguments at startup
                (module != root && symbol.arity() == 0).then_some((name, module, w))
            })
    }
}

/// TLC's cfg processing (`SpecProcessor.processSpec`) as one owner every engine reads
pub struct SpecProcessor;

impl SpecProcessor {
    /// Binds the cfg `cfg` and its module-scoped values `scoped_values` to the spec SANY's
    /// `sany` tables describe, in TLC's order, or gives TLC's error
    pub fn plan(
        sany: LoadedModules,
        cfg: &CfgBase,
        scoped_values: &[ScopedValue],
    ) -> Result<InitialBindings, PlanError> {
        let mut values = Vec::new();
        let builtins = BuiltinConstant::ALL.map(|b| {
            values.push(PlanValue::Builtin(b));
            ConstId(values.len() as u32 - 1)
        });
        let plan = InitialBindings {
            sany: Arc::new(sany),
            written: WrittenDefinitions::default(),
            declarations: DeclarationBindings::default(),
            bodies: BodyBindings::default(),
            root: HashMap::new(),
            values,
            builtins,
            tables: Vec::new(),
        };
        Planner { cfg, plan }.run(scoped_values)
    }
}

struct Planner<'s> {
    cfg: &'s CfgBase,
    plan: InitialBindings,
}

impl Planner<'_> {
    fn value(&mut self, v: PlanValue) -> Binding {
        self.plan.values.push(v);
        Binding::Value(ConstId(self.plan.values.len() as u32 - 1))
    }

    fn put(&mut self, name: &str, meaning: Meaning, source: Source) {
        self.plan
            .root
            .insert(name.to_string(), RootEntry { meaning, source });
    }

    fn run(mut self, scoped_values: &[ScopedValue]) -> Result<InitialBindings, PlanError> {
        for (b, c) in BuiltinConstant::ALL.into_iter().zip(self.plan.builtins) {
            self.put(b.name(), Meaning::Value(c), Source::Builtin);
        }
        let strings = JavaOverride::Strings;
        self.put(
            strings.operator().name,
            Meaning::Native(strings),
            Source::Builtin,
        );
        self.root_values()?;
        self.scoped_values(scoped_values)?;
        self.natives()?;
        self.root_replacements()?;
        self.scoped_replacements()?;
        if let Some((m, _, _)) = self
            .cfg
            .scoped_substitutions
            .iter()
            .find(|(m, _, _)| !self.plan.sany.modules.iter().any(|s| s.name == *m))
        {
            return Err(PlanError::Config(format!(
                "In the configuration file, the module name {m} is not a module in the specification."
            )));
        }
        self.refusals()?;
        Ok(self.plan)
    }

    /// `initializeConstants`: the root's values and tables on its constants and definitions.
    /// TLC matches a cfg name against SANY's spelling of the declaration as written, so a
    /// synonym such as `=<` names nothing. A table's arity is checked only where it is
    /// applied. A LOCAL definition another module wrote is not the root's to name
    fn root_values(&mut self) -> Result<(), PlanError> {
        let root = self.plan.sany.root().clone();
        for c in &root.constants {
            let (binding, source) = if let Some((_, v)) =
                self.cfg.constants.iter().rev().find(|(n, _)| *n == c.name)
            {
                (self.value(PlanValue::Cfg(v.clone())), DeclSource::Value)
            } else if let Some(t) = self.cfg.tables.iter().find(|t| t.name == c.name) {
                (self.table(t), DeclSource::Table)
            } else if self.cfg.substitutions.iter().any(|(x, _)| *x == c.name) {
                continue;
            } else {
                return Err(PlanError::Config(format!(
                    "The constant parameter {} is not assigned a value by the configuration file.",
                    c.name
                )));
            };
            self.bind_declaration(&c.name, DeclKind::Constant, c.arity, c.key, binding, source);
        }
        for d in root.definitions.iter().filter(|d| !d.foreign_local) {
            let (binding, source) =
                if let Some((_, v)) = self.cfg.constants.iter().rev().find(|(n, _)| *n == d.name) {
                    (self.value(PlanValue::Cfg(v.clone())), DeclSource::Value)
                } else if let Some(t) = self.cfg.tables.iter().find(|t| t.name == d.name) {
                    (self.table(t), DeclSource::Table)
                } else {
                    self.put(&d.name, Meaning::Own(d.key), Source::Written);
                    continue;
                };
            self.bind_declaration(
                &d.name,
                DeclKind::Definition,
                d.arity,
                d.key,
                binding,
                source,
            );
        }
        Ok(())
    }

    fn table(&mut self, t: &Table) -> Binding {
        self.plan.tables.push(t.clone());
        Binding::Table(TableId(self.plan.tables.len() as u32 - 1))
    }

    fn bind_declaration(
        &mut self,
        name: &str,
        kind: DeclKind,
        arity: usize,
        key: DeclKey,
        binding: Binding,
        source: DeclSource,
    ) {
        let id = self.plan.declarations.set(DeclarationBinding {
            name: name.to_string(),
            kind,
            arity,
            key,
            binding,
            source,
        });
        self.put(name, binding.meaning(), Source::Declaration(id));
    }

    /// `initializeModConstants`: each module's scoped values on its definitions' bodies, with
    /// no check of the name or the module
    fn scoped_values(&mut self, scoped_values: &[ScopedValue]) -> Result<(), PlanError> {
        let modules = self.plan.sany.modules.clone();
        for m in &modules {
            for d in m.definitions.iter().filter(|d| !d.foreign_local) {
                let Some(sv) = scoped_values
                    .iter()
                    .rev()
                    .find(|v| v.module == m.name && v.name == d.name)
                else {
                    continue;
                };
                let Some(body) = d.body else {
                    return Err(PlanError::Refusal(PlanRefusal::UnresolvedModule {
                        module: m.name.clone(),
                    }));
                };
                let binding = match &sv.value {
                    crate::cfg::ScopedAssignment::Scalar(v) => {
                        self.value(PlanValue::Cfg(v.clone()))
                    }
                    crate::cfg::ScopedAssignment::Table(t) => self.table(t),
                };
                self.plan.bodies.set(BodyBinding {
                    body,
                    module: m.name.clone(),
                    name: sv.name.clone(),
                    source: BodySource::ScopedValue,
                    binding,
                });
            }
        }
        Ok(())
    }

    /// `processModuleOverrides`: the Java methods of every loaded module TLC has a class
    /// for, on their operators' bodies and by name in the root table, the modules TLC loads
    /// itself to write a trace included, in the order TLC installs them
    fn natives(&mut self) -> Result<(), PlanError> {
        let sany = self.plan.sany.clone();
        let mut methods = Vec::new();
        for (position, m) in sany.modules.iter().enumerate() {
            if !java_module(&m.name) {
                continue;
            }
            for d in m.definitions.iter().filter(|d| !d.foreign_local) {
                let Some(id) = installed_method(&m.name, &d.name, d.arity) else {
                    continue;
                };
                let body = d.body.ok_or_else(|| {
                    PlanError::Refusal(PlanRefusal::UnresolvedModule {
                        module: m.name.clone(),
                    })
                })?;
                methods.push((id.install_order(position), m, d, body, id));
            }
        }
        methods.sort_by_key(|(order, ..)| *order);
        for (_, m, d, body, id) in methods {
            let at = self.plan.bodies.set(BodyBinding {
                body,
                module: m.name.clone(),
                name: d.name.clone(),
                source: BodySource::Java,
                binding: Binding::Native(id),
            });
            self.put(&d.name, Meaning::Native(id), Source::Body(at));
        }
        Ok(())
    }

    /// What a `<-` of `x` by `y` binds, checked against the root table as TLC checks it:
    /// `y` is what the table holds for it, a replacement `y` took included, and where that is
    /// a definition, a definition `x` must take its arity (`arity`, `None` for a constant,
    /// which TLC checks later). A value, a table or a Java method takes any arity, which TLC
    /// meets only where the replaced operator is applied
    fn replacement(
        &mut self,
        table: &[(&str, &str)],
        x: &str,
        y: &str,
        arity: Option<usize>,
    ) -> Result<Binding, PlanError> {
        if table.iter().any(|(k, _)| *k == y) {
            return Err(PlanError::Config(format!(
                "In the configuration file, the identifier {y} appears\non the right-hand side of a <- after already appearing on the\nleft-hand side of one."
            )));
        }
        let binding = match self.plan.root.get(y).map(|e| e.meaning) {
            None | Some(Meaning::Absent | Meaning::Variable(_)) => {
                return Err(PlanError::Config(format!(
                    "The configuration file substitutes for {x} with the undefined identifier {y}."
                )));
            }
            Some(Meaning::Own(key)) => {
                let def = self
                    .plan
                    .sany
                    .root()
                    .definitions
                    .iter()
                    .find(|d| d.key == key)
                    .expect("the root table holds the root's definitions")
                    .clone();
                Binding::Definition(self.plan.written.intern(&def))
            }
            Some(Meaning::Written(w)) => Binding::Definition(w),
            Some(Meaning::Value(c)) => Binding::Value(c),
            Some(Meaning::Native(j)) => Binding::Native(j),
            Some(Meaning::Table(t)) => Binding::Table(t),
        };
        if let (Some(a), Binding::Definition(w)) = (arity, binding)
            && self.plan.written.get(w).arity != a
        {
            return Err(PlanError::Config(format!(
                "The configuration file substitutes for {x} with {y} of different number of arguments."
            )));
        }
        Ok(binding)
    }

    /// `getOverrides`: the root's replacements on its constants, then its definitions
    fn root_replacements(&mut self) -> Result<(), PlanError> {
        let substitutions = self.cfg.substitutions.clone();
        let table: Vec<(&str, &str)> = substitutions
            .iter()
            .map(|(x, y)| (x.as_str(), y.as_str()))
            .collect();
        let mut matched: HashSet<&str> = HashSet::new();
        let root = self.plan.sany.root().clone();
        let decls = root
            .constants
            .iter()
            .map(|c| (&c.name, c.arity, c.key, DeclKind::Constant))
            .chain(
                root.definitions
                    .iter()
                    .filter(|d| !d.foreign_local)
                    .map(|d| (&d.name, d.arity, d.key, DeclKind::Definition)),
            );
        for (name, arity, key, kind) in decls {
            let Some(&(x, y)) = table.iter().find(|(x, _)| *x == name) else {
                continue;
            };
            matched.insert(x);
            let checked = (kind == DeclKind::Definition).then_some(arity);
            let binding = self.replacement(&table, name, y, checked)?;
            self.bind_declaration(name, kind, arity, key, binding, DeclSource::Replacement);
        }
        if let Some((x, _)) = table.iter().find(|(x, _)| !matched.contains(x)) {
            return Err(unmatched(x));
        }
        Ok(())
    }

    /// `getModOverrides`: each module's scoped replacements on its definitions' bodies
    fn scoped_replacements(&mut self) -> Result<(), PlanError> {
        let modules = self.plan.sany.modules.clone();
        let scoped = self.cfg.scoped_substitutions.clone();
        for m in &modules {
            let table: Vec<(&str, &str)> = scoped
                .iter()
                .filter(|(mm, _, _)| *mm == m.name)
                .map(|(_, x, y)| (x.as_str(), y.as_str()))
                .collect();
            if table.is_empty() {
                continue;
            }
            let mut matched: HashSet<&str> = HashSet::new();
            for d in m.definitions.iter().filter(|d| !d.foreign_local) {
                let Some(&(x, y)) = table.iter().find(|(x, _)| *x == d.name) else {
                    continue;
                };
                matched.insert(x);
                let binding = self.replacement(&table, &d.name, y, Some(d.arity))?;
                let Some(body) = d.body else {
                    return Err(PlanError::Refusal(PlanRefusal::UnresolvedModule {
                        module: m.name.clone(),
                    }));
                };
                self.plan.bodies.set(BodyBinding {
                    body,
                    module: m.name.clone(),
                    name: x.to_string(),
                    source: BodySource::ScopedReplacement,
                    binding,
                });
            }
            if let Some((x, _)) = table.iter().find(|(x, _)| !matched.contains(x)) {
                return Err(unmatched(x));
            }
        }
        Ok(())
    }

    /// What TLC accepts but no engine reproduces: a state variable named like a loaded Java
    /// method, and a folded written definition startup would store on its declaration ahead
    /// of a scoped value or replacement on its body
    fn refusals(&self) -> Result<(), PlanError> {
        let plan = &self.plan;
        let root = plan.sany.root().name.as_str();
        // TLC's table holds a loaded Java method by its bare name, which a state variable of
        // that name, declared where the method's module is not imported, then reads in place
        // of the variable, failing where Init computes it
        let mut variables: Vec<&str> = plan
            .sany
            .scopes
            .get(root)
            .into_iter()
            .flatten()
            .filter(|(_, s)| s.kind == SymbolKind::Variable)
            .map(|(n, _)| n.as_str())
            .collect();
        variables.sort_unstable();
        for v in variables {
            if let Resolution {
                meaning: Meaning::Native(java),
                ..
            } = plan.lookup(LookupSite::Root(v))
            {
                let op = java.operator();
                return Err(PlanError::Refusal(PlanRefusal::VariableNamedLikeMethod {
                    variable: v.to_string(),
                    module: op.module,
                    method: op.name,
                }));
            }
        }
        let bound = plan
            .declarations
            .iter()
            .map(|(_, d)| (d.name.as_str(), d.binding))
            .chain(
                plan.bodies
                    .iter()
                    .map(|(_, b)| (b.name.as_str(), b.binding)),
            );
        for (x, binding) in bound {
            let Binding::Definition(w) = binding else {
                continue;
            };
            let w = plan.written.get(w);
            let scoped = matches!(
                plan.lookup(LookupSite::Occurrence {
                    module: root,
                    name: lowered(&w.name),
                }),
                Resolution {
                    source: Source::Body(b),
                    ..
                } if plan.bodies.at(b).source != BodySource::Java
            );
            let state = matches!(
                w.level,
                Some(Level::State | Level::Action | Level::Temporal)
            );
            if scoped && w.arity == 0 && !state {
                return Err(PlanError::Refusal(PlanRefusal::SharedWrittenBody {
                    replaced: x.to_string(),
                    by: w.name.clone(),
                }));
            }
        }
        Ok(())
    }
}

fn unmatched(x: &str) -> PlanError {
    PlanError::Config(format!(
        "In the configuration file, the identifier {x} does not appear in the specification."
    ))
}

/// The SANY spelling of a name in its lowered spelling: the operator a path qualifies in
/// SANY's canonical spelling
fn sany_spelling(name: &str) -> std::borrow::Cow<'_, str> {
    let qualified = QualifiedName::parse(name);
    match canonical_name(qualified.terminal()) {
        Some(sany) if sany != qualified.terminal() => qualified.with_terminal(sany).into(),
        _ => name.into(),
    }
}
