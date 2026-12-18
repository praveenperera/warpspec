//! What the cfg binds each declaration and body of the spec to, in TLC's order
//! (`SpecProcessor.processSpec`), checked once for every engine.
//!
//! TLC reads a name through `SymbolNodeValueLookupProvider.lookup`: the value or definition
//! the cfg set on the declaration itself, else the one set on the body the declaration reads
//! (outermost substituting bare `INSTANCE` wrapper first), else the declaration as written.
//! [`SpecProcessor::plan`] fills both tables in the order `processSpec` does:
//!
//! 1. the root module's values `X = v` and tables `F(a) = v` on the root's constants and
//!    definitions (`initializeConstants`), refusing a constant given neither a value nor a
//!    `<-` (2222);
//! 2. the module-scoped values `X = [M]v` on the bodies of `M`'s definitions, module by
//!    module in SANY's order, with no check of the name or the module
//!    (`initializeModConstants`);
//! 3. the Java methods of the standard modules on their operators' bodies and by name in the
//!    root's table (`processModuleOverrides`), over any scoped value;
//! 4. the root module's replacements `X <- Y` on its constants, then its definitions
//!    (`getOverrides`): `Y` replaced itself (2223), `Y` undefined (2224), a definition `Y`
//!    of another arity than the definition `X` (2225), then any `X` never matched (2226);
//! 5. the module-scoped replacements `X <-[M] Y` on the bodies of `M`'s definitions, module
//!    by module in SANY's order (`getModOverrides`), with the same checks against the table
//!    step 4 left, a module's unmatched `X` reported once its definitions are done (2226);
//! 6. a module-scoped replacement naming no module of the spec (2245);
//! 7. a constant replaced by a definition of another arity (2225, `processConstantDefns`).
//!
//! A replacement by a definition binds the definition's written body: TLC evaluates the
//! `OpDefNode` it holds directly, past any override of that definition's own body. Each such
//! definition gets a [`WrittenOpId`], apart from the definition every use of its name reads.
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

use warpspec_syntax::lower::canonical_name;
use warpspec_syntax::resolved::{self, Level};

use crate::cfg::{CfgBase, ScopedValue, Table, Value};
use crate::overrides::{JavaOverride, installed};
use crate::scopes::{DeclId, Scopes, SymKind};

/// A definition whose written body a replacement binds, apart from the definition every use
/// of its name reads
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct WrittenOpId(u32);

/// A value the plan binds: the cfg's, or one of TLC's built-in constants
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConstId(u32);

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

/// What a binding is set on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    /// A declaration of the root module's scope, which TLC's lookup reads first
    Declaration(RootDeclId),
    /// A definition body, which every declaration sharing it reads
    Body(BodyId),
}

/// TLC's built-in constants, which its table holds as values
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinConstant {
    True,
    False,
    Boolean,
    String,
}

impl BuiltinConstant {
    /// The name TLA+ writes it by
    pub fn name(self) -> &'static str {
        match self {
            Self::True => "TRUE",
            Self::False => "FALSE",
            Self::Boolean => "BOOLEAN",
            Self::String => "STRING",
        }
    }
}

/// A value a [`Binding::Value`] binds
#[derive(Clone, Debug, PartialEq)]
pub enum PlanValue {
    /// The value the cfg wrote
    Cfg(Value),
    /// A built-in constant a `<-` named
    Builtin(BuiltinConstant),
}

/// A definition whose written body a replacement binds
#[derive(Clone, Debug)]
pub struct WrittenDefinition {
    name: String,
    arity: usize,
    level: Option<Level>,
    decl: Option<DeclId>,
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
    pub fn decl(&self) -> Option<&DeclId> {
        self.decl.as_ref()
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

    fn intern(&mut self, def: &SanyDef, decl: Option<DeclId>) -> WrittenOpId {
        if let Some(i) = self.0.iter().position(|w| w.name == def.name) {
            return WrittenOpId(i as u32);
        }
        self.0.push(WrittenDefinition {
            name: def.name.clone(),
            arity: def.arity,
            level: def.level,
            decl,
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

/// A declaration of the root module's scope and what the cfg bound it to
#[derive(Clone, Debug)]
pub struct DeclarationBinding {
    name: String,
    kind: DeclKind,
    arity: usize,
    decl: Option<DeclId>,
    binding: Binding,
    by: Option<String>,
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

    /// Its declaration in [`Scopes`], `None` for a constant or a named instance's `I!D`
    pub fn decl(&self) -> Option<&DeclId> {
        self.decl.as_ref()
    }

    /// What the cfg bound it to
    pub fn binding(&self) -> Binding {
        self.binding
    }

    /// The name the `<-` that bound it wrote on its right, `None` for a value or a table
    pub fn replaced_by(&self) -> Option<&str> {
        self.by.as_deref()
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

    /// The bound root declaration the cfg names `name`, in any spelling of an operator symbol
    pub fn named(&self, name: &str) -> Option<&DeclarationBinding> {
        self.0.iter().find(|d| same_name(&d.name, name))
    }

    fn set(&mut self, entry: DeclarationBinding) {
        match self.0.iter_mut().find(|d| d.name == entry.name) {
            Some(d) => *d = entry,
            None => self.0.push(entry),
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
    body: DeclId,
    module: String,
    name: String,
    source: BodySource,
    binding: Binding,
    by: Option<String>,
}

impl BodyBinding {
    /// The body, which every declaration sharing it reads
    pub fn body(&self) -> &DeclId {
        &self.body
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

    /// The name the `<-` that bound it wrote on its right, `None` for a value or a Java method
    pub fn replaced_by(&self) -> Option<&str> {
        self.by.as_deref()
    }
}

/// The final binding of every bound body, the last TLC set
#[derive(Clone, Debug, Default)]
pub struct BodyBindings(Vec<BodyBinding>);

impl BodyBindings {
    /// Every bound body, with its id, in the order TLC first set it
    pub fn iter(&self) -> impl Iterator<Item = (BodyId, &BodyBinding)> {
        self.0
            .iter()
            .enumerate()
            .map(|(i, b)| (BodyId(i as u32), b))
    }

    /// The binding set on `body`
    pub fn get(&self, body: &DeclId) -> Option<&BodyBinding> {
        self.0.iter().find(|b| b.body == *body)
    }

    /// The binding a definition reading `layers` (outermost first) reads: that of the first
    /// layer bound
    pub fn reads(&self, layers: &[DeclId]) -> Option<&BodyBinding> {
        layers.iter().find_map(|l| self.get(l))
    }

    fn set(&mut self, entry: BodyBinding) {
        match self.0.iter_mut().find(|b| b.body == entry.body) {
            Some(b) => *b = entry,
            None => self.0.push(entry),
        }
    }
}

/// What a name of TLC's root table (`defns`) holds once the cfg is processed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootEntry {
    /// The root scope's definition as written
    Own,
    /// What the cfg or a Java method bound it to
    Bound(Binding),
}

/// TLC's root table (`defns`): every name a `<-` may take on its right
#[derive(Clone, Debug, Default)]
pub struct RootDefinitions(HashMap<String, RootEntry>);

impl RootDefinitions {
    /// What the root table holds for `name`, in any spelling of an operator symbol
    pub fn get(&self, name: &str) -> Option<RootEntry> {
        self.0
            .get(name)
            .or_else(|| self.0.get(canonical(name)))
            .copied()
    }
}

/// The order TLC evaluates the definitions it computes at startup in and where it stores
/// them (`processConstantDefns`): each root definition reading a replacement or a written
/// body, by its name, with the target it evaluates
#[derive(Clone, Debug, Default)]
pub struct StartupOrder(Vec<(String, Binding)>);

impl StartupOrder {
    /// Each root definition bound to another definition or a value, in SANY's order, with
    /// what TLC evaluates in its place
    pub fn iter(&self) -> impl Iterator<Item = (&str, Binding)> {
        self.0.iter().map(|(n, b)| (n.as_str(), *b))
    }
}

/// What the cfg binds every declaration and body of the spec to, checked as TLC checks it
#[derive(Clone, Debug)]
pub struct BindingPlan {
    written: WrittenDefinitions,
    declarations: DeclarationBindings,
    bodies: BodyBindings,
    root: RootDefinitions,
    startup: StartupOrder,
    values: Vec<PlanValue>,
    tables: Vec<Table>,
}

impl BindingPlan {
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

    /// TLC's root table
    pub fn root(&self) -> &RootDefinitions {
        &self.root
    }

    /// The root definitions TLC computes at startup through a binding
    pub fn startup(&self) -> &StartupOrder {
        &self.startup
    }

    /// The value `id` names
    pub fn value(&self, id: ConstId) -> &PlanValue {
        &self.values[id.0 as usize]
    }

    /// The table `id` names
    pub fn table(&self, id: TableId) -> &Table {
        &self.tables[id.0 as usize]
    }

    /// The name a `<-` wrote for `binding` where it binds a definition or a built-in
    /// constant; `None` for a cfg value, a table or a Java method
    pub fn replacement_name(&self, binding: Binding) -> Option<&str> {
        match binding {
            Binding::Definition(w) => Some(self.written.get(w).name()),
            Binding::Value(c) => match self.value(c) {
                PlanValue::Builtin(b) => Some(b.name()),
                PlanValue::Cfg(_) => None,
            },
            Binding::Native(_) | Binding::Table(_) => None,
        }
    }
}

/// Why the cfg cannot be bound
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanError {
    /// TLC's own configuration error, with its message (exit 151)
    Config(String),
    /// A binding TLC accepts but evaluates in a way no engine here reproduces
    Refusal(String),
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PlanError::Config(m) | PlanError::Refusal(m) => f.write_str(m),
        }
    }
}

impl std::error::Error for PlanError {}

/// A definition as SANY lists it in a module's `getOpDefs()`
#[derive(Clone, Debug)]
pub struct SanyDef {
    name: String,
    arity: usize,
    level: Option<Level>,
}

/// A module as SANY's module table holds it
#[derive(Clone, Debug)]
pub struct SanyModule {
    name: String,
    standard: bool,
    constants: Vec<(String, usize)>,
    definitions: Vec<SanyDef>,
}

/// The modules SANY analyzed, in its order (dependencies first, the root last), with the
/// constants and definitions each module's scope lists in SANY's order
#[derive(Clone, Debug, Default)]
pub struct SanyTables(Vec<SanyModule>);

impl SanyTables {
    /// The tables of the resolved spec `spec`
    pub fn of(spec: &resolved::Spec<'_>) -> Self {
        SanyTables(
            spec.modules()
                .map(|m| SanyModule {
                    name: m.name().to_string(),
                    standard: m.is_standard(),
                    constants: m
                        .constants()
                        .into_iter()
                        .map(|c| (c.name, c.arity))
                        .collect(),
                    definitions: m
                        .definitions()
                        .map(|d| SanyDef {
                            name: d.name().to_string(),
                            arity: d.arity(),
                            level: d.level(),
                        })
                        .collect(),
                })
                .collect(),
        )
    }

    fn root(&self) -> Option<&SanyModule> {
        self.0.last()
    }
}

/// TLC's cfg processing (`SpecProcessor.processSpec`) as one owner every engine reads
pub struct SpecProcessor;

impl SpecProcessor {
    /// Binds the cfg `cfg` and its module-scoped values `scoped_values` to the spec SANY's
    /// `sany` tables and `scopes` describe, in TLC's order, or gives TLC's error
    pub fn plan(
        scopes: &Scopes<'_>,
        sany: &SanyTables,
        cfg: &CfgBase,
        scoped_values: &[ScopedValue],
    ) -> Result<BindingPlan, PlanError> {
        Planner::new(scopes, sany, cfg).run(scoped_values)
    }
}

struct Planner<'s, 'a> {
    scopes: &'s Scopes<'a>,
    sany: &'s SanyTables,
    cfg: &'s CfgBase,
    plan: BindingPlan,
}

impl<'s, 'a> Planner<'s, 'a> {
    fn new(scopes: &'s Scopes<'a>, sany: &'s SanyTables, cfg: &'s CfgBase) -> Self {
        let plan = BindingPlan {
            written: WrittenDefinitions::default(),
            declarations: DeclarationBindings::default(),
            bodies: BodyBindings::default(),
            root: RootDefinitions::default(),
            startup: StartupOrder::default(),
            values: Vec::new(),
            tables: Vec::new(),
        };
        Planner {
            scopes,
            sany,
            cfg,
            plan,
        }
    }

    fn value(&mut self, v: PlanValue) -> Binding {
        self.plan.values.push(v);
        Binding::Value(ConstId(self.plan.values.len() as u32 - 1))
    }

    fn run(mut self, scoped_values: &[ScopedValue]) -> Result<BindingPlan, PlanError> {
        let Some(root) = self.sany.root() else {
            return Ok(self.plan);
        };
        for b in [
            BuiltinConstant::True,
            BuiltinConstant::False,
            BuiltinConstant::Boolean,
            BuiltinConstant::String,
        ] {
            let v = self.value(PlanValue::Builtin(b));
            self.plan
                .root
                .0
                .insert(b.name().to_string(), RootEntry::Bound(v));
        }
        self.root_values(root)?;
        self.scoped_values(scoped_values);
        self.natives();
        self.root_replacements(root)?;
        self.scoped_replacements()?;
        if let Some((m, _, _)) = self
            .cfg
            .scoped_substitutions
            .iter()
            .find(|(m, _, _)| !self.sany.0.iter().any(|s| s.name == *m))
        {
            return Err(PlanError::Config(format!(
                "In the configuration file, the module name {m} is not a module in the specification."
            )));
        }
        self.constant_arities()?;
        self.refusals()?;
        self.startup(root);
        Ok(self.plan)
    }

    /// `initializeConstants`: the root's values and tables on its constants and definitions
    fn root_values(&mut self, root: &SanyModule) -> Result<(), PlanError> {
        for (c, arity) in &root.constants {
            let binding = if let Some((_, v)) = self
                .cfg
                .constants
                .iter()
                .rev()
                .find(|(n, _)| same_name(n, c))
            {
                self.value(PlanValue::Cfg(v.clone()))
            } else if let Some(t) = self.cfg.tables.iter().position(|t| same_name(&t.name, c)) {
                self.plan.tables.push(self.cfg.tables[t].clone());
                Binding::Table(TableId(self.plan.tables.len() as u32 - 1))
            } else if self.cfg.substitutions.iter().any(|(x, _)| same_name(x, c)) {
                continue;
            } else {
                return Err(PlanError::Config(format!(
                    "The constant parameter {c} is not assigned a value by the configuration file."
                )));
            };
            self.plan
                .root
                .0
                .insert(c.clone(), RootEntry::Bound(binding));
            self.plan.declarations.set(DeclarationBinding {
                name: c.clone(),
                kind: DeclKind::Constant,
                arity: *arity,
                decl: None,
                binding,
                by: None,
            });
        }
        for d in &root.definitions {
            let valued = self
                .cfg
                .constants
                .iter()
                .rev()
                .find(|(n, _)| same_name(n, &d.name));
            let Some((_, v)) = valued else {
                self.plan.root.0.insert(d.name.clone(), RootEntry::Own);
                continue;
            };
            let binding = self.value(PlanValue::Cfg(v.clone()));
            self.plan
                .root
                .0
                .insert(d.name.clone(), RootEntry::Bound(binding));
            self.plan.declarations.set(DeclarationBinding {
                name: d.name.clone(),
                kind: DeclKind::Definition,
                arity: d.arity,
                decl: self.scopes.root_node(&d.name),
                binding,
                by: None,
            });
        }
        Ok(())
    }

    /// The body module `module`'s scope gives its definition `name`
    fn body(&self, module: &str, name: &str) -> Option<DeclId> {
        if name.contains('!')
            && let Some((op, sym)) = self.scopes.resolve_qualified(module, name)
        {
            return (sym.kind == SymKind::Definition).then_some(DeclId {
                name: op,
                at: sym.body,
            });
        }
        self.scopes.body(module, name)
    }

    /// `initializeModConstants`: each module's scoped values on its definitions' bodies
    fn scoped_values(&mut self, scoped_values: &[ScopedValue]) {
        for m in &self.sany.0 {
            for d in &m.definitions {
                let Some(sv) = scoped_values
                    .iter()
                    .rev()
                    .find(|v| v.module == m.name && same_name(&v.name, &d.name))
                else {
                    continue;
                };
                let Some(body) = self.body(&m.name, &d.name) else {
                    continue;
                };
                let binding = self.value(PlanValue::Cfg(sv.value.clone()));
                self.plan.bodies.set(BodyBinding {
                    body,
                    module: m.name.clone(),
                    name: sv.name.clone(),
                    source: BodySource::ScopedValue,
                    binding,
                    by: None,
                });
            }
        }
    }

    /// `processModuleOverrides`: the standard and bundled modules' Java methods on their
    /// operators' bodies and by name in the root table
    fn natives(&mut self) {
        for m in &self.sany.0 {
            let java_module = if crate::shadow::is_standard_module(&m.name) {
                m.standard && self.scopes.standard_module(&m.name)
            } else {
                crate::shadow::is_java_bundled(&m.name)
            };
            if !java_module {
                continue;
            }
            for d in &m.definitions {
                let Some(id) = JavaOverride::lookup(&m.name, &d.name) else {
                    continue;
                };
                if !installed(&m.name, &d.name, d.arity) {
                    continue;
                }
                let Some(body) = self.body(&m.name, &d.name) else {
                    continue;
                };
                let binding = Binding::Native(id);
                self.plan.bodies.set(BodyBinding {
                    body,
                    module: m.name.clone(),
                    name: d.name.clone(),
                    source: BodySource::Java,
                    binding,
                    by: None,
                });
                self.plan
                    .root
                    .0
                    .insert(d.name.clone(), RootEntry::Bound(binding));
            }
        }
    }

    /// What a `<-` of `x` by `y` binds, checked against the root table as TLC checks it;
    /// `arity` is the replaced definition's, `None` for a constant, which TLC checks later
    fn replacement(
        &mut self,
        table: &[(&str, &str)],
        x: &str,
        y: &str,
        arity: Option<usize>,
    ) -> Result<Binding, PlanError> {
        if table.iter().any(|(k, _)| same_name(k, y)) {
            return Err(PlanError::Config(format!(
                "In the configuration file, the identifier {y} appears\non the right-hand side of a <- after already appearing on the\nleft-hand side of one."
            )));
        }
        match self.plan.root.get(y) {
            None => Err(PlanError::Config(format!(
                "The configuration file substitutes for {x} with the undefined identifier {y}."
            ))),
            Some(RootEntry::Bound(b)) => Ok(b),
            Some(RootEntry::Own) => {
                let root = self.sany.root().expect("a planned spec has a root module");
                let def = root
                    .definitions
                    .iter()
                    .find(|d| same_name(&d.name, y))
                    .expect("the root table holds the root's definitions");
                if arity.is_some_and(|a| a != def.arity) {
                    return Err(PlanError::Config(format!(
                        "The configuration file substitutes for {x} with {y} of different number of arguments."
                    )));
                }
                let decl = self.scopes.root_node(&def.name);
                Ok(Binding::Definition(self.plan.written.intern(def, decl)))
            }
        }
    }

    /// `getOverrides`: the root's replacements on its constants, then its definitions
    fn root_replacements(&mut self, root: &SanyModule) -> Result<(), PlanError> {
        let table: Vec<(&str, &str)> = self
            .cfg
            .substitutions
            .iter()
            .map(|(x, y)| (x.as_str(), y.as_str()))
            .collect();
        let mut matched: HashSet<&str> = HashSet::new();
        let decls = root
            .constants
            .iter()
            .map(|(c, a)| (c, *a, DeclKind::Constant))
            .chain(
                root.definitions
                    .iter()
                    .map(|d| (&d.name, d.arity, DeclKind::Definition)),
            );
        for (name, arity, kind) in decls {
            let Some(&(x, y)) = table.iter().find(|(x, _)| same_name(x, name)) else {
                continue;
            };
            matched.insert(x);
            let checked = (kind == DeclKind::Definition).then_some(arity);
            let binding = self.replacement(&table, name, y, checked)?;
            self.plan
                .root
                .0
                .insert(name.clone(), RootEntry::Bound(binding));
            let decl = match kind {
                DeclKind::Definition => self.scopes.root_node(name),
                DeclKind::Constant => None,
            };
            self.plan.declarations.set(DeclarationBinding {
                name: name.clone(),
                kind,
                arity,
                decl,
                binding,
                by: Some(y.to_string()),
            });
        }
        if let Some((x, _)) = table.iter().find(|(x, _)| !matched.contains(x)) {
            return Err(unmatched(x));
        }
        Ok(())
    }

    /// `getModOverrides`: each module's scoped replacements on its definitions' bodies
    fn scoped_replacements(&mut self) -> Result<(), PlanError> {
        let sany = self.sany;
        for m in &sany.0 {
            let table: Vec<(&str, &str)> = self
                .cfg
                .scoped_substitutions
                .iter()
                .filter(|(mm, _, _)| *mm == m.name)
                .map(|(_, x, y)| (x.as_str(), y.as_str()))
                .collect();
            if table.is_empty() {
                continue;
            }
            let mut matched: HashSet<&str> = HashSet::new();
            for d in &m.definitions {
                let Some(&(x, y)) = table.iter().find(|(x, _)| same_name(x, &d.name)) else {
                    continue;
                };
                matched.insert(x);
                let binding = self.replacement(&table, &d.name, y, Some(d.arity))?;
                let Some(body) = self.body(&m.name, &d.name) else {
                    continue;
                };
                self.plan.bodies.set(BodyBinding {
                    body,
                    module: m.name.clone(),
                    name: x.to_string(),
                    source: BodySource::ScopedReplacement,
                    binding,
                    by: Some(y.to_string()),
                });
            }
            if let Some((x, _)) = table.iter().find(|(x, _)| !matched.contains(x)) {
                return Err(unmatched(x));
            }
        }
        Ok(())
    }

    /// `processConstantDefns`: a constant replaced by a definition takes its arity
    fn constant_arities(&self) -> Result<(), PlanError> {
        for (_, d) in self.plan.declarations.iter() {
            let (DeclKind::Constant, Binding::Definition(w)) = (d.kind, d.binding) else {
                continue;
            };
            let w = self.plan.written.get(w);
            if w.arity != d.arity {
                return Err(PlanError::Config(format!(
                    "The configuration file substitutes for {} with {} of different number of arguments.",
                    d.name, w.name
                )));
            }
        }
        Ok(())
    }

    /// A replacement by a definition whose own body is replaced, which TLC evaluates at
    /// startup through a cast that fails unless the definition is a state-level one without
    /// arguments
    fn refusals(&self) -> Result<(), PlanError> {
        let bound = self
            .plan
            .declarations
            .iter()
            .map(|(_, d)| (d.name.as_str(), d.binding))
            .chain(
                self.plan
                    .bodies
                    .iter()
                    .map(|(_, b)| (b.name.as_str(), b.binding)),
            );
        for (x, binding) in bound {
            let Binding::Definition(w) = binding else {
                continue;
            };
            let w = self.plan.written.get(w);
            let root = self.scopes.root_name();
            let replaced = self
                .plan
                .bodies
                .reads(&self.scopes.body_layers(root, &w.name))
                .is_some_and(|b| b.source == BodySource::ScopedReplacement);
            let state = matches!(
                w.level,
                Some(Level::State | Level::Action | Level::Temporal)
            );
            if replaced && (w.arity > 0 || !state) {
                return Err(PlanError::Refusal(format!(
                    "the cfg replaces {x} by {}, whose own body a module-scoped replacement also replaces, which TLC evaluates at startup through a cast that fails",
                    w.name
                )));
            }
        }
        Ok(())
    }

    /// The root definitions TLC computes at startup through a binding, in SANY's order
    fn startup(&mut self, root: &SanyModule) {
        let layers = |n: &str| self.scopes.body_layers(self.scopes.root_name(), n);
        let order = root
            .definitions
            .iter()
            .filter_map(|d| {
                let binding = self
                    .plan
                    .declarations
                    .named(&d.name)
                    .map(|b| b.binding)
                    .or_else(|| {
                        self.plan
                            .bodies
                            .reads(&layers(&d.name))
                            .filter(|b| b.source != BodySource::Java)
                            .map(|b| b.binding)
                    })?;
                Some((d.name.clone(), binding))
            })
            .collect();
        self.plan.startup = StartupOrder(order);
    }
}

fn unmatched(x: &str) -> PlanError {
    PlanError::Config(format!(
        "In the configuration file, the identifier {x} does not appear in the specification."
    ))
}

/// SANY's canonical name of an operator symbol, any other name as it is
fn canonical(name: &str) -> &str {
    canonical_name(name).unwrap_or(name)
}

/// Whether two names are one name, an operator symbol in any spelling
fn same_name(a: &str, b: &str) -> bool {
    a == b || canonical(a) == canonical(b)
}

/// A cfg entry as an engine installs it on the lowered modules: a value, or a replacement by
/// a name
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverrideEntry {
    /// `None` for an entry on a root declaration, `Some(module)` for a module-scoped one
    pub module: Option<String>,
    /// The overridden name
    pub name: String,
    /// What it installs
    pub kind: OverrideKind,
}

/// What a cfg entry installs
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverrideKind {
    /// `X = v` or `X = [M]v`
    Value(Value),
    /// `X <- Y` or `X <-[M] Y`, `Y` a definition or a built-in constant
    Replace(String),
}

/// How a name of a module's scope reads, by TLC's lookup
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedOverride {
    /// A cfg entry, on the declaration or the body it reads
    Cfg(OverrideEntry),
    /// TLC's Java method of a standard module
    JavaStandard { module: String, name: String },
    /// The definition as written
    SpecBody,
}

impl BindingPlan {
    /// `binding` as the cfg entry an engine installs: a replacement by the name `by` a `<-`
    /// wrote, else the value; `None` for a Java method or a table
    fn entry(
        &self,
        module: Option<&str>,
        name: &str,
        binding: Binding,
        by: Option<&str>,
    ) -> Option<OverrideEntry> {
        let kind = match binding {
            _ if let Some(by) = by => OverrideKind::Replace(by.to_string()),
            Binding::Value(c) => match self.value(c) {
                PlanValue::Cfg(v) => OverrideKind::Value(v.clone()),
                PlanValue::Builtin(b) => OverrideKind::Replace(b.name().to_string()),
            },
            Binding::Definition(w) => OverrideKind::Replace(self.written.get(w).name.clone()),
            Binding::Native(_) | Binding::Table(_) => return None,
        };
        Some(OverrideEntry {
            module: module.map(str::to_string),
            name: name.to_string(),
            kind,
        })
    }

    /// The module-scoped entry each body reads, in the order TLC first set the body; a body
    /// a Java method took last reads none
    pub fn scoped_winners(&self) -> Vec<(DeclId, OverrideEntry)> {
        self.bodies
            .iter()
            .filter(|(_, b)| b.source != BodySource::Java)
            .filter_map(|(_, b)| {
                let entry = self.entry(Some(&b.module), &b.name, b.binding, b.by.as_deref())?;
                Some((b.body.clone(), entry))
            })
            .collect()
    }

    /// How module `module`'s name `name` reads by TLC's lookup: the entry on the root
    /// declaration it stands for, else the one on the first body it reads, else TLC's Java
    /// method, else the definition as written. A qualified `I!Op` reads no root entry but
    /// its own
    pub fn resolve(&self, scopes: &Scopes<'_>, module: &str, name: &str) -> ResolvedOverride {
        let from_body = |layers: &[DeclId]| {
            let b = self.bodies.reads(layers)?;
            match b.binding {
                Binding::Native(_) => None,
                binding => self.entry(Some(&b.module), &b.name, binding, b.by.as_deref()),
            }
        };
        if name.contains('!')
            && let Some((op, sym)) = scopes.resolve_qualified(module, name)
        {
            if module == scopes.root_name()
                && let Some(d) = self.declarations.named(name)
                && let Some(e) = self.entry(None, name, d.binding, d.by.as_deref())
            {
                return ResolvedOverride::Cfg(e);
            }
            let layers: Vec<DeclId> = sym
                .body_layers
                .iter()
                .map(|at| DeclId {
                    name: op.clone(),
                    at: at.clone(),
                })
                .collect();
            if let Some(e) = from_body(&layers) {
                return ResolvedOverride::Cfg(e);
            }
            if sym.standard {
                return ResolvedOverride::JavaStandard {
                    module: sym.node.origin_module().to_string(),
                    name: op,
                };
            }
            return ResolvedOverride::SpecBody;
        }
        let root_decl = self
            .declarations
            .named(name)
            .filter(|d| d.kind == DeclKind::Definition);
        if let Some(d) = root_decl
            && d.decl.is_some()
            && scopes.node(module, name) == d.decl
            && let Some(e) = self.entry(None, name, d.binding, d.by.as_deref())
        {
            return ResolvedOverride::Cfg(e);
        }
        if let Some(e) = from_body(&scopes.body_layers(module, name)) {
            return ResolvedOverride::Cfg(e);
        }
        if let Some(sym) = scopes.resolve_symbol(module, name) {
            if sym.kind == SymKind::Constant
                && let Some(d) = self
                    .declarations
                    .named(name)
                    .filter(|d| d.kind == DeclKind::Constant)
                && let Some(e) = self.entry(None, name, d.binding, d.by.as_deref())
            {
                return ResolvedOverride::Cfg(e);
            }
            if sym.standard {
                return ResolvedOverride::JavaStandard {
                    module: sym.node.origin_module().to_string(),
                    name: name.to_string(),
                };
            }
        }
        ResolvedOverride::SpecBody
    }
}
