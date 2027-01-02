//! Read-only views of an accepted spec's semantic graph
//!
//! [`Checked::spec`](crate::Checked::spec) returns a [`Spec`]: the modules SANY analyzed, each
//! with its constants and variables, its definitions with their parameters and levels, its
//! INSTANCEs with every substitution (the explicit `WITH` ones and the implicit ones TLA+
//! adds for each name of the instancing module that matches a constant or variable of the
//! instantiated one), and its assumptions. The views borrow the graph and copy nothing; names
//! are as SANY resolves them, so a definition imported by `I == INSTANCE M` is named `I!D`,
//! and an operator symbol has SANY's canonical spelling (`\union`, not `\cup`)

use std::fmt;

use crate::sema::graph::{Graph, NodeId, NodeKind, OpDecl, OpDef, OpDefKind, Subst, kind, levels};
use crate::sema::level::{exported_all_params, exported_level};

/// A TLA+ level: what a formula may mention
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    /// Constants only
    Constant,
    /// Variables, unprimed: a state function or predicate
    State,
    /// Primed variables: an action
    Action,
    /// Temporal operators: a temporal formula
    Temporal,
}

impl Level {
    fn from_sany(level: i32) -> Self {
        match level {
            levels::CONSTANT => Level::Constant,
            levels::VARIABLE => Level::State,
            levels::ACTION => Level::Action,
            _ => Level::Temporal,
        }
    }
}

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Level::Constant => "constant",
            Level::State => "state",
            Level::Action => "action",
            Level::Temporal => "temporal",
        })
    }
}

/// An accepted spec
#[derive(Clone, Copy)]
pub struct Spec<'a> {
    graph: &'a Graph,
    modules: &'a [NodeId],
}

impl fmt::Debug for Spec<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list()
            .entries(self.modules().map(|m| m.name()))
            .finish()
    }
}

impl<'a> Spec<'a> {
    pub(crate) fn new(graph: &'a Graph, modules: &'a [NodeId]) -> Self {
        Self { graph, modules }
    }

    /// The outermost module of each file, in the order SANY analyzes them: dependencies first,
    /// the root module last
    pub fn modules(&self) -> impl Iterator<Item = ModuleRef<'a>> + use<'a> {
        let graph = self.graph;
        self.modules.iter().map(move |&id| ModuleRef { graph, id })
    }

    /// The root module
    pub fn root(&self) -> ModuleRef<'a> {
        let id = *self
            .modules
            .last()
            .expect("an accepted spec has a root module");
        ModuleRef {
            graph: self.graph,
            id,
        }
    }

    /// The module named `name`: a file's outermost module, or failing that the first module
    /// of that name nested in one, searching the files in analysis order
    pub fn module(&self, name: &str) -> Option<ModuleRef<'a>> {
        fn search<'a>(module: ModuleRef<'a>, name: &str) -> Option<ModuleRef<'a>> {
            module.inner_modules().find_map(|inner| {
                (inner.name() == name)
                    .then_some(inner)
                    .or_else(|| search(inner, name))
            })
        }
        self.modules()
            .find(|m| m.name() == name)
            .or_else(|| self.modules().find_map(|m| search(m, name)))
    }
}

fn op_def(graph: &Graph, id: NodeId) -> &OpDef {
    match &graph[id].kind {
        NodeKind::OpDef(def) => def,
        other => unreachable!("expected an OpDefNode, found {other:?}"),
    }
}

fn op_decl(graph: &Graph, id: NodeId) -> &OpDecl {
    match &graph[id].kind {
        NodeKind::OpDecl(decl) => decl,
        other => unreachable!("expected an OpDeclNode, found {other:?}"),
    }
}

fn arity(arity: i32) -> usize {
    usize::try_from(arity).expect("a user symbol has a fixed arity")
}

fn level(graph: &Graph, id: NodeId) -> Option<Level> {
    exported_level(graph, id).map(Level::from_sany)
}

fn params(graph: &Graph, ids: &[NodeId]) -> Vec<Param> {
    ids.iter()
        .map(|&p| match &graph[p].kind {
            NodeKind::FormalParam(param) => Param {
                name: param.name.to_string(),
                arity: arity(param.arity),
            },
            other => unreachable!("expected a FormalParamNode, found {other:?}"),
        })
        .collect()
}

/// A formal parameter: `x`, or an operator parameter `F(_, _)` (arity 2)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    /// Its name
    pub name: String,
    /// 0, or the number of arguments an operator parameter takes
    pub arity: usize,
}

/// A declared constant or variable
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declared {
    /// Its name, or an operator symbol in SANY's canonical spelling
    pub name: String,
    /// 0, or the number of arguments an operator constant `F(_, _)` takes; always 0 for a
    /// variable
    pub arity: usize,
    /// The declaration it is
    pub key: DeclKey,
}

/// A module
#[derive(Clone, Copy)]
pub struct ModuleRef<'a> {
    graph: &'a Graph,
    id: NodeId,
}

impl fmt::Debug for ModuleRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ModuleRef({})", self.name())
    }
}

impl PartialEq for ModuleRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.graph, other.graph) && self.id == other.id
    }
}

impl<'a> ModuleRef<'a> {
    fn module(&self) -> &'a crate::sema::graph::Module {
        match &self.graph[self.id].kind {
            NodeKind::Module(module) => module,
            other => unreachable!("expected a ModuleNode, found {other:?}"),
        }
    }

    fn wrap(&self, id: NodeId) -> ModuleRef<'a> {
        ModuleRef {
            graph: self.graph,
            id,
        }
    }

    /// The module's name
    pub fn name(&self) -> &'a str {
        &self.module().name
    }

    /// Whether it is one of the standard modules built into this crate (`Naturals`,
    /// `Sequences`, `TLC`, ...)
    pub fn is_standard(&self) -> bool {
        self.module().is_standard
    }

    /// SANY's `isInstantiated`: whether some INSTANCE of the spec names it
    pub fn is_instantiated(&self) -> bool {
        self.module().is_instantiated
    }

    /// The modules named in EXTENDS, in order
    pub fn extends(&self) -> impl Iterator<Item = ModuleRef<'a>> + use<'a> {
        let this = *self;
        self.module().extendees.iter().map(move |&id| this.wrap(id))
    }

    /// The symbol `name` (SANY's spelling, `I!D` for a named instance's definition) denotes
    /// in the module's body, its enclosing modules' contexts included
    pub fn symbol(&self, name: &str) -> Option<SymbolRef<'a>> {
        let &(id, holder) = self.module().scope.get(name)?;
        Some(SymbolRef {
            graph: self.graph,
            id,
            holder,
        })
    }

    /// Every name the module's body can name, by SANY's spelling, with what it denotes
    pub fn symbols(&self) -> impl Iterator<Item = (&'a str, SymbolRef<'a>)> + use<'a> {
        let graph = self.graph;
        self.module()
            .scope
            .iter()
            .map(move |(name, &(id, holder))| (&**name, SymbolRef { graph, id, holder }))
    }

    /// The modules nested in this one's body, in order
    pub fn inner_modules(&self) -> impl Iterator<Item = ModuleRef<'a>> + use<'a> {
        let this = *self;
        self.module().mod_defs.iter().map(move |&id| this.wrap(id))
    }

    /// The constants in scope, the module's own and those of the modules it extends, in
    /// SANY's order, which follows its symbol table rather than the source; the lowered
    /// [`Module`](crate::lower::Module) lists a module's own in declaration order
    pub fn constants(&self) -> Vec<Declared> {
        self.declared(&self.module().constant_decls)
    }

    /// The variables in scope, the module's own and those of the modules it extends, in
    /// SANY's order, which follows its symbol table rather than the source; the lowered
    /// [`Module`](crate::lower::Module) lists a module's own in declaration order
    pub fn variables(&self) -> Vec<Declared> {
        self.declared(&self.module().variable_decls)
    }

    fn declared(&self, ids: &[NodeId]) -> Vec<Declared> {
        ids.iter()
            .map(|&id| {
                let decl = op_decl(self.graph, id);
                Declared {
                    name: decl.name.to_string(),
                    arity: arity(decl.arity),
                    key: DeclKey(id),
                }
            })
            .collect()
    }

    /// The operator and function definitions in scope, in definition order: the module's
    /// own, those of the modules it extends, and those its INSTANCEs bring in (`I!D` for a
    /// named instance, `D` for a bare one); not the module instance names themselves
    pub fn definitions(&self) -> impl Iterator<Item = DefRef<'a>> + use<'a> {
        let graph = self.graph;
        self.module()
            .op_defs
            .iter()
            .map(move |&id| DefRef { graph, id })
    }

    /// The definition in scope named `name`, as [`ModuleRef::definitions`] lists them
    pub fn definition(&self, name: &str) -> Option<DefRef<'a>> {
        self.definitions().find(|d| d.name() == name)
    }

    /// The module's own top-level INSTANCE statements and named instances `I == INSTANCE M`,
    /// in order
    pub fn instances(&self) -> impl Iterator<Item = InstanceRef<'a>> + use<'a> {
        let graph = self.graph;
        self.module()
            .instantiations
            .iter()
            .map(move |&id| InstanceRef { graph, id })
    }

    /// The assumptions in scope, the module's own and those of the modules it extends, in
    /// order
    pub fn assumptions(&self) -> impl Iterator<Item = AssumptionRef<'a>> + use<'a> {
        let graph = self.graph;
        self.module()
            .assumptions
            .iter()
            .map(move |&id| AssumptionRef { graph, id })
    }
}

/// A user-defined operator or function
#[derive(Clone, Copy)]
pub struct DefRef<'a> {
    graph: &'a Graph,
    id: NodeId,
}

impl fmt::Debug for DefRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DefRef({}/{})", self.name(), self.arity())
    }
}

impl<'a> DefRef<'a> {
    fn def(&self) -> &'a OpDef {
        op_def(self.graph, self.id)
    }

    /// Its name: `D`, `I!D` for one a named instance brings in, or an operator symbol in
    /// SANY's canonical spelling
    pub fn name(&self) -> &'a str {
        &self.def().name
    }

    /// The number of parameters; a function definition `f[x \in S] == e` takes none
    pub fn arity(&self) -> usize {
        arity(self.def().arity)
    }

    /// The parameters, in order; those of a parameterized instance `P(x) == INSTANCE M` come
    /// first in the definitions it brings in
    pub fn params(&self) -> Vec<Param> {
        params(self.graph, &self.def().params)
    }

    /// The level of its body, as SANY's level checker computed it for the parameters'
    /// levels; `None` when SANY did not level-check it
    pub fn level(&self) -> Option<Level> {
        level(self.graph, self.id)
    }

    /// SANY's `getAllParams()`: the names of the constants, variables and formal parameters
    /// that appear in its body, directly or through the definitions it uses, which TLC counts
    /// to tell a VIEW it prints as one line per variable
    pub fn all_params(&self) -> Vec<&'a str> {
        exported_all_params(self.graph, self.id)
    }

    /// Whether it is LOCAL
    pub fn is_local(&self) -> bool {
        self.def().local
    }

    /// Whether it is declared RECURSIVE or defined in a RECURSIVE section
    pub fn is_recursive(&self) -> bool {
        self.def().in_recursive
    }

    /// The module it was defined in, SANY's `originallyDefinedInModule`: the module whose
    /// text defines it, or for `I!D`, the module the instance is in; `source()`'s module is
    /// the instantiated one
    pub fn defined_in(&self) -> Option<ModuleRef<'a>> {
        self.def().originally_defined_in.map(|id| ModuleRef {
            graph: self.graph,
            id,
        })
    }

    /// For a definition an INSTANCE brings in, the definition it instantiates; `None` for a
    /// definition that is its own source
    pub fn source(&self) -> Option<DefRef<'a>> {
        self.def().source.map(|id| DefRef {
            graph: self.graph,
            id,
        })
    }

    /// The declaration SANY's symbol table selects for it
    pub fn key(&self) -> DeclKey {
        DeclKey(self.id)
    }

    /// The bodies TLC's lookup (`SymbolNodeValueLookupProvider.lookup`) reads a binding on,
    /// outermost first: its own body, then while that is a substitution wrapper of a bare
    /// INSTANCE, the body the wrapper holds
    pub fn body_layers(&self) -> Vec<BodyKey> {
        let mut layers = Vec::new();
        let mut body = self.def().body;
        while let Some(id) = body {
            layers.push(BodyKey(id));
            body = match &self.graph[id].kind {
                NodeKind::SubstIn(s) if !s.ap => Some(s.body),
                _ => None,
            };
        }
        layers
    }

    /// The definition whose text it copies, following every INSTANCE back to the one
    /// written in a module; itself when it is written
    pub fn written(&self) -> DefRef<'a> {
        let mut def = *self;
        while let Some(source) = def.source() {
            def = source;
        }
        def
    }
}

/// The identity of a declaration: two names denote one declaration exactly when SANY's
/// symbol table selects one node for both, which is what TLC sets a binding on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DeclKey(NodeId);

/// The identity of a definition body, which every declaration sharing that body reads
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BodyKey(NodeId);

/// What a name in a module's scope denotes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    /// A CONSTANT, `F(_)` included
    Constant,
    /// A VARIABLE
    Variable,
    /// A user-defined operator or function, an instance's `I!D` included
    Definition,
    /// The name of a named instance, a theorem, an assumption or another symbol no
    /// binding can set
    Other,
}

/// A name of a module's scope, as SANY's symbol table resolves it once the module is
/// generated, an inner module seeing its enclosing modules' contexts below its own
#[derive(Clone, Copy)]
pub struct SymbolRef<'a> {
    graph: &'a Graph,
    id: NodeId,
    holder: NodeId,
}

impl fmt::Debug for SymbolRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "SymbolRef({:?} in {})",
            self.graph[self.id].name(),
            self.holder().name()
        )
    }
}

impl<'a> SymbolRef<'a> {
    /// The declaration it selects
    pub fn key(&self) -> DeclKey {
        DeclKey(self.id)
    }

    /// The module whose own context holds it: the module itself, or an enclosing one
    pub fn holder(&self) -> ModuleRef<'a> {
        ModuleRef {
            graph: self.graph,
            id: self.holder,
        }
    }

    /// What it denotes
    pub fn kind(&self) -> SymbolKind {
        match &self.graph[self.id].kind {
            NodeKind::OpDecl(d) if d.kind == kind::CONSTANT_DECL => SymbolKind::Constant,
            NodeKind::OpDecl(d) if d.kind == kind::VARIABLE_DECL => SymbolKind::Variable,
            NodeKind::OpDef(d) if d.kind == OpDefKind::UserDefined => SymbolKind::Definition,
            _ => SymbolKind::Other,
        }
    }

    /// The number of arguments it takes
    pub fn arity(&self) -> usize {
        match &self.graph[self.id].kind {
            NodeKind::OpDecl(d) => arity(d.arity),
            NodeKind::OpDef(d) => usize::try_from(d.arity).unwrap_or(0),
            _ => 0,
        }
    }

    /// The definition it is, for [`SymbolKind::Definition`]
    pub fn definition(&self) -> Option<DefRef<'a>> {
        (self.kind() == SymbolKind::Definition).then_some(DefRef {
            graph: self.graph,
            id: self.id,
        })
    }
}

/// An INSTANCE statement or named instance
#[derive(Clone, Copy)]
pub struct InstanceRef<'a> {
    graph: &'a Graph,
    id: NodeId,
}

impl fmt::Debug for InstanceRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "InstanceRef({} == INSTANCE {})",
            self.name().unwrap_or("_"),
            self.module().name()
        )
    }
}

impl<'a> InstanceRef<'a> {
    fn instance(&self) -> &'a crate::sema::graph::Instance {
        match &self.graph[self.id].kind {
            NodeKind::Instance(instance) => instance,
            other => unreachable!("expected an InstanceNode, found {other:?}"),
        }
    }

    /// The name `I` of `I == INSTANCE M`, `None` for a bare INSTANCE
    pub fn name(&self) -> Option<&'a str> {
        self.instance().name.as_deref()
    }

    /// The parameters of a parameterized instance `P(x) == INSTANCE M`, in order
    pub fn params(&self) -> Vec<Param> {
        params(self.graph, &self.instance().params)
    }

    /// The instantiated module
    pub fn module(&self) -> ModuleRef<'a> {
        ModuleRef {
            graph: self.graph,
            id: self.instance().module,
        }
    }

    /// Whether it is LOCAL
    pub fn is_local(&self) -> bool {
        self.instance().local
    }

    /// One substitution per constant and variable of the instantiated module, explicit
    /// (`WITH`) or implicit, in SANY's order, which follows its symbol table rather than the
    /// source; [`SubstRef::is_implicit`] tells them apart
    pub fn substitutions(&self) -> impl Iterator<Item = SubstRef<'a>> + use<'a> {
        let graph = self.graph;
        self.instance()
            .substs
            .iter()
            .map(move |subst| SubstRef { graph, subst })
    }

    /// The substitution for the constant or variable `target` of the instantiated module
    pub fn substitution(&self, target: &str) -> Option<SubstRef<'a>> {
        self.substitutions().find(|s| s.target() == target)
    }
}

/// What a substitution replaces
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubstTarget {
    /// A CONSTANT of the instantiated module
    Constant,
    /// A VARIABLE of the instantiated module
    Variable,
}

/// `x <- e` in an instance, written or implicit
#[derive(Clone, Copy)]
pub struct SubstRef<'a> {
    graph: &'a Graph,
    subst: &'a Subst,
}

impl fmt::Debug for SubstRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "SubstRef({} <- {:?}{})",
            self.target(),
            self.level(),
            if self.is_implicit() { ", implicit" } else { "" }
        )
    }
}

impl<'a> SubstRef<'a> {
    /// The name of the substituted constant or variable of the instantiated module
    pub fn target(&self) -> &'a str {
        &op_decl(self.graph, self.subst.op).name
    }

    /// Whether the target is a constant or a variable
    pub fn target_kind(&self) -> SubstTarget {
        match op_decl(self.graph, self.subst.op).kind {
            kind::VARIABLE_DECL => SubstTarget::Variable,
            _ => SubstTarget::Constant,
        }
    }

    /// The target's arity: 0, or the number of arguments an operator constant takes, which
    /// the substituted operator takes too
    pub fn target_arity(&self) -> usize {
        arity(op_decl(self.graph, self.subst.op).arity)
    }

    /// Whether TLA+ added it: the instancing module's own symbol of the target's name
    pub fn is_implicit(&self) -> bool {
        self.subst.implicit
    }

    /// The level of the substituted expression, `None` when SANY did not level-check it
    pub fn level(&self) -> Option<Level> {
        level(self.graph, self.subst.expr)
    }
}

/// An ASSUME
#[derive(Clone, Copy)]
pub struct AssumptionRef<'a> {
    graph: &'a Graph,
    id: NodeId,
}

impl fmt::Debug for AssumptionRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AssumptionRef({:?}, {:?})", self.name(), self.level())
    }
}

impl<'a> AssumptionRef<'a> {
    fn assume(&self) -> &'a crate::sema::graph::Assume {
        match &self.graph[self.id].kind {
            NodeKind::Assume(assume) => assume,
            other => unreachable!("expected an AssumeNode, found {other:?}"),
        }
    }

    /// The name of a named assumption `ASSUME A == e`
    pub fn name(&self) -> Option<&'a str> {
        let def = self.assume().def?;
        self.graph[def].name().map(|name| &**name)
    }

    /// The level of the assumed expression, which SANY requires to be constant
    pub fn level(&self) -> Option<Level> {
        level(self.graph, self.assume().expr)
    }

    /// The outermost module of the file whose text holds it
    pub fn module_name(&self) -> Option<&'a str> {
        self.graph[self.id].loc.as_ref().map(|loc| &*loc.module)
    }
}
