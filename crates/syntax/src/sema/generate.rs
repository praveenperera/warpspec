//! SANY's `Generator`: builds the semantic graph of one file's modules from their syntax trees
//!
//! The port follows `Generator.java` method by method, together with the parts of `Context`,
//! `SymbolTable`, `ExternalModuleTable` and the node constructors it relies on (the
//! constructors of `OpDefNode`, `OpDeclNode`, `FormalParamNode` and `ThmOrAssumpDefNode` add
//! the node to the symbol table, and the checking constructor of `OpApplNode` runs the
//! operator's `match`, which reports arity errors). SANY's `throw errors.addMessage(...)`,
//! which ends semantic analysis, is [`Abort`]
//!
//! - `module.rs`: modules, declarations, definitions, LET, RECURSIVE, INSTANCE, ASSUME and
//!   THEOREM
//! - `expr.rs`: expressions, labels and operator arguments
//! - `select.rs`: `selectorToNode`, the resolution of `!`-separated names
//! - `proof.rs`: ASSUME/PROVE, NEW, proofs and USE/HIDE

mod builtins;
mod context;
mod expr;
mod module;
mod proof;
mod select;

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use crate::diag::{Phase, Range};
use crate::sema::Report;
use crate::sema::graph::{
    DefLevels, FormalParam, Graph, Label, Loc, Module, NodeId, NodeKind, OpAppl, OpArg, OpDecl,
    OpDef, OpDefKind, kind,
};
use crate::sema::level;
use crate::sema::load::SourceFile;
use builtins::BUILTINS;
use context::{Context, CtxId, Space};

/// SANY's `ExternalModuleTable`: the modules generated so far, by name, with the contexts
/// that EXTENDS and INSTANCE import from them
///
/// It also holds what SANY keeps in static fields or inside nodes and that later files need:
/// the built-in operators (`Context.initialContext`), every context, which `ModuleNode` and
/// `LetInNode` keep a reference to, and the shared placeholder nodes
#[derive(Debug)]
pub struct ModuleTable {
    /// The built-in `OpDefNode`s by name
    builtins: HashMap<Rc<str>, NodeId>,
    /// The built-ins in the order SANY's global context adds them
    global: Vec<(Rc<str>, NodeId)>,
    /// Every context created so far
    contexts: Vec<Context>,
    /// The outermost modules generated so far, by name, with their external contexts
    modules: HashMap<Rc<str>, (NodeId, CtxId)>,
    /// The context of every `ModuleNode`, inner modules included (`ModuleNode.ctxt`)
    module_contexts: HashMap<NodeId, CtxId>,
    /// The context of every `LetInNode` (`LetInNode.context`), which `!` selectors search
    let_contexts: HashMap<NodeId, CtxId>,
    /// `Generator.InAssumeDummyNode`, the marker of an ordinary ASSUME's scope
    in_assume: NodeId,
    /// SANY's `nullOAN`, `nullODN`, `nullOpArg` and `nullLabelNode`, which the generator
    /// returns after reporting an error; created on first use
    nulls: Option<Nulls>,
}

#[derive(Clone, Copy, Debug)]
struct Nulls {
    oan: NodeId,
    odn: NodeId,
    op_arg: NodeId,
    label: NodeId,
}

impl ModuleTable {
    /// A table holding no modules; creates the built-in operators in `graph`
    pub fn new(graph: &mut Graph) -> Self {
        let mut builtins = HashMap::new();
        let mut global = Vec::new();
        for &(name, arity) in BUILTINS {
            let params = (0..arity.max(0))
                .map(|i| {
                    graph.add(
                        None,
                        NodeKind::FormalParam(FormalParam {
                            name: Rc::from(format!("Formal_{i}")),
                            arity: 0,
                        }),
                    )
                })
                .collect();
            let name: Rc<str> = Rc::from(name);
            let def = graph.add(
                None,
                NodeKind::OpDef(OpDef {
                    kind: OpDefKind::BuiltIn,
                    name: name.clone(),
                    arity,
                    params,
                    body: None,
                    local: false,
                    source: None,
                    originally_defined_in: None,
                    step_node: None,
                    let_in_level: -1,
                    in_recursive: false,
                    in_recursive_section: false,
                    recursive_section: -1,
                    is_defined: true,
                    labels: None,
                    compound_id: None,
                    levels: Default::default(),
                }),
            );
            builtins.insert(name.clone(), def);
            global.push((name, def));
        }
        // SANY builds the marker with kind 0, so it is neither a CONSTANT nor a VARIABLE
        let in_assume = graph.add(
            None,
            NodeKind::OpDecl(OpDecl {
                kind: 0,
                name: Rc::from("$$InAssume"),
                arity: 0,
            }),
        );
        Self {
            builtins,
            global,
            contexts: Vec::new(),
            modules: HashMap::new(),
            module_contexts: HashMap::new(),
            let_contexts: HashMap::new(),
            in_assume,
            nulls: None,
        }
    }

    fn new_context(&mut self) -> CtxId {
        self.contexts.push(Context::default());
        CtxId(self.contexts.len() - 1)
    }

    /// A context holding the built-ins, as `SymbolTable` seeds each outermost module's
    /// context with `Context.getGlobalContext().duplicate()`
    fn new_module_context(&mut self) -> CtxId {
        self.contexts.push(Context::with_builtins(&self.global));
        CtxId(self.contexts.len() - 1)
    }
}

/// Generates the `ModuleNode` of `file`'s outermost module (and its inner modules), adds it to
/// `table`, and reports errors to `report`; `None` when generation had to stop
pub fn generate(
    graph: &mut Graph,
    table: &mut ModuleTable,
    file: &SourceFile,
    report: &mut Report,
) -> Option<NodeId> {
    let mut generator = Generator::new(graph, table, report, file.name.clone());
    let base = generator.table.new_module_context();
    generator.stack.push(base);
    let module = generator.generate_module(&file.module, None, base).ok()?;
    if let NodeKind::Module(m) = &mut generator.graph[module].kind {
        m.is_standard = file.standard;
    }
    generator
        .table
        .modules
        .entry(file.name.clone())
        .or_insert((module, base));
    Some(module)
}

/// The names an `OpApplNode` binds: `\E x, y : P` binds unbounded names, `\E x \in S, <<a, b>> \in T : P`
/// binds groups of names each over its domain, written as a tuple or not
#[derive(Clone, Default)]
struct Binders {
    unbounded: Option<Vec<NodeId>>,
    bounded: Option<Vec<Vec<NodeId>>>,
    tuple_ors: Vec<bool>,
    ranges: Vec<NodeId>,
}

impl Binders {
    fn unbounded(names: Vec<NodeId>) -> Self {
        Binders {
            unbounded: Some(names),
            ..Binders::default()
        }
    }

    fn bounded(groups: Vec<Vec<NodeId>>, tuple_ors: Vec<bool>, ranges: Vec<NodeId>) -> Self {
        Binders {
            bounded: Some(groups),
            tuple_ors,
            ranges,
            ..Binders::default()
        }
    }

    /// The bounded names, group after group
    fn bounded_names(&self) -> Vec<NodeId> {
        self.bounded.iter().flatten().flatten().copied().collect()
    }
}

/// The fields of a user-defined `OpDefNode` that differ between SANY's constructor calls
struct UserOpDef {
    name: Rc<str>,
    params: Vec<NodeId>,
    local: bool,
    body: Option<NodeId>,
    /// `originallyDefinedInModule`
    module: Option<NodeId>,
    range: Range,
    /// False for a RECURSIVE declaration not yet defined
    defined: bool,
    source: Option<NodeId>,
}

/// SANY's `AbortException`: an error that ends semantic analysis, already reported
#[derive(Debug)]
pub(super) struct Abort;

type Gen<T> = Result<T, Abort>;

/// The module SANY names for a node without a location (`SyntaxTreeNode.nullSTN`)
const BUILTINS_MODULE: &str = "--TLA+ BUILTINS--";

/// `MaxLetInLevel` and `maxAPDepth`
const MAX_LET_IN_LEVEL: usize = 100;
const MAX_AP_DEPTH: usize = 100;

/// The kinds of `SymbolNode`, which SANY tells apart by Java class
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SymClass {
    OpDef,
    OpDecl,
    FormalParam,
    Module,
    ThmOrAssumpDef,
    Other,
}

/// The generator's state for one file
pub(super) struct Generator<'g> {
    graph: &'g mut Graph,
    table: &'g mut ModuleTable,
    report: &'g mut Report,
    /// The file's outermost module, which every location names
    file: Rc<str>,
    /// The symbol table's contexts, innermost last
    stack: Vec<CtxId>,
    /// `excStack` and `excSpecStack`: the `$Except` applications and the `$Pair` of the
    /// clause being generated, which `@` refers to
    exc_stack: Vec<NodeId>,
    exc_spec_stack: Vec<NodeId>,
    /// `functions`: the functions being defined, innermost last, with their
    /// `$NonRecursiveFcnSpec` applications
    functions: Vec<(Rc<str>, NodeId)>,
    /// `LSlabels` and `LSparamSeq`: per definition or labelled expression being generated,
    /// its labels so far and the bound parameters in scope
    ls_labels: Vec<Option<BTreeMap<Rc<str>, NodeId>>>,
    ls_params: Vec<Vec<Vec<NodeId>>>,
    assume_prove_depth: usize,
    /// `currentGoal`: the named theorem or step whose ASSUME/PROVE is being generated
    current_goal: Option<NodeId>,
    current_goal_clause: i32,
    in_scope_of_ap_decl: [bool; MAX_AP_DEPTH],
    /// `curLevel`: the LET nesting depth
    cur_level: usize,
    unresolved_cnt: [i32; MAX_LET_IN_LEVEL],
    unresolved_sum: i32,
    recursive_section_count: i32,
    module_nesting_level: i32,
    /// `ModuleNode.recursiveDecls`: the RECURSIVE declarations of each module being generated
    recursive_decls: HashMap<NodeId, Vec<NodeId>>,
    /// The levels of the enclosing step proofs, which an unnumbered proof's level follows
    proof_levels: Vec<i32>,
}

impl<'g> Generator<'g> {
    fn new(
        graph: &'g mut Graph,
        table: &'g mut ModuleTable,
        report: &'g mut Report,
        file: Rc<str>,
    ) -> Self {
        Self {
            graph,
            table,
            report,
            file,
            stack: Vec::new(),
            exc_stack: Vec::new(),
            exc_spec_stack: Vec::new(),
            functions: Vec::new(),
            ls_labels: Vec::new(),
            ls_params: Vec::new(),
            assume_prove_depth: 0,
            current_goal: None,
            current_goal_clause: 0,
            in_scope_of_ap_decl: [false; MAX_AP_DEPTH],
            cur_level: 0,
            unresolved_cnt: [0; MAX_LET_IN_LEVEL],
            unresolved_sum: 0,
            recursive_section_count: 0,
            module_nesting_level: -1,
            recursive_decls: HashMap::new(),
            proof_levels: Vec::new(),
        }
    }

    // ---- errors ----

    fn loc(&self, range: Range) -> Option<Loc> {
        Some(Loc {
            module: self.file.clone(),
            range,
        })
    }

    /// Reports an error at `range`; without one, SANY's location is `nullSTN`'s, which
    /// names the built-ins' pseudo-module
    fn error(&mut self, range: Option<Range>, message: String) {
        let loc = range.and_then(|range| self.loc(range));
        self.report
            .error(Phase::Semantic, BUILTINS_MODULE, loc.as_ref(), message);
    }

    /// Reports an error at a node's location (built-ins and the null nodes have none)
    fn error_at(&mut self, node: NodeId, message: String) {
        let loc = self.graph[node].loc.clone();
        self.report
            .error(Phase::Semantic, BUILTINS_MODULE, loc.as_ref(), message);
    }

    /// Reports a warning at a node's location
    fn warning_at(&mut self, node: NodeId, message: String) {
        let loc = self.graph[node].loc.clone();
        self.report
            .warning(Phase::Semantic, BUILTINS_MODULE, loc.as_ref(), message);
    }

    /// `throw errors.addMessage(...)`
    fn abort(&mut self, range: Option<Range>, message: String) -> Abort {
        self.error(range, message);
        Abort
    }

    /// Where a node is, for messages
    fn where_is(&self, node: NodeId) -> String {
        match &self.graph[node].loc {
            Some(loc) => format!("{} of module {}", loc.range, loc.module),
            None => "--TLA+ BUILTINS--".to_owned(),
        }
    }

    fn range_of(&self, node: NodeId) -> Option<Range> {
        self.graph[node].loc.as_ref().map(|loc| loc.range)
    }

    // ---- nodes ----

    fn add(&mut self, range: Option<Range>, kind: NodeKind) -> NodeId {
        let loc = range.and_then(|range| self.loc(range));
        self.graph.add(loc, kind)
    }

    fn nulls(&mut self) -> Nulls {
        if let Some(nulls) = self.table.nulls {
            return nulls;
        }
        let odn = self.graph.add(
            None,
            NodeKind::OpDef(OpDef {
                kind: OpDefKind::BuiltIn,
                name: Rc::from("nullODN"),
                arity: -2,
                params: Vec::new(),
                body: None,
                local: false,
                source: None,
                originally_defined_in: None,
                step_node: None,
                let_in_level: -1,
                in_recursive: false,
                in_recursive_section: false,
                recursive_section: -1,
                is_defined: false,
                labels: None,
                compound_id: None,
                levels: Default::default(),
            }),
        );
        let oan = self
            .graph
            .add(None, NodeKind::OpAppl(plain_appl(odn, Vec::new())));
        let op_arg = self.graph.add(
            None,
            NodeKind::OpArg(OpArg {
                op: odn,
                name: Rc::from("nullOpArg"),
                arity: -2,
            }),
        );
        let label = self.graph.add(
            None,
            NodeKind::Label(Label {
                name: Rc::from("nullLabelNode"),
                arity: 0,
                params: Vec::new(),
                is_assume_prove: false,
                body: oan,
                labels: None,
                goal: None,
                goal_clause: 0,
            }),
        );
        let nulls = Nulls {
            oan,
            odn,
            op_arg,
            label,
        };
        self.table.nulls = Some(nulls);
        nulls
    }

    /// `nullOAN`
    fn null_oan(&mut self) -> NodeId {
        self.nulls().oan
    }

    /// A Java `null` where the graph needs a node; only reachable after an error
    fn or_null(&mut self, node: Option<NodeId>) -> NodeId {
        match node {
            Some(node) => node,
            None => self.null_oan(),
        }
    }

    fn builtin(&self, name: &str) -> NodeId {
        self.table.builtins[name]
    }

    /// The unchecking `OpApplNode` constructor for a built-in
    fn appl(&mut self, op: &str, operands: Vec<Option<NodeId>>, range: Range) -> NodeId {
        let op = self.builtin(op);
        self.add(Some(range), NodeKind::OpAppl(plain_appl(op, operands)))
    }

    /// The `OpApplNode` constructor for a built-in binding names
    fn appl_bound(
        &mut self,
        op: &str,
        operands: Vec<Option<NodeId>>,
        binders: Binders,
        range: Range,
    ) -> NodeId {
        let op = self.builtin(op);
        self.add(
            Some(range),
            NodeKind::OpAppl(OpAppl {
                operator: op,
                operands,
                unbounded: binders.unbounded,
                bounded: binders.bounded,
                ranges: binders.ranges,
                tuple_ors: binders.tuple_ors,
                subexpression_of: None,
            }),
        )
    }

    /// The checking `OpApplNode` constructor, which runs the operator's `match`
    fn appl_checked(
        &mut self,
        op: NodeId,
        operands: Vec<Option<NodeId>>,
        range: Range,
    ) -> Gen<NodeId> {
        let node = self.add(
            Some(range),
            NodeKind::OpAppl(plain_appl(op, operands.clone())),
        );
        self.match_appl(op, &operands, Some(range))?;
        Ok(node)
    }

    /// `SymbolNode.match`: whether `args` fit operator `op`, reporting the errors
    fn match_appl(&mut self, op: NodeId, args: &[Option<NodeId>], range: Option<Range>) -> Gen<()> {
        let node = &self.graph[op];
        match &node.kind {
            NodeKind::OpDef(def) => {
                let def = def.clone();
                match def.kind {
                    OpDefKind::ModuleInstance => self.error(
                        range,
                        "Module instance identifier where operator should be.".to_owned(),
                    ),
                    _ if def.arity == -1 => {
                        for (i, arg) in args.iter().enumerate() {
                            if self.is_op_arg(*arg) {
                                self.error(
                                    range,
                                    format!(
                                        "Illegal expression used as argument {} to operator '{}'.",
                                        i + 1,
                                        def.name
                                    ),
                                );
                            }
                        }
                    }
                    _ if def.params.len() != args.len() => self.error(
                        range,
                        format!(
                            "Wrong number of arguments ({}) given to operator '{}', \nwhich requires {} arguments.",
                            args.len(),
                            def.name,
                            def.params.len()
                        ),
                    ),
                    OpDefKind::BuiltIn => {
                        for (i, arg) in args.iter().enumerate() {
                            if self.is_op_arg(*arg) {
                                self.error(
                                    range,
                                    format!(
                                        "Non-expression used as argument number {} to BuiltIn operator '{}'.",
                                        i + 1,
                                        def.name
                                    ),
                                );
                            }
                        }
                    }
                    OpDefKind::UserDefined => {
                        for (i, &param) in def.params.iter().enumerate() {
                            let param_arity = self.arity(param);
                            if param_arity == 0 {
                                if self.is_op_arg(args[i]) {
                                    self.error(
                                        range,
                                        format!(
                                            "Operator used in argument number {} has incorrect number of arguments.",
                                            i + 1
                                        ),
                                    );
                                }
                            } else if param_arity > 0 {
                                if !self.matching_op_arg_operand(param_arity, args[i]) {
                                    self.error(
                                        range,
                                        format!(
                                            "Argument number {} to operator '{}' \nshould be a {param_arity}-parameter operator.",
                                            i + 1,
                                            def.name
                                        ),
                                    );
                                }
                            } else {
                                self.error(
                                    range,
                                    format!(
                                        "Internal error: Operator '{}' indicates that it requires \na negative number of arguments.",
                                        def.name
                                    ),
                                );
                            }
                        }
                    }
                    OpDefKind::NumberedProofStep => {
                        return Err(self.abort(
                            None,
                            "Internal error: operator neither BuiltIn nor UserDefined \nin call to OpDefNode.match()".to_owned(),
                        ));
                    }
                }
            }
            NodeKind::OpDecl(decl) if decl.arity as usize != args.len() || decl.arity < 0 => {
                self.error(
                    range,
                    "Operator used with the wrong number of arguments.".to_owned(),
                );
            }
            // `FormalParamNode`, `ThmOrAssumpDefNode` and `ModuleNode` report nothing
            _ => {}
        }
        Ok(())
    }

    /// `OpDefNode.matchingOpArgOperand`
    fn matching_op_arg_operand(&self, param_arity: i32, arg: Option<NodeId>) -> bool {
        let Some(NodeKind::OpArg(op_arg)) = arg.map(|arg| &self.graph[arg].kind) else {
            return false;
        };
        if op_arg.arity != param_arity {
            return false;
        }
        if let NodeKind::OpDef(def) = &self.graph[op_arg.op].kind {
            // SANY walks `getArity()` many of the parameters
            for j in 0..def.arity.max(0) as usize {
                if def.params.get(j).is_some_and(|&p| self.arity(p) > 0) {
                    return false;
                }
            }
        }
        true
    }

    fn is_op_arg(&self, node: Option<NodeId>) -> bool {
        node.is_some_and(|node| matches!(self.graph[node].kind, NodeKind::OpArg(_)))
    }

    /// The `OpArgNode` constructor
    fn op_arg(&mut self, op: NodeId, range: Range) -> NodeId {
        let name = self.name(op);
        let arity = self.arity(op);
        self.add(Some(range), NodeKind::OpArg(OpArg { op, name, arity }))
    }

    /// The `FormalParamNode` constructor, which declares it when `declare` is set
    fn formal_param(
        &mut self,
        name: Rc<str>,
        arity: i32,
        range: Option<Range>,
        declare: bool,
    ) -> NodeId {
        let node = self.add(
            range,
            NodeKind::FormalParam(FormalParam {
                name: name.clone(),
                arity,
            }),
        );
        if declare {
            self.add_symbol(name, node);
        }
        node
    }

    /// The `OpDeclNode` constructor, which fixes the declaration's level; the caller declares
    /// it when SANY passes the symbol table
    fn op_decl(
        &mut self,
        name: Rc<str>,
        decl_kind: i32,
        level: i32,
        arity: i32,
        range: Range,
    ) -> NodeId {
        let node = self.add(
            Some(range),
            NodeKind::OpDecl(OpDecl {
                kind: decl_kind,
                name: name.clone(),
                arity,
            }),
        );
        level::init_decl_levels(self.graph, node);
        debug_assert_eq!(self.graph[node].level.level, level);
        node
    }

    /// The `OpDefNode` constructor for a user definition; the caller declares it when SANY
    /// passes the symbol table
    fn user_op_def(&mut self, def: UserOpDef) -> NodeId {
        let UserOpDef {
            name,
            params,
            local,
            body,
            module,
            range,
            defined,
            source,
        } = def;
        let arity = params.len() as i32;
        let node = self.add(
            Some(range),
            NodeKind::OpDef(OpDef {
                kind: OpDefKind::UserDefined,
                name,
                arity,
                params,
                body,
                local,
                source,
                originally_defined_in: module,
                step_node: None,
                let_in_level: -1,
                in_recursive: false,
                in_recursive_section: false,
                recursive_section: -1,
                is_defined: defined,
                labels: None,
                compound_id: None,
                levels: DefLevels::default(),
            }),
        );
        level::init_def_levels(self.graph, node);
        node
    }

    // ---- symbols ----

    fn name(&self, node: NodeId) -> Rc<str> {
        match &self.graph[node].kind {
            NodeKind::OpArg(arg) => arg.name.clone(),
            _ => self.graph[node]
                .name()
                .cloned()
                .unwrap_or_else(|| Rc::from("")),
        }
    }

    /// `getArity()`
    fn arity(&self, node: NodeId) -> i32 {
        match &self.graph[node].kind {
            NodeKind::OpDef(d) => d.arity,
            NodeKind::OpDecl(d) => d.arity,
            NodeKind::FormalParam(p) => p.arity,
            NodeKind::Module(_) => -2,
            NodeKind::ThmOrAssumpDef(d) => d.arity,
            NodeKind::Label(l) => l.arity,
            NodeKind::OpArg(a) => a.arity,
            _ => 0,
        }
    }

    fn kind_of(&self, node: NodeId) -> i32 {
        self.graph[node].kind_number()
    }

    /// `isLocal()`
    fn is_local(&self, node: NodeId) -> bool {
        match &self.graph[node].kind {
            NodeKind::OpDef(d) => d.local,
            NodeKind::FormalParam(_) => true,
            NodeKind::ThmOrAssumpDef(d) => d.local,
            _ => false,
        }
    }

    fn class(&self, node: NodeId) -> SymClass {
        match &self.graph[node].kind {
            NodeKind::OpDef(_) => SymClass::OpDef,
            NodeKind::OpDecl(_) => SymClass::OpDecl,
            NodeKind::FormalParam(_) => SymClass::FormalParam,
            NodeKind::Module(_) => SymClass::Module,
            NodeKind::ThmOrAssumpDef(_) => SymClass::ThmOrAssumpDef,
            _ => SymClass::Other,
        }
    }

    fn op_def(&self, node: NodeId) -> &OpDef {
        match &self.graph[node].kind {
            NodeKind::OpDef(def) => def,
            other => unreachable!("expected an OpDefNode, found {other:?}"),
        }
    }

    fn op_def_mut(&mut self, node: NodeId) -> &mut OpDef {
        match &mut self.graph[node].kind {
            NodeKind::OpDef(def) => def,
            other => unreachable!("expected an OpDefNode, found {other:?}"),
        }
    }

    fn module_mut(&mut self, node: NodeId) -> &mut Module {
        match &mut self.graph[node].kind {
            NodeKind::Module(module) => module,
            other => unreachable!("expected a ModuleNode, found {other:?}"),
        }
    }

    fn module(&self, node: NodeId) -> &Module {
        match &self.graph[node].kind {
            NodeKind::Module(module) => module,
            other => unreachable!("expected a ModuleNode, found {other:?}"),
        }
    }

    /// The `getSource()` of an `OpDefNode` or `ThmOrAssumpDefNode`
    fn source_of(&self, node: NodeId) -> NodeId {
        match &self.graph[node].kind {
            NodeKind::OpDef(d) => d.source.unwrap_or(node),
            NodeKind::ThmOrAssumpDef(d) => d.source.unwrap_or(node),
            _ => node,
        }
    }

    /// `ModuleNode.isParameterFree`: no CONSTANT or VARIABLE in the module's context
    fn is_parameter_free(&self, module: NodeId) -> bool {
        let Some(&ctx) = self.table.module_contexts.get(&module) else {
            return true;
        };
        !self.table.contexts[ctx.0]
            .current()
            .any(|(space, _, node)| {
                space == Space::Symbol
                    && matches!(
                        &self.graph[node].kind,
                        NodeKind::OpDecl(decl)
                            if decl.kind == kind::CONSTANT_DECL || decl.kind == kind::VARIABLE_DECL
                    )
            })
    }

    /// `SymbolNode.sameOriginallyDefinedInModule`
    fn same_originally_defined_in_module(&self, this: NodeId, other: NodeId) -> bool {
        if self.class(this) != self.class(other) {
            return false;
        }
        let module = match (&self.graph[this].kind, &self.graph[other].kind) {
            (NodeKind::OpDef(_), NodeKind::OpDef(_)) => {
                let src = self.source_of(this);
                if src != self.source_of(other) {
                    return false;
                }
                self.op_def(src).originally_defined_in
            }
            (NodeKind::ThmOrAssumpDef(_), NodeKind::ThmOrAssumpDef(_)) => {
                let src = self.source_of(this);
                if src != self.source_of(other) {
                    return false;
                }
                match &self.graph[src].kind {
                    NodeKind::ThmOrAssumpDef(d) => d.originally_defined_in,
                    _ => None,
                }
            }
            _ => return false,
        };
        module.is_none_or(|module| self.is_parameter_free(module))
    }

    // ---- the symbol table ----

    fn top(&self) -> CtxId {
        *self.stack.last().expect("a context on the stack")
    }

    fn push_new_context(&mut self) -> CtxId {
        let ctx = self.table.new_context();
        self.stack.push(ctx);
        ctx
    }

    fn push_context(&mut self, ctx: CtxId) {
        self.stack.push(ctx);
    }

    fn pop_context(&mut self) {
        self.stack.pop();
    }

    /// `SymbolTable.resolveSymbol`
    fn resolve_symbol(&self, name: &str) -> Option<NodeId> {
        self.stack
            .iter()
            .rev()
            .find_map(|ctx| self.table.contexts[ctx.0].symbol(name))
    }

    /// `SymbolTable.resolveModule`
    fn resolve_module(&self, name: &str) -> Option<NodeId> {
        self.stack
            .iter()
            .rev()
            .find_map(|ctx| self.table.contexts[ctx.0].module(name))
            .or_else(|| self.table.modules.get(name).map(|&(module, _)| module))
    }

    /// `Generator.getContext`: the context of the module `name`
    fn module_context(&self, name: &str) -> Option<CtxId> {
        match self.resolve_module(name) {
            Some(module) => self.table.module_contexts.get(&module).copied(),
            None => self.table.modules.get(name).map(|&(_, ctx)| ctx),
        }
    }

    /// `SymbolTable.addSymbol`
    fn add_symbol(&mut self, name: Rc<str>, symbol: NodeId) -> bool {
        let Some(current) = self.resolve_symbol(&name) else {
            let top = self.top();
            self.table.contexts[top.0].add(Space::Symbol, name, symbol);
            return true;
        };
        if current == symbol {
            return true;
        }
        if matches!(&self.graph[current].kind, NodeKind::OpDef(d) if d.kind == OpDefKind::BuiltIn) {
            self.error_at(
                symbol,
                format!("Symbol {name} is a built-in operator, and cannot be redefined."),
            );
            return false;
        }
        let symbol_kind = self.kind_of(symbol);
        if symbol_kind == kind::FORMAL_PARAM
            || symbol_kind == kind::BOUND_SYMBOL
            || self.kind_of(current) != symbol_kind
            || self.arity(current) != self.arity(symbol)
        {
            let at = self.where_is(current);
            self.error_at(
                symbol,
                format!(
                    "Multiply-defined symbol '{name}': this definition or declaration conflicts \nwith the one at {at}."
                ),
            );
            return false;
        }
        if self.same_originally_defined_in_module(symbol, current) {
            return true;
        }
        let at = self.where_is(current);
        self.warning_at(
            symbol,
            format!(
                "Multiple declarations or definitions for symbol {name}.  \nThis duplicates the one at {at}."
            ),
        );
        true
    }

    /// `SymbolTable.addModule`
    fn add_module(&mut self, name: Rc<str>, module: NodeId) -> bool {
        let Some(current) = self.resolve_module(&name) else {
            let top = self.top();
            self.table.contexts[top.0].add(Space::Module, name, module);
            return true;
        };
        if current == module {
            return true;
        }
        let at = self.where_is(current);
        self.error_at(
            module,
            format!(
                "Multiply-defined module '{name}': this definition or declaration conflicts \nwith the one at {at}."
            ),
        );
        false
    }

    /// `Context.mergeExtendContext`: adds the non-LOCAL symbols of `from` to the top context
    fn merge_extend_context(&mut self, from: CtxId) {
        let top = self.top();
        let pairs: Vec<(Space, Rc<str>, NodeId)> = self.table.contexts[from.0].pairs().to_vec();
        for (space, name, sn) in pairs {
            if self.is_local(sn) {
                continue;
            }
            let existing = match space {
                Space::Symbol => self.table.contexts[top.0].symbol(&name),
                Space::Module => self.table.contexts[top.0].module(&name),
            };
            let Some(symbol) = existing else {
                self.table.contexts[top.0].add(space, name, sn);
                continue;
            };
            if symbol == sn {
                continue;
            }
            let at = self.where_is(symbol);
            if self.class(symbol) == self.class(sn) {
                if !self.same_originally_defined_in_module(symbol, sn) {
                    let what = kind_of_node(self.class(symbol));
                    self.warning_at(
                        sn,
                        format!(
                            "Warning: the {what} of '{name}' conflicts with \nits {what} at {at}."
                        ),
                    );
                }
            } else {
                let what = kind_of_node(self.class(sn));
                let other = kind_of_node(self.class(symbol));
                self.error_at(
                    sn,
                    format!("The {what} of '{name}' conflicts with \nits {other} at {at}."),
                );
            }
        }
    }

    // ---- recursion bookkeeping ----

    /// `checkIfInRecursiveSection`
    fn check_if_in_recursive_section(&mut self, range: Range, what: &str) {
        if self.unresolved_sum > 0 {
            self.error(
                Some(range),
                format!("{what} may not appear within a recursive definition section."),
            );
        }
    }

    /// `setOpDefNodeRecursionFields`
    fn set_op_def_recursion_fields(&mut self, odn: NodeId, cm: NodeId) {
        let cur_level = self.cur_level as i32;
        let in_section = self.unresolved_cnt[self.cur_level] > 0;
        let section = self.recursive_section_count;
        let open = self.unresolved_sum > 0;
        let def = self.op_def_mut(odn);
        def.let_in_level = cur_level;
        if open {
            def.recursive_section = section;
            def.in_recursive_section = in_section;
            self.module_mut(cm).op_defs_in_recursive_section.push(odn);
        }
    }

    // ---- labels ----

    /// `pushLS`
    fn push_ls(&mut self) {
        self.ls_labels.push(None);
        self.ls_params.push(Vec::new());
    }

    /// `popLabelNodeSet`
    fn pop_label_node_set(&mut self) -> Option<BTreeMap<Rc<str>, NodeId>> {
        self.ls_params.pop();
        self.ls_labels.pop().flatten()
    }

    /// `inOpDefNode`
    fn in_op_def_node(&self) -> bool {
        !self.ls_labels.is_empty()
    }

    /// `pushFormalParams`
    fn push_formal_params(&mut self, params: Vec<NodeId>) {
        if let Some(seq) = self.ls_params.last_mut() {
            seq.push(params);
        }
    }

    /// `popFormalParams`
    fn pop_formal_params(&mut self) {
        if let Some(seq) = self.ls_params.last_mut() {
            seq.pop();
        }
    }
}

/// An `OpApplNode` with no bound symbols
fn plain_appl(operator: NodeId, operands: Vec<Option<NodeId>>) -> OpAppl {
    OpAppl {
        operator,
        operands,
        unbounded: None,
        bounded: None,
        ranges: Vec::new(),
        tuple_ors: Vec::new(),
        subexpression_of: None,
    }
}

/// `Context.kindOfNode`
fn kind_of_node(class: SymClass) -> &'static str {
    match class {
        SymClass::OpDef | SymClass::FormalParam => "definition",
        _ => "declaration",
    }
}

/// The span from the start of `a` to the end of `b`
fn span(a: Range, b: Range) -> Range {
    Range {
        begin_line: a.begin_line,
        begin_col: a.begin_col,
        end_line: b.end_line,
        end_col: b.end_col,
    }
}
