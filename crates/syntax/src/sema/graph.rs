//! The semantic graph: SANY's semantic node classes (`tla2sany.semantic`) as one arena
//!
//! Every SANY node object is one [`Node`] here, named by a [`NodeId`]. Nodes refer to each
//! other by id, so a definition body shared between modules (as SANY shares the bodies of
//! extended and parameter-free instantiated definitions) is one node with one level
//! computation, exactly as in SANY. Field names follow the Java fields they port

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Index, IndexMut};
use std::rc::Rc;

use crate::diag::Range;

/// A node in the [`Graph`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Where a node comes from: the module whose file holds its text (for nodes of an inner
/// module, the outermost module of that file, as SANY records it) and its range
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loc {
    /// The name of the file's outermost module
    pub module: Rc<str>,
    /// The node's text
    pub range: Range,
}

/// All nodes of one checked spec
#[derive(Debug, Default)]
pub struct Graph {
    nodes: Vec<Node>,
}

impl Graph {
    /// Adds a node and returns its id
    pub fn add(&mut self, loc: Option<Loc>, kind: NodeKind) -> NodeId {
        let id = NodeId(u32::try_from(self.nodes.len()).expect("fewer than 2^32 nodes"));
        self.nodes.push(Node {
            loc,
            kind,
            level: LevelData::default(),
        });
        id
    }

    /// The ids of all nodes, in creation order
    pub fn ids(&self) -> impl Iterator<Item = NodeId> + use<> {
        (0..self.nodes.len() as u32).map(NodeId)
    }
}

impl Index<NodeId> for Graph {
    type Output = Node;

    fn index(&self, id: NodeId) -> &Node {
        &self.nodes[id.0 as usize]
    }
}

impl IndexMut<NodeId> for Graph {
    fn index_mut(&mut self, id: NodeId) -> &mut Node {
        &mut self.nodes[id.0 as usize]
    }
}

/// One semantic node: SANY's `SemanticNode` fields plus the subclass data
#[derive(Clone, Debug)]
pub struct Node {
    /// SANY's `stn` location; `None` for built-in operators and their parameters, which
    /// SANY creates without a syntax node
    pub loc: Option<Loc>,
    /// The subclass and its fields
    pub kind: NodeKind,
    /// `LevelNode`'s level-checking state
    pub level: LevelData,
}

/// SANY's `ASTConstants` kind numbers, which the XML export writes for declarations and the
/// level checker tests
pub mod kind {
    pub const MODULE: i32 = 1;
    pub const CONSTANT_DECL: i32 = 2;
    pub const VARIABLE_DECL: i32 = 3;
    pub const BOUND_SYMBOL: i32 = 4;
    pub const USER_DEFINED_OP: i32 = 5;
    pub const MODULE_INSTANCE: i32 = 6;
    pub const BUILT_IN: i32 = 7;
    pub const OP_ARG: i32 = 8;
    pub const OP_APPL: i32 = 9;
    pub const LET_IN: i32 = 10;
    pub const FORMAL_PARAM: i32 = 11;
    pub const THEOREM: i32 = 12;
    pub const SUBST_IN: i32 = 13;
    pub const ASSUME_PROVE: i32 = 14;
    pub const NUMERAL: i32 = 16;
    pub const DECIMAL: i32 = 17;
    pub const STRING: i32 = 18;
    pub const AT_NODE: i32 = 19;
    pub const ASSUME: i32 = 20;
    pub const INSTANCE: i32 = 21;
    pub const NEW_SYMB: i32 = 22;
    pub const THM_OR_ASSUMP_DEF: i32 = 23;
    pub const NEW_CONSTANT: i32 = 24;
    pub const NEW_VARIABLE: i32 = 25;
    pub const NEW_STATE: i32 = 26;
    pub const NEW_ACTION: i32 = 27;
    pub const NEW_TEMPORAL: i32 = 28;
    pub const LABEL: i32 = 29;
    pub const AP_SUBST_IN: i32 = 30;
    pub const USE: i32 = 31;
    pub const HIDE: i32 = 32;
    pub const LEAF_PROOF: i32 = 33;
    pub const NON_LEAF_PROOF: i32 = 34;
    pub const DEF_STEP: i32 = 36;
    pub const NUMBERED_PROOF_STEP: i32 = 37;
}

/// SANY's level values
pub mod levels {
    pub const CONSTANT: i32 = 0;
    pub const VARIABLE: i32 = 1;
    pub const ACTION: i32 = 2;
    pub const TEMPORAL: i32 = 3;
    /// `LevelConstants.MaxLevel`
    pub const MAX: i32 = 3;
    /// `LevelConstants.MinLevel`
    pub const MIN: i32 = 0;
}

/// The node classes
#[derive(Clone, Debug)]
pub enum NodeKind {
    /// `OpDefNode`: a built-in operator, a user definition or a module instance name
    OpDef(OpDef),
    /// `OpDeclNode`: a CONSTANT, VARIABLE or NEW declaration
    OpDecl(OpDecl),
    /// `FormalParamNode`: an operator parameter or bound identifier
    FormalParam(FormalParam),
    /// `ModuleNode`
    Module(Module),
    /// `ThmOrAssumpDefNode`: a named theorem, assumption or proof step
    ThmOrAssumpDef(ThmOrAssumpDef),
    /// `OpApplNode`
    OpAppl(OpAppl),
    /// `LetInNode`
    LetIn(LetIn),
    /// `SubstInNode` or `APSubstInNode`
    SubstIn(SubstIn),
    /// `AtNode`: `@` in an EXCEPT
    At(At),
    /// `NumeralNode`
    Numeral(Numeral),
    /// `DecimalNode`
    Decimal(Decimal),
    /// `StringNode`, holding the string's value
    Str(Rc<str>),
    /// `OpArgNode`: an operator used as an argument
    OpArg(OpArg),
    /// `LabelNode`
    Label(Label),
    /// `InstanceNode`
    Instance(Instance),
    /// `AssumeNode`
    Assume(Assume),
    /// `TheoremNode`, which also represents proof steps
    Theorem(Theorem),
    /// `AssumeProveNode`
    AssumeProve(AssumeProve),
    /// `NewSymbNode`
    NewSymb(NewSymb),
    /// `LeafProofNode`
    LeafProof(LeafProof),
    /// `NonLeafProofNode`
    NonLeafProof(NonLeafProof),
    /// `DefStepNode`
    DefStep(DefStep),
    /// `UseOrHideNode`
    UseOrHide(UseOrHide),
}

impl Node {
    /// SANY's `getKind()`
    pub fn kind_number(&self) -> i32 {
        match &self.kind {
            NodeKind::OpDef(def) => match def.kind {
                OpDefKind::BuiltIn => kind::BUILT_IN,
                OpDefKind::UserDefined => kind::USER_DEFINED_OP,
                OpDefKind::ModuleInstance => kind::MODULE_INSTANCE,
                OpDefKind::NumberedProofStep => kind::NUMBERED_PROOF_STEP,
            },
            NodeKind::OpDecl(decl) => decl.kind,
            NodeKind::FormalParam(_) => kind::FORMAL_PARAM,
            NodeKind::Module(_) => kind::MODULE,
            NodeKind::ThmOrAssumpDef(_) => kind::THM_OR_ASSUMP_DEF,
            NodeKind::OpAppl(_) => kind::OP_APPL,
            NodeKind::LetIn(_) => kind::LET_IN,
            NodeKind::SubstIn(s) => {
                if s.ap {
                    kind::AP_SUBST_IN
                } else {
                    kind::SUBST_IN
                }
            }
            NodeKind::At(_) => kind::AT_NODE,
            NodeKind::Numeral(_) => kind::NUMERAL,
            NodeKind::Decimal(_) => kind::DECIMAL,
            NodeKind::Str(_) => kind::STRING,
            NodeKind::OpArg(_) => kind::OP_ARG,
            NodeKind::Label(_) => kind::LABEL,
            NodeKind::Instance(_) => kind::INSTANCE,
            NodeKind::Assume(_) => kind::ASSUME,
            NodeKind::Theorem(_) => kind::THEOREM,
            NodeKind::AssumeProve(_) => kind::ASSUME_PROVE,
            NodeKind::NewSymb(_) => kind::NEW_SYMB,
            NodeKind::LeafProof(_) => kind::LEAF_PROOF,
            NodeKind::NonLeafProof(_) => kind::NON_LEAF_PROOF,
            NodeKind::DefStep(_) => kind::DEF_STEP,
            NodeKind::UseOrHide(u) => {
                if u.hide {
                    kind::HIDE
                } else {
                    kind::USE
                }
            }
        }
    }

    /// The symbol name of an `OpDefNode`, `OpDeclNode`, `FormalParamNode`, `ModuleNode`,
    /// `ThmOrAssumpDefNode` or `LabelNode`
    pub fn name(&self) -> Option<&Rc<str>> {
        match &self.kind {
            NodeKind::OpDef(d) => Some(&d.name),
            NodeKind::OpDecl(d) => Some(&d.name),
            NodeKind::FormalParam(p) => Some(&p.name),
            NodeKind::Module(m) => Some(&m.name),
            NodeKind::ThmOrAssumpDef(d) => Some(&d.name),
            NodeKind::Label(l) => Some(&l.name),
            _ => None,
        }
    }
}

/// `OpDefNode`'s kind
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpDefKind {
    /// `BuiltInKind`
    BuiltIn,
    /// `UserDefinedOpKind`
    UserDefined,
    /// `ModuleInstanceKind`: the name `I` of `I == INSTANCE M`
    ModuleInstance,
    /// `NumberedProofStepKind`: the name of a numbered USE, HIDE, DEFINE or INSTANCE step,
    /// which SANY puts in the symbol table so the step number resolves (`stepNode` is the step)
    NumberedProofStep,
}

/// The level-checking results `OpDefNode` and `ThmOrAssumpDefNode` share (`AnyDefNode`)
#[derive(Clone, Debug, Default)]
pub struct DefLevels {
    /// `maxLevels`
    pub max_levels: Vec<i32>,
    /// `weights`
    pub weights: Vec<i32>,
    /// `minMaxLevel`
    pub min_max_level: Vec<Vec<i32>>,
    /// `opLevelCond`
    pub op_level_cond: Vec<Vec<Vec<bool>>>,
    /// `isLeibniz`
    pub is_leibniz: bool,
    /// `isLeibnizArg`, exported as the `leibniz` flag of each parameter
    pub is_leibniz_arg: Vec<bool>,
}

/// `OpDefNode`
#[derive(Clone, Debug)]
pub struct OpDef {
    pub kind: OpDefKind,
    /// The name, compound (`I!Op`) for definitions imported by a named instance
    pub name: Rc<str>,
    /// The number of arguments; -1 for built-ins that take any number
    pub arity: i32,
    /// The `FormalParamNode`s
    pub params: Vec<NodeId>,
    /// The body expression; `None` for built-ins, module instance names and a RECURSIVE
    /// declaration not yet defined
    pub body: Option<NodeId>,
    /// `local`
    pub local: bool,
    /// `source`: the definition this one was instantiated from, `None` when it is its own
    /// source (`getSource()` returns `this`)
    pub source: Option<NodeId>,
    /// `originallyDefinedInModule` (the `ModuleNode`)
    pub originally_defined_in: Option<NodeId>,
    /// `stepNode`: the step whose definition this is, for definitions made in proofs
    pub step_node: Option<NodeId>,
    /// `letInLevel`
    pub let_in_level: i32,
    /// `inRecursive`
    pub in_recursive: bool,
    /// `inRecursiveSection`
    pub in_recursive_section: bool,
    /// `recursiveSection`
    pub recursive_section: i32,
    /// `isDefined`
    pub is_defined: bool,
    /// `labels`: the labels in the body by name
    pub labels: Option<BTreeMap<Rc<str>, NodeId>>,
    /// `compoundID`
    pub compound_id: Option<Vec<Rc<str>>>,
    /// The level-checking results
    pub levels: DefLevels,
}

/// `OpDeclNode`
#[derive(Clone, Debug)]
pub struct OpDecl {
    /// [`kind::CONSTANT_DECL`], [`kind::VARIABLE_DECL`] or one of the `NEW` kinds
    pub kind: i32,
    pub name: Rc<str>,
    pub arity: i32,
}

/// `FormalParamNode`
#[derive(Clone, Debug)]
pub struct FormalParam {
    pub name: Rc<str>,
    pub arity: i32,
}

/// `ModuleNode`
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub name: Rc<str>,
    /// `extendees`: the modules named in EXTENDS, in order
    pub extendees: Vec<NodeId>,
    /// `getConstantDecls()`: every CONSTANT in the module's context, including extended ones
    pub constant_decls: Vec<NodeId>,
    /// `getVariableDecls()`
    pub variable_decls: Vec<NodeId>,
    /// `getOpDefs()`: the user-defined `OpDefNode`s of the context (no built-ins or module
    /// instance names), in definition order
    pub op_defs: Vec<NodeId>,
    /// `getThmOrAssDefs()`
    pub thm_or_ass_defs: Vec<NodeId>,
    /// The modules nested in this module's body, in order (the `ModuleNode`s of
    /// `getDefinitions()`, which the XML export walks; `getInnerModules()` would also list the
    /// inner modules of extended modules, which are level-checked with those modules)
    pub mod_defs: Vec<NodeId>,
    /// `getInstances()`
    pub instantiations: Vec<NodeId>,
    /// `getAssumptions()`, including extended ones
    pub assumptions: Vec<NodeId>,
    /// `getTheorems()`, including extended ones
    pub theorems: Vec<NodeId>,
    /// `getTopLevel()`: the module's own units in order
    pub top_level: Vec<NodeId>,
    /// `isInstantiated`
    pub is_instantiated: bool,
    /// `isStandard`
    pub is_standard: bool,
    /// `opDefsInRecursiveSection`: every `OpDefNode` created while generating this module
    /// whose `recursiveSection` is set (the RECURSIVE declarations and the definitions in
    /// their sections, including LET definitions), in creation order, so that each section's
    /// nodes are contiguous; `ModuleNode.levelCheck` checks these sections first
    pub op_defs_in_recursive_section: Vec<NodeId>,
    /// The `OpDefNode`s in the module's top-level context that are definitions
    /// (`UserDefinedOpKind`, `ModuleInstanceKind`) in context order, for `levelCheck`
    pub context_defs: Vec<NodeId>,
    /// Every non-built-in symbol the module's body can name, as SANY's symbol table resolves it
    /// once the module is generated: its own context first, then each enclosing module's,
    /// with the module whose context holds the symbol
    pub scope: BTreeMap<Rc<str>, (NodeId, NodeId)>,
}

/// `ThmOrAssumpDefNode`
#[derive(Clone, Debug)]
pub struct ThmOrAssumpDef {
    pub name: Rc<str>,
    /// `theorem`: a theorem or proof step rather than an assumption
    pub theorem: bool,
    /// `body`: the theorem's expression or ASSUME/PROVE
    pub body: Option<NodeId>,
    /// `thmOrAssump`: the `TheoremNode` or `AssumeNode`
    pub thm_or_assump: Option<NodeId>,
    pub originally_defined_in: Option<NodeId>,
    pub suffices: bool,
    pub labels: Option<BTreeMap<Rc<str>, NodeId>>,
    pub arity: i32,
    pub params: Vec<NodeId>,
    /// `source`, `None` when it is its own source
    pub source: Option<NodeId>,
    pub local: bool,
    pub levels: DefLevels,
}

/// `OpApplNode`
#[derive(Clone, Debug)]
pub struct OpAppl {
    /// The operator: an `OpDefNode`, `OpDeclNode` or `FormalParamNode`
    pub operator: NodeId,
    /// The arguments; `None` only for the first element of CASE's OTHER pair
    pub operands: Vec<Option<NodeId>>,
    /// `unboundedBoundSymbols` (`None` is Java's null, which the export distinguishes)
    pub unbounded: Option<Vec<NodeId>>,
    /// `boundedBoundSymbols`
    pub bounded: Option<Vec<Vec<NodeId>>>,
    /// `ranges`, one per bounded group
    pub ranges: Vec<NodeId>,
    /// `tupleOrs`, one per bounded group
    pub tuple_ors: Vec<bool>,
    /// `subExpressionOf`
    pub subexpression_of: Option<NodeId>,
}

/// `LetInNode`
#[derive(Clone, Debug)]
pub struct LetIn {
    /// `opDefs`: the LET's definitions (`OpDefNode`s and `ThmOrAssumpDefNode`s)
    pub op_defs: Vec<NodeId>,
    /// `insts`: the LET's INSTANCE statements
    pub insts: Vec<NodeId>,
    pub body: NodeId,
}

/// `Subst`: one `x <- e` of an instance
#[derive(Clone, Debug)]
pub struct Subst {
    /// The instantiated module's `OpDeclNode`
    pub op: NodeId,
    /// The expression or `OpArgNode` substituted
    pub expr: NodeId,
    /// Whether it is implicit (the instancer's symbol of the same name)
    pub implicit: bool,
}

/// `SubstInNode` and `APSubstInNode`
#[derive(Clone, Debug)]
pub struct SubstIn {
    /// Whether this is an `APSubstInNode`, the wrapper of an instantiated theorem
    pub ap: bool,
    pub substs: Vec<Subst>,
    pub body: NodeId,
    /// `instantiatingModule`
    pub instantiating: NodeId,
    /// `instantiatedModule`
    pub instantiated: NodeId,
}

/// `AtNode`
#[derive(Clone, Debug)]
pub struct At {
    /// `exceptRef`: the `$Except` application
    pub except_ref: NodeId,
    /// `exceptComponentRef`: the `$Pair` of the EXCEPT clause holding the `@`
    pub except_component_ref: NodeId,
}

/// `NumeralNode`
#[derive(Clone, Debug)]
pub struct Numeral {
    /// The value in decimal, as `IntValue` exports it
    pub value: Rc<str>,
}

/// `DecimalNode`
#[derive(Clone, Debug)]
pub struct Decimal {
    pub mantissa: Rc<str>,
    pub exponent: i32,
    pub integral_part: Rc<str>,
    pub fractional_part: Rc<str>,
}

/// `OpArgNode`
#[derive(Clone, Debug)]
pub struct OpArg {
    /// The operator symbol
    pub op: NodeId,
    pub name: Rc<str>,
    pub arity: i32,
}

/// `LabelNode`
#[derive(Clone, Debug)]
pub struct Label {
    pub name: Rc<str>,
    pub arity: i32,
    pub params: Vec<NodeId>,
    /// `isAssumeProve`
    pub is_assume_prove: bool,
    pub body: NodeId,
    pub labels: Option<BTreeMap<Rc<str>, NodeId>>,
    /// `goal`
    pub goal: Option<NodeId>,
    /// `goalClause`
    pub goal_clause: i32,
}

/// `InstanceNode`
#[derive(Clone, Debug)]
pub struct Instance {
    /// The instance's name, `None` for an unnamed INSTANCE
    pub name: Option<Rc<str>>,
    pub params: Vec<NodeId>,
    /// The instantiated `ModuleNode`
    pub module: NodeId,
    pub substs: Vec<Subst>,
    pub local: bool,
    /// `stepName`, for an INSTANCE step in a proof
    pub step_name: Option<Rc<str>>,
}

/// `AssumeNode`
#[derive(Clone, Debug)]
pub struct Assume {
    /// `assumeExpr`
    pub expr: NodeId,
    /// `def`: the `ThmOrAssumpDefNode` of a named assumption
    pub def: Option<NodeId>,
}

/// `TheoremNode`
#[derive(Clone, Debug)]
pub struct Theorem {
    /// `theoremExprOrAssumeProve`
    pub expr: NodeId,
    pub def: Option<NodeId>,
    pub suffices: bool,
    pub proof: Option<NodeId>,
}

/// `AssumeProveNode`
#[derive(Clone, Debug)]
pub struct AssumeProve {
    /// The assumptions: expressions, `NewSymbNode`s and nested `AssumeProveNode`s
    pub assumes: Vec<NodeId>,
    pub prove: NodeId,
    /// `inScopeOfDecl`
    pub in_scope_of_decl: Vec<bool>,
    /// `inProof`
    pub in_proof: bool,
    pub suffices: bool,
    /// `isBoxAssumeProve`
    pub is_box: bool,
    /// `goal`
    pub goal: Option<NodeId>,
}

/// `NewSymbNode`
#[derive(Clone, Debug)]
pub struct NewSymb {
    /// The declared `OpDeclNode`
    pub decl: NodeId,
    /// The set in `NEW x \in S`
    pub set: Option<NodeId>,
}

/// `LeafProofNode`: OBVIOUS, OMITTED or BY
#[derive(Clone, Debug)]
pub struct LeafProof {
    pub facts: Vec<NodeId>,
    pub defs: Vec<NodeId>,
    pub omitted: bool,
    /// `isOnly`
    pub only: bool,
}

/// `NonLeafProofNode`
#[derive(Clone, Debug)]
pub struct NonLeafProof {
    /// The level of the proof's steps, as the parser fixed it (the syntax node's
    /// `getProofLevel()`, which the XML export writes)
    pub proof_level: i32,
    pub steps: Vec<NodeId>,
    pub insts: Vec<NodeId>,
}

/// `DefStepNode`
#[derive(Clone, Debug)]
pub struct DefStep {
    pub defs: Vec<NodeId>,
}

/// `UseOrHideNode`
#[derive(Clone, Debug)]
pub struct UseOrHide {
    /// HIDE rather than USE
    pub hide: bool,
    pub facts: Vec<NodeId>,
    pub defs: Vec<NodeId>,
    /// `isOnly`
    pub only: bool,
}

/// `ParamAndPosition`: argument `position` of operator parameter `param`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParamAndPosition {
    pub param: NodeId,
    pub position: usize,
}

/// `ArgLevelParam`: argument `i` of operator `op` must accept parameter `param`'s level
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArgLevelParam {
    pub op: NodeId,
    pub i: usize,
    pub param: NodeId,
}

/// `LevelNode`'s fields
#[derive(Clone, Debug)]
pub struct LevelData {
    /// `levelChecked`: the iteration of the last check, 0 when never checked (SANY's
    /// `getLevel()` then throws and the XML export omits the `level` element)
    pub checked: i32,
    /// `levelCorrect`
    pub correct: bool,
    /// `level`
    pub level: i32,
    /// `levelParams`
    pub level_params: BTreeSet<NodeId>,
    /// `allParams`
    pub all_params: BTreeSet<NodeId>,
    /// `nonLeibnizParams`
    pub non_leibniz_params: BTreeSet<NodeId>,
    /// `levelConstraints` (`SetOfLevelConstraints`: `put` keeps the minimum)
    pub level_constraints: BTreeMap<NodeId, i32>,
    /// `argLevelConstraints` (`SetOfArgLevelConstraints`: `put` keeps the maximum)
    pub arg_level_constraints: BTreeMap<ParamAndPosition, i32>,
    /// `argLevelParams`
    pub arg_level_params: BTreeSet<ArgLevelParam>,
}

impl Default for LevelData {
    fn default() -> Self {
        Self {
            checked: 0,
            correct: true,
            level: levels::CONSTANT,
            level_params: BTreeSet::new(),
            all_params: BTreeSet::new(),
            non_leibniz_params: BTreeSet::new(),
            level_constraints: BTreeMap::new(),
            arg_level_constraints: BTreeMap::new(),
            arg_level_params: BTreeSet::new(),
        }
    }
}
