//! The program's global operators

use super::Expr;
use super::ids::OpId;
use crate::evaluation::Startup;
use std::ops::Index;

/// A global operator: a definition of the spec or of a module it loads, or a cfg override
#[derive(Debug)]
pub struct OpDef {
    pub name: String,
    /// TLC resolves this definition to a literal when passed as an operator
    pub literal_body: bool,
    /// How many operands the outer operator of the body has as written, whatever a cfg value
    /// leaves of the resolved expression, or none where the body is no operator application
    /// ([`crate::resolve::written_operands`]). TLC sizes a SYMMETRY by them
    pub written_operands: Option<usize>,
    /// The arity of each parameter, 0 for a value
    pub params: Vec<u32>,
    pub body: Expr,
    /// Whether the body reads no variable, primed or not, at any depth
    pub constant: bool,
    /// What TLC retains after computing the definition at startup
    pub startup: Startup,
    /// Whether TLC computes the definition at startup although it reads a state: TLC bounds its
    /// level as constant, as it reads an operator argument that reads a variable as a constant.
    /// Only there can the body give another answer at a use than at startup, so a use must know
    /// what startup kept before it reads the body
    pub startup_reads_state: bool,
    /// The least level of its body (0 constant, 1 state, 2 action, 3 temporal), including
    /// unexpanded instances
    pub least_level: u8,
    /// For each parameter, whether evaluating the body reads it at most once
    pub read_once: Vec<bool>,
    /// Whether resolving this operator's body followed any cfg `CONSTANT X <- Y` replacement
    pub uses_cfg_replace: bool,
    /// Whether this operator reaches itself, directly or mutually, through global definitions
    pub recursive: bool,
    /// Whether this operator was written in a bundled standard or library module
    pub library: bool,
    /// Whether TLC computes this operator in Java, so that its lookup finds a method rather than
    /// a definition `processConfigProps` could unfold
    pub java: bool,
    /// Whether this definition is a recursive function, including parameterized instances,
    /// which TLC represents as a lazy `FcnLambdaValue` (`OPCODE_rfs`) and never builds eagerly
    /// at startup
    pub rec_fn: bool,
    /// For a recursive function's application helper (`f!app`), the operator `f`, whose
    /// domain the helper shares rather than evaluating the domain on every recursive call
    pub rec_dom_owner: Option<OpId>,
}

/// The global operators of a program, indexed by [`OpId`]
#[derive(Debug, Default)]
pub struct Ops(Vec<OpDef>);

impl Ops {
    /// A table of `ops`, operator `i` at [`OpId::from_index`]`(i)`
    pub fn new(ops: Vec<OpDef>) -> Self {
        Ops(ops)
    }

    /// The operator `id`, none past the table's end
    pub fn get(&self, id: OpId) -> Option<&OpDef> {
        self.0.get(id.index())
    }

    /// The operator `id`, to change while the program is built
    pub fn get_mut(&mut self, id: OpId) -> Option<&mut OpDef> {
        self.0.get_mut(id.index())
    }

    /// Every operator, in table order
    pub fn as_slice(&self) -> &[OpDef] {
        &self.0
    }

    /// The number of operators
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there is no operator
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Each operator with its id, in table order
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (OpId, &OpDef)> {
        self.0
            .iter()
            .enumerate()
            .map(|(i, op)| (OpId::from_index(i), op))
    }

    /// Each operator with its id, to change while the program is built
    pub fn iter_mut(&mut self) -> impl ExactSizeIterator<Item = (OpId, &mut OpDef)> {
        self.0
            .iter_mut()
            .enumerate()
            .map(|(i, op)| (OpId::from_index(i), op))
    }

    /// The operators in table order
    pub fn defs(&self) -> &[OpDef] {
        &self.0
    }

    /// Adds `op`, returning its id
    pub fn push(&mut self, op: OpDef) -> OpId {
        let id = OpId::from_index(self.0.len());
        self.0.push(op);
        id
    }
}

impl Index<OpId> for Ops {
    type Output = OpDef;

    fn index(&self, id: OpId) -> &OpDef {
        &self.0[id.index()]
    }
}

impl std::ops::IndexMut<OpId> for Ops {
    fn index_mut(&mut self, id: OpId) -> &mut OpDef {
        &mut self.0[id.index()]
    }
}
