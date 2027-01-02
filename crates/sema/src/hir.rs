//! The resolved program every engine reads: each name of the lowered tree bound once, when the
//! spec loads, to a local slot, a state variable, a cfg value, a global operator or a built-in
//! operator, so no engine resolves a name by its text again
//!
//! The tree holds no evaluated value and no cache. A literal is a [`Literal`], a value the cfg
//! gives a constant is a [`ConstId`] into the program's constant table, which the engine that
//! runs startup fills, and each node has an [`ExprId`] that keys any side table about it. What a
//! name resolves to that no engine evaluates stays in the tree as [`ExprKind::Unsupported`] or
//! [`ExprKind::EvalError`], which fail only when evaluated, as TLC fails only on the branch it
//! takes, so an unused definition or a dead branch holding one never changes a verdict

mod builtins;
mod calls;
mod children;
mod ids;
mod ops;

pub use builtins::{BuiltinId, JavaNative};
pub use calls::{CallFacts, CallHost, LetDefinitions, Reached, reachable};
pub(crate) use children::ChildScope;
pub use ids::{ConstId, ExprId, IdSpace, LocalSlot, Name, NameTable, Names, OpId, VarId};
pub use ops::{OpDef, Ops};

use std::sync::Arc;

/// A literal the spec states
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Int(i64),
    Str(Name),
    Bool(bool),
}

/// A bound of `\E`, `\A`, `CHOOSE`, a set or function constructor: one name, or a tuple of
/// `n` names, over `set`
#[derive(Debug)]
pub struct Bind {
    pub n: u32,
    pub tuple: bool,
    pub set: Expr,
    /// Ranges over the set of the bind before it (`x, y \in S`), which TLC evaluates once
    pub shares_set: bool,
}

/// The definitions of one LET, which share a frame: definition `i` is slot `i`
#[derive(Debug)]
pub struct LetGroup {
    pub defs: Vec<LetDef>,
}

impl LetGroup {
    /// The definition each slot of the LET's frame binds, in order, where `walked` tells
    /// whether Init, Next or a temporal formula enters the LET as it is enumerated rather than
    /// evaluated ([`LetDef::evaluated_as`])
    pub fn bound(&self, walked: bool) -> impl Iterator<Item = &LetDef> {
        self.defs.iter().map(move |d| match d.evaluated_as {
            Some(of) if !walked => &self.defs[of as usize],
            Some(_) | None => d,
        })
    }
}

/// One LET definition
#[derive(Debug)]
pub struct LetDef {
    pub name: String,
    /// TLC resolves this definition to a literal when passed as an operator
    pub literal_body: bool,
    /// The arity of each parameter: 0 for a value, n for an operator of n arguments
    pub params: Vec<u32>,
    pub body: Expr,
    /// Whether a zero-argument definition's value may be kept once computed: it reads no
    /// primed variable, so it means one thing wherever its frame is
    pub memo: bool,
    /// Whether resolving this definition's body followed any cfg replacement or override
    pub uses_cfg_replace: bool,
    /// Whether this definition reaches itself, directly or through its LET group
    pub recursive: bool,
    /// How the enclosing instance binds this definition
    pub instance: warpspec_syntax::lower::InstanceRole,
    /// The definition of the group this one is a copy of, read as an ENABLED around its uses
    /// primes variables apart, where the group's frame binds the original in its place when
    /// the LET is evaluated. TLC keeps a definition without parameters in the context of a LET
    /// it evaluates, and reads one of a LET it enumerates where it is used
    pub evaluated_as: Option<u32>,
}

impl LetDef {
    /// Whether the definition's name stands for its body wherever it is read: it takes no
    /// parameters, does not reach itself and is the one definition its slot binds
    pub fn names_one_expression(&self) -> bool {
        self.params.is_empty() && !self.recursive && self.evaluated_as.is_none()
    }
}

/// `LAMBDA x, y : e`, or an operator symbol passed as an argument
#[derive(Debug)]
pub struct Lambda {
    pub params: u32,
    /// TLC resolves this lambda to a literal when passed as an operator
    pub literal_body: bool,
    pub body: Expr,
}

/// One selector of an EXCEPT path
#[derive(Debug)]
pub enum PathEl {
    Idx(Vec<Expr>),
    Field(Name),
}

/// A variable of an instantiated module that an `ENABLED` the module states primes as a
/// variable of its own, as TLC does even where the INSTANCE substitutes an expression for it
/// or makes two of its variables one
#[derive(Debug)]
pub struct FreshVar {
    /// Its slot in an ENABLED's witness, past the state's variables
    pub slot: u32,
    /// Its substitution, which it reads in any state that is no such witness
    pub sub: Expr,
}

/// The temporal forms, which only a PROPERTY or SPECIFICATION holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Temporal {
    Always,
    Eventually,
    LeadsTo,
    Wf,
    Sf,
    /// `\EE`
    Eexists,
    /// `\AA`
    Aforall,
}

/// How a reference enters its target definition in TLC
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Entry {
    /// Target body is not wrapped in a `SubstInNode` at this reference site
    Direct,
    /// Reference crosses an `INSTANCE` `SubstInNode` boundary into the target definition
    Substituted,
}

/// Resolution metadata carried on every [`ExprKind::Call`], [`ExprKind::CallLocal`], and
/// [`ExprKind::Local`] node
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Reference {
    /// Whether this reference crosses a `SubstInNode` boundary
    pub entry: Entry,
    /// Arguments that were not written at the call site: the leading ones added by lowering (such
    /// as `$use` or instance parameters), and the trailing ones that repeat an operator argument
    /// as an ENABLED reads it
    pub synthetic_args: u32,
}

impl Reference {
    /// A direct reference with no synthetic arguments
    pub const fn direct() -> Self {
        Reference {
            entry: Entry::Direct,
            synthetic_args: 0,
        }
    }

    /// Whether the reference was written with zero arguments (all arguments, if any, are
    /// synthetic)
    pub const fn is_written_nullary(self, args: usize) -> bool {
        args == self.synthetic_args as usize
    }
}

fn is_reference_kind(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Call(..) | ExprKind::CallLocal(..) | ExprKind::Local(_)
    )
}

/// A resolved expression node: its identity and what it is
#[derive(Debug)]
pub struct Expr {
    id: ExprId,
    pub kind: ExprKind,
    reference: Option<Reference>,
    /// Whether this `OpApplNode`'s original written operator spelling matches a root state
    /// variable (`opName.getVarLoc() >= 0`), so TLC's `getLevelBoundAppl` returns `Level::State`
    pub named_as_variable: bool,
    /// Whether this expression is the body of a private `LET INSTANCE` helper (`LOCAL` def,
    /// `LOCAL INSTANCE` copy, or `WITH` substitution) absent from SANY's `LetInNode.getLets()`
    pub let_private: bool,
    /// Substitute expression walked for TLC's `getLevelBound` instead of `kind`, used when a
    /// non-private `LET INSTANCE` def's runtime body was replaced by a Java override or refusal
    /// stub, or when a cfg `CONSTANT F = val` value erases call arguments at runtime
    pub level_body: Option<Box<Expr>>,
}

impl Expr {
    /// A new non-reference node, with an id no other node has
    ///
    /// # Panics
    ///
    /// Panics if `kind` is [`ExprKind::Call`], [`ExprKind::CallLocal`], or [`ExprKind::Local`];
    /// construct those with [`Expr::with_reference`]
    pub fn new(kind: ExprKind) -> Self {
        assert!(
            !is_reference_kind(&kind),
            "reference ExprKind must be constructed with Expr::with_reference"
        );
        Expr {
            id: ExprId::fresh(),
            kind,
            reference: None,
            named_as_variable: false,
            let_private: false,
            level_body: None,
        }
    }

    /// A new reference node ([`ExprKind::Call`], [`ExprKind::CallLocal`], or [`ExprKind::Local`])
    /// carrying its resolved [`Reference`] metadata
    ///
    /// # Panics
    ///
    /// Panics if `kind` is not a reference variant
    pub fn with_reference(kind: ExprKind, reference: Reference) -> Self {
        assert!(
            is_reference_kind(&kind),
            "Expr::with_reference only accepts Call, CallLocal, or Local"
        );
        Expr {
            id: ExprId::fresh(),
            kind,
            reference: Some(reference),
            named_as_variable: false,
            let_private: false,
            level_body: None,
        }
    }

    /// The [`Reference`] metadata on a `Call`, `CallLocal`, or `Local` node, or `None` for
    /// other nodes
    pub fn reference(&self) -> Option<Reference> {
        self.reference
    }

    /// The node's identity
    pub fn id(&self) -> ExprId {
        self.id
    }

    /// A node that fails, where evaluated, with an evaluation the engines do not perform
    pub fn unsupported(why: impl Into<String>) -> Self {
        Expr::new(ExprKind::Unsupported(Arc::from(why.into())))
    }

    /// A Boolean literal
    pub fn bool(b: bool) -> Self {
        Expr::new(ExprKind::Lit(Literal::Bool(b)))
    }

    /// Whether this expression is a bare numeral or string literal (`NumeralNode`/`StringNode`
    /// in SANY, which `SpecProcessor.processConstantDefns` leaves unfolded as an `OpDefNode`)
    pub fn is_bare_literal(&self) -> bool {
        matches!(self.kind, ExprKind::Lit(Literal::Int(_) | Literal::Str(_)))
    }

    /// The node boxed
    pub fn boxed(kind: ExprKind) -> Box<Self> {
        Box::new(Expr::new(kind))
    }

    /// Calls `f` on each direct subexpression
    pub fn each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        self.kind.each_child(f)
    }

    /// Calls `f` on each direct subexpression mutably; the body of a LAMBDA another node
    /// shares is left as it is
    pub fn each_child_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        self.kind.each_child_mut(f)
    }
}

/// What a resolved expression is
#[derive(Debug)]
pub enum ExprKind {
    Lit(Literal),
    /// The value the cfg gives a constant
    Const(ConstId),
    /// A construct TLC always stops on with an evaluation error (such as an unbounded CHOOSE
    /// or quantifier), which TLC catches and ignores if it only appears in an unused startup
    /// definition
    EvalError(Arc<str>),
    /// A construct no engine evaluates, with why
    Unsupported(Arc<str>),
    Local(LocalSlot),
    /// `L :: e`, kept so `processConfigProps` and the liveness translator see TLC's
    /// `LabelNode`
    Label(Box<Expr>),
    /// An unprimed state variable
    Var(VarId),
    /// `x'` for a state variable `x`
    Primed(VarId),
    /// `e'` for any other `e`: `e` evaluated in the next state
    Prime(Box<Expr>),
    /// A variable of an instantiated module that an enclosing `ENABLED` primes apart: its
    /// slot where the state read is that ENABLED's witness, else its substitution
    Fresh(Box<FreshVar>),
    /// A global operator applied
    Call(OpId, Vec<Expr>),
    /// A LET operator, an operator parameter or a LAMBDA applied
    CallLocal(LocalSlot, Vec<Expr>),
    /// A LAMBDA passed as an argument
    Lambda(Arc<Lambda>),
    /// A global operator passed as an argument
    OpRef(OpId),
    Builtin(BuiltinId, Vec<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Not(Box<Expr>),
    Implies(Box<Expr>, Box<Expr>),
    Equiv(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    Neq(Box<Expr>, Box<Expr>),
    In(Box<Expr>, Box<Expr>),
    NotIn(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Case(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Let(Box<LetGroup>, Box<Expr>),
    /// `\A` (true) or `\E` (false); each bound opens one frame, outermost first
    Quant(bool, Vec<Bind>, Box<Expr>),
    Choose(Box<Bind>, Box<Expr>),
    SetEnum(Vec<Expr>),
    SetFilter(Box<Bind>, Box<Expr>),
    SetMap(Box<Expr>, Vec<Bind>),
    FuncCons(Vec<Bind>, Box<Expr>),
    FuncSet(Box<Expr>, Box<Expr>),
    Record(Vec<(Name, Expr)>),
    RecordSet(Vec<(Name, Expr)>),
    /// `[f EXCEPT !path = e, ...]`: each `e` is in a frame of one slot, `@`
    Except(Box<Expr>, Vec<(Vec<PathEl>, Expr)>),
    App(Box<Expr>, Vec<Expr>),
    Field(Box<Expr>, Name),
    Tuple(Vec<Expr>),
    Product(Vec<Expr>),
    Unchanged(Box<Expr>),
    /// `[A]_v`
    SquareAct(Box<Expr>, Box<Expr>),
    /// `<<A>>_v`
    AngleAct(Box<Expr>, Box<Expr>),
    /// `A \cdot B`
    Compose(Box<Expr>, Box<Expr>),
    Enabled(Box<Expr>),
    /// A WF or SF is read through [`Expr::fair`], which tells what its operands are
    Temporal(Temporal, Vec<Expr>),
}

/// The `v` and `A` of `WF_v(A)` or `SF_v(A)`, as one of its two parts reads them
#[derive(Clone, Copy, Debug)]
pub struct FairOperands<'e> {
    pub sub: &'e Expr,
    pub act: &'e Expr,
}

/// `WF_v(A)` or `SF_v(A)`
#[derive(Clone, Copy, Debug)]
pub struct Fair<'e> {
    pub strong: bool,
    /// As its `ENABLED <<A>>_v` reads them
    pub enabled: FairOperands<'e>,
    /// As a step `<<A>>_v` of the behavior does, outside that ENABLED
    pub step: FairOperands<'e>,
}

impl Expr {
    /// The WF or SF this is. Its operands are written once where both parts read them alike,
    /// and again for the step where an ENABLED primes an instance's variables apart
    pub fn fair(&self) -> Option<Fair<'_>> {
        let ExprKind::Temporal(kind @ (Temporal::Wf | Temporal::Sf), xs) = &self.kind else {
            return None;
        };
        let (enabled, step) = match xs.as_slice() {
            [sub, act] => (FairOperands { sub, act }, FairOperands { sub, act }),
            [sub, act, step_sub, step_act] => (
                FairOperands { sub, act },
                FairOperands {
                    sub: step_sub,
                    act: step_act,
                },
            ),
            _ => return None,
        };
        Some(Fair {
            strong: *kind == Temporal::Sf,
            enabled,
            step,
        })
    }
}

#[cfg(test)]
mod tests;
