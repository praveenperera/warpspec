//! The lowered tree: expressions, definitions, instances, declarations and the module they form

use super::name::{Intrinsic, Name, Site};
use crate::diag::Range;
use std::collections::HashMap;
use std::sync::Arc;

/// A lowered expression
#[derive(Clone, Debug, PartialEq)]
pub enum Ast {
    /// A natural number
    Num(i64),
    /// A string literal's value
    Str(String),
    /// `TRUE` or `FALSE`
    Bool(bool),
    /// A name with no arguments, possibly qualified (`I!Op`)
    Ident(Name),
    /// A name applied to arguments, possibly qualified (`I!Op(a)`)
    Apply(Name, Vec<Ast>),
    /// A semantic operation with its operands
    Intrinsic(Intrinsic, Vec<Ast>),
    /// `@` in an EXCEPT
    At,
    /// `L :: e`, preserved so `SpecProcessor.processConfigProps` does not hoist labeled `[]P`
    /// into an invariant or split labeled conjunctions
    Label(Box<Ast>),
    /// `e'`
    Prime(Box<Ast>),
    /// `UNCHANGED e`
    Unchanged(Box<Ast>),
    /// `~e`
    Not(Box<Ast>),
    /// `-e`
    Neg(Box<Ast>),
    /// A conjunction, bulleted or infix
    And(Vec<Ast>),
    /// A disjunction, bulleted or infix
    Or(Vec<Ast>),
    /// Any other infix operator, in the spelling [`spelling`] gives it
    Bin(&'static str, Box<Ast>, Box<Ast>),
    /// `A \X B \X C`, kept n-ary
    Product(Vec<Ast>),
    /// `SUBSET`, `UNION` or `DOMAIN`
    Prefix(&'static str, Box<Ast>),
    /// `IF c THEN a ELSE b`
    If(Box<Ast>, Box<Ast>, Box<Ast>),
    /// `CASE p -> a [] ... [] OTHER -> o`
    Case(Vec<(Ast, Ast)>, Option<Box<Ast>>),
    /// `LET defs IN e`
    Let(Vec<Arc<Def>>, Box<Ast>),
    /// `LET I(p) == INSTANCE M WITH ... IN e`, expanded into a local [`Ast::Let`] when `M` loads
    LetInstance(Box<Instance>, Box<Ast>),
    /// `\A` (true) or `\E` (false) over the bounds
    Quant(bool, Vec<Bound>, Box<Ast>),
    /// `CHOOSE x \in S : P`
    Choose(Box<Bound>, Box<Ast>),
    /// `{a, b}`
    SetEnum(Vec<Ast>),
    /// `{x \in S : P}`
    SetFilter(Box<Bound>, Box<Ast>),
    /// `{e : x \in S}`
    SetMap(Box<Ast>, Vec<Bound>),
    /// `[x \in S |-> e]`
    FuncCons(Vec<Bound>, Box<Ast>),
    /// `[S -> T]`
    FuncSet(Box<Ast>, Box<Ast>),
    /// `[a |-> e, ...]`
    Record(Vec<(String, Ast)>),
    /// `[a : S, ...]`
    RecordSet(Vec<(String, Ast)>),
    /// `[f EXCEPT !path = e, ...]`
    Except(Box<Ast>, Vec<(Vec<PathEl>, Ast)>),
    /// `f[a, b]`
    App(Box<Ast>, Vec<Ast>),
    /// `r.f`
    Field(Box<Ast>, String),
    /// `<<a, b>>`
    Tuple(Vec<Ast>),
    /// `LAMBDA x, y : e`
    Lambda(Vec<String>, Box<Ast>),
    /// `[A]_v`
    BoxAction(Box<Ast>, Box<Ast>),
    /// The temporal and fairness forms: `[]` and `<>` (one operand), `~>` (two), `ENABLED`
    /// (one), `WF` and `SF` (the subscript, then the action), `<<>>_` (the action, then the
    /// subscript), `\AA` and `\EE` (one [`Ast::Lambda`] binding the quantified names), with
    /// the node's own site
    Temporal(&'static str, Vec<Ast>, Site),
}

/// One selector of an EXCEPT path
#[derive(Clone, Debug, PartialEq)]
pub enum PathEl {
    /// `[a, b]`
    Idx(Vec<Ast>),
    /// `.f`
    Field(String),
}

/// `x \in S` or `<<x, y>> \in S`
#[derive(Clone, Debug, PartialEq)]
pub struct Bound {
    /// The bound name, or the names of the tuple
    pub names: Vec<String>,
    /// Whether the names are a tuple `<<x, y>>`
    pub tuple: bool,
    /// The set they range over
    pub set: Ast,
    /// Whether this name ranges over the set of the bound before it, written once for both as
    /// `x, y \in S`. TLC evaluates such a set once for all its names, which a set that draws
    /// at random (`RandomSubset`) or has effects tells apart from evaluating it per name
    pub shares_set: bool,
}

/// The role of a definition in an instance expansion
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InstanceRole {
    /// A regular definition whose body TLC can split into actions
    #[default]
    Plain,
    /// A WITH expression evaluated for each use of the instance
    Substitution,
    /// A definition wrapped in a SubstInNode, which TLC treats as one action
    SubstitutedCopy,
    /// A private helper of a Java override, independent of configuration replacements
    BuiltinCopy,
    /// A private LET INSTANCE helper (`LOCAL` def or `LOCAL INSTANCE` copy) without enclosing
    /// substitutions; excluded from SANY's `LetInNode.getLets()`
    LetPrivate,
    /// A private LET INSTANCE helper wrapped in a `SubstInNode`; excluded from SANY's
    /// `LetInNode.getLets()` while retaining [`Self::SubstitutedCopy`] semantics
    LetPrivateSubstituted,
    /// An exported LET INSTANCE def pruned from runtime evaluation because it is unreachable
    /// from the `LET` body, retained solely for TLC's `getLevelBound` walk
    LetLevelOnly,
    /// A private LET INSTANCE helper pruned from runtime evaluation, retained solely for
    /// unfolding from a [`Self::LetLevelOnly`] def during TLC's `getLevelBound` walk
    LetPrivateLevelOnly,
}

impl InstanceRole {
    /// Whether TLC wraps this definition's body in a `SubstInNode`
    pub fn is_wrapped(self) -> bool {
        matches!(self, Self::SubstitutedCopy | Self::LetPrivateSubstituted)
    }
}

/// An operator definition
#[derive(Debug)]
pub struct Def {
    /// The defined name, or an operator symbol in [`spelling`]'s spelling
    pub name: String,
    /// The parameters, in order
    pub params: Vec<String>,
    /// Per parameter: 0, or the arity of an operator parameter (`op(_, _)` is 2)
    pub op_arity: Vec<usize>,
    /// The right-hand side
    pub body: Ast,
    /// Whether this definition had a matching `RECURSIVE` declaration (`OpDefNode.getInRecursive`)
    pub in_recursive: bool,
    /// What an INSTANCE copied it from, where one made it. It stays with the definition as its
    /// name and body are rewritten: a module can hold several definitions of one name
    pub origin: Option<Arc<CopyOrigin>>,
    /// Instance provenance, retained when names or bodies are rewritten
    pub instance: InstanceRole,
}

/// What the copy of a definition an INSTANCE made stands for
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CopyOrigin {
    /// The module that wrote the definition, which a cfg override scoped `<-[M]` names
    pub module: String,
    /// Its name there
    pub name: String,
    /// The module whose bare INSTANCE made the copy a declaration of its own, directly or
    /// through a named instance of a module holding it, which a cfg override scoped `<-[M]` to
    /// that module reaches
    pub copied_by: Option<String>,
    /// The modules whose bare INSTANCE with substitutions wrapped its body in a body of its
    /// own, innermost first, which a cfg override scoped `<-[M]` to such a module sets apart
    /// from the body it wraps. A bare INSTANCE without substitutions shares the body it copies
    pub wrapped_by: Vec<String>,
    /// Whether a named INSTANCE (`I == INSTANCE M`) made it, `I!Op`, a declaration of its own:
    /// a cfg override scoped `<-[M]` replaces the body it shares with M's `Op`, and so reaches
    /// it, while an unscoped one, set on the root's declaration, does not
    pub named: bool,
    /// Each name its body reads that stands for the declaration of the module that wrote the
    /// body, not for the copy of it the INSTANCE made: SANY points a copied body at the
    /// declarations its own module sees, so a cfg override set on the root's declaration
    /// reaches `I!F`'s reference to `G` exactly when that declaration is the one `F` was
    /// written against
    pub reads: Vec<InternalRef>,
}

impl CopyOrigin {
    /// A copy of what `module` wrote as `name`, before any INSTANCE sets it apart
    pub fn of(module: impl Into<String>, name: impl Into<String>) -> Self {
        Self {
            module: module.into(),
            name: name.into(),
            copied_by: None,
            wrapped_by: Vec::new(),
            named: false,
            reads: Vec::new(),
        }
    }

    /// The declaration the name `n` of the copy's body stands for, where its module wrote one
    pub fn read(&self, n: &str) -> Option<&InternalRef> {
        self.reads.iter().find(|r| r.names == n)
    }
}

impl Def {
    /// Whether TLC wraps this definition's body in a `SubstInNode`
    pub fn is_wrapped(&self) -> bool {
        self.instance.is_wrapped()
    }

    /// The same definition with the body `body`
    pub fn with_body(&self, body: Ast) -> Self {
        Self {
            name: self.name.clone(),
            params: self.params.clone(),
            op_arity: self.op_arity.clone(),
            body,
            in_recursive: self.in_recursive,
            origin: self.origin.clone(),
            instance: self.instance,
        }
    }

    /// The same definition, as an INSTANCE's copy that stands for `origin`
    pub fn copied_from(&self, origin: CopyOrigin) -> Self {
        Self {
            origin: Some(Arc::new(origin)),
            ..self.with_body(self.body.clone())
        }
    }
}

// Compare definitions by signature and body, excluding `origin` provenance metadata so a module
// brought in by both `EXTENDS M` (`origin: None`) and `INSTANCE M` (`origin: Some(...)`) keeps
// its definitions equal rather than ambiguous
impl PartialEq for Def {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.params == other.params
            && self.op_arity == other.op_arity
            && self.body == other.body
            && self.in_recursive == other.in_recursive
    }
}

/// `I(p) == INSTANCE M WITH x <- e, ...`, or a bare `INSTANCE M` (`name` empty)
#[derive(Clone, Debug, PartialEq)]
pub struct Instance {
    /// The instance's name, empty for a bare INSTANCE
    pub name: String,
    /// The parameters of a parameterized instance `I(p) == INSTANCE M`, in order as (name, operator arity), with zero for values
    pub params: Vec<(String, usize)>,
    /// The instantiated module
    pub module: String,
    /// The explicit substitutions `x <- e`, in order
    pub subs: Vec<(String, Ast)>,
    /// Whether it is LOCAL
    pub local: bool,
}

/// A module-level declaration, in source order, as SANY adds it to the module's symbol table
#[derive(Clone, Debug, PartialEq)]
pub enum Decl {
    /// A constant, variable, definition or RECURSIVE declaration
    Sym {
        /// The declared name
        name: String,
        /// Whether it is LOCAL
        local: bool,
        /// Whether it is a VARIABLE
        var: bool,
    },
    /// `name == INSTANCE module`, the name empty for a bare INSTANCE
    Instance {
        /// The instance's name
        name: String,
        /// The instantiated module
        module: String,
        /// Whether it is LOCAL
        local: bool,
    },
}

/// An ASSUME, ASSUMPTION, or AXIOM of a module
#[derive(Clone, Debug, PartialEq)]
pub struct Assume {
    /// The name of a named assumption, `ASSUME A == e`, which also names `e` as a definition
    /// that TLC never computes as an operator's
    pub name: Option<String>,
    /// What is assumed
    pub expr: Ast,
    /// Whether this statement was written with `AXIOM`, which TLC does not check in
    /// `Tool.checkAssumptions()` (`SpecProcessor.getAssumptionIsAxiom()`)
    pub is_axiom: bool,
    /// Where the assumed expression is, which TLC names a false assumption by
    pub range: Range,
}

/// A lowered module
#[derive(Clone, Debug, Default)]
pub struct Module {
    /// The module's name
    pub name: String,
    /// The modules named by EXTENDS, in order
    pub extends: Vec<String>,
    /// The declared constants, in order
    pub constants: Vec<String>,
    /// The arity of each constant declared with arguments, `F(_, _)` or `_ ++ _`; any other
    /// constant takes none
    pub constant_arity: HashMap<String, usize>,
    /// The declared variables, in order
    pub variables: Vec<String>,
    /// The definitions, in order; a recursive function definition is two (see [`lower`])
    pub defs: Vec<Arc<Def>>,
    /// Source positions of appended INSTANCE copies, indexed by definition
    pub instance_order: Vec<Option<(usize, usize)>>,
    /// A parameter-free instance whose independent startup pass can draw before this module
    pub independent_draws: bool,
    /// The ASSUMEs, in order
    pub assumes: Vec<Assume>,
    /// Where the right-hand side of each operator definition written in this module is, by
    /// name, which TLC names a POSTCONDITION and an action of a counterexample by
    pub body_ranges: HashMap<String, Range>,
    /// Module-level INSTANCEs in source order. Local instances stay in their LET
    pub instances: Vec<Instance>,
    /// Number of lowered definitions before each module-level INSTANCE, so a lexical
    /// expansion can bind its imports where the module declared them
    pub instance_offsets: Vec<usize>,
    /// The declarations in source order
    pub decls: Vec<Decl>,
    /// The modules nested in this one, in order, each lowered on its own
    pub inner: Vec<Module>,
}

/// A name an INSTANCE copy's body reads, and the declaration it stands for ([`CopyOrigin::reads`])
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InternalRef {
    /// The name the body reads, the copy of the declaration in this module
    pub names: String,
    /// The module that wrote the declaration the name stands for
    pub module: String,
    /// The declaration's name there
    pub name: String,
    /// The module whose bare INSTANCE holds the declaration as a copy of its own, where the
    /// body's module saw it as one
    pub copied_by: Option<String>,
}
