//! The desugared expression tree the model generator evaluates, lowered from the syntax tree
//!
//! [`ast`] keeps every construct SANY's parser distinguishes, with ranges. The
//! generator wants less: one node per evaluation rule, names as strings it resolves itself,
//! and operator symbols in one spelling. [`lower`] turns a parsed [`ast::Module`] into that
//! form, the shape of the tree `tla-mc` 0.2.2's parser built, so the generator can move off
//! `tla-mc` without rewriting its evaluator:
//!
//! - parentheses and labels disappear; bulleted and infix `/\` and `\/` become [`Ast::And`]
//!   and [`Ast::Or`], a bulleted list one node with every item and an infix chain nested
//!   to the left with two items per node, as SANY builds it
//! - a bound `x, y \in S` becomes one [`Bound`] per name, each with its own copy of `S`
//! - operator symbols take one spelling ([`spelling`]): `#` for `/=` and `≠`, `<=` for
//!   `=<` and `\leq`, `>=` for `\geq`, `<=>` for `\equiv`, `\cup`, `\cap` and `\X` for their
//!   synonyms; any other symbol keeps SANY's canonical spelling, such as `\cdot` or `|`
//! - `-e` is [`Ast::Neg`], `~e` is [`Ast::Not`], `e'` is [`Ast::Prime`], `UNCHANGED e` is
//!   [`Ast::Unchanged`], `SUBSET`, `UNION` and `DOMAIN` are [`Ast::Prefix`]
//! - [`Ast::Bin`] and [`Ast::Neg`] are TLA+'s and the standard modules' operators; applying a
//!   symbol the module binds itself (a definition, a constant, an operator parameter or a LET
//!   definition, here or in a module enclosing it) is [`Ast::Apply`] of the symbol, as
//!   [`resolve_symbols`] describes, and a postfix operator is always [`Ast::Apply`]
//! - temporal forms are [`Ast::Temporal`]: `[]` and `<>` with one operand, `~>` with two,
//!   `ENABLED` with one, `WF` and `SF` with the subscript then the action, `<<>>_` with the
//!   action then the subscript, and `\AA` and `\EE` with one [`Ast::Lambda`] binding their
//!   names; `[A]_v` is [`Ast::BoxAction`]
//! - a qualified name `I!J!Op` is one name with its parts joined by `!`, and the arguments of
//!   every part are passed in order, so `P(a)!Op(b)` is `Apply("P!Op", [a, b])`; a
//!   subexpression selector such as `Q!(2)`, `Lbl!lab` or `D!2` is the same with `!(args)`
//!   spelled `@`, an application of the selection's definition (see [`lower_selecting`])
//! - an operator symbol passed as an argument, as in `F(+, S)`, is a [`Ast::Lambda`] over the
//!   parameters `$l` and `$r` (or `$l` alone for a prefix or postfix operator)
//! - a function definition `f[x \in S] == e` is the pair of definitions `f!app($arg)` and
//!   `f` described at [`lower`], so it can be applied one argument at a time
//! - `CHOOSE x : P` and the unbounded quantifiers range over the set [`UNBOUNDED`]; a decimal
//!   literal is an application of [`DECIMAL`] to its text; both are names no spec can write,
//!   so a model that evaluates them fails there rather than the whole module failing to lower
//!
//! The lowered tree is untyped on purpose: it keeps tla-mc's shape so the generator's
//! evaluator moves over unchanged. Name resolution, arity and level checking are
//! [`check_file`](crate::check_file)'s; run it first and lower only an accepted spec

mod from_ast;
mod instance;
pub mod pinst;
mod rename;
mod symbols;

use std::borrow::Borrow;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::ast;
use crate::diag::{Diagnostic, Range};

pub use from_ast::{
    AstStep, Selections, Step, ast_path, body_location, canonical_name, expr_range, locate,
    selection_name, spelling,
};
pub use instance::{
    Expanded, alpha_rename_let_instance_shadows, alpha_rename_let_instance_shadows_ast,
    constant_arity, declared_params, expand, free_external_names, operator_substitute,
    passed_operator, strip_hygiene_suffix,
};
pub use rename::rename;
pub use symbols::{resolve_def_symbols, resolve_symbols};

/// The set an unbounded `CHOOSE x : P`, `\A x : P` or `\E x : P` ranges over; no TLA+ name
/// holds a `$`, so a spec cannot define it
pub const UNBOUNDED: &str = "$unbounded";

/// The operator a decimal literal `1.5` applies to its text `"1.5"`
pub const DECIMAL: &str = "$decimal";

/// The parameter of the operator `f!app` a recursive function definition becomes
pub const FUNCTION_ARG: &str = "$arg";

/// The suffix of the operator a recursive function definition `f[x \in S] == e` becomes:
/// `f!app`
pub const FUNCTION_APP: &str = "!app";

/// The suffix of the definition a named theorem's statement becomes: `THEOREM T == e` is the
/// definition `T!:` of `e`
pub const THEOREM_STATEMENT: &str = "!:";

/// A lowered name as the instance path that qualifies it and the operator it names: `I!J!Op`
/// is the path `I`, `J` and the operator `Op`. An instance name is an identifier, so a path
/// segment is the identifier before a `!` and the operator is what remains, an operator
/// symbol holding `!` included: `I!!!` is `!!` through `I`, and `!!` is unqualified
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QualifiedName<'a> {
    name: &'a str,
    terminal: usize,
}

impl<'a> QualifiedName<'a> {
    /// The path and operator of `name`
    pub fn parse(name: &'a str) -> Self {
        let mut terminal = 0;
        loop {
            let rest = &name[terminal..];
            let ident = rest
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            match rest[ident..].strip_prefix('!') {
                Some(after) if ident > 0 && !after.is_empty() => terminal += ident + 1,
                _ => break,
            }
        }
        QualifiedName { name, terminal }
    }

    /// The operator it names
    pub fn terminal(&self) -> &'a str {
        &self.name[self.terminal..]
    }

    /// The instance names that qualify it, outermost first
    pub fn path(&self) -> impl Iterator<Item = &'a str> + use<'a> {
        let prefix = &self.name[..self.terminal];
        prefix.split_terminator('!')
    }

    /// Whether an instance path qualifies it
    pub fn is_qualified(&self) -> bool {
        self.terminal > 0
    }

    /// The same path naming the operator `terminal`
    pub fn with_terminal(&self, terminal: &str) -> String {
        format!("{}{terminal}", &self.name[..self.terminal])
    }
}

/// A call introduced by semantic lowering, outside the user name space
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// Invoke a string override with a source fallback
    StringCallback,
    /// Evaluate the Java bag contract before the source body
    BagMethod,
    /// Evaluate a bundled Java override
    JavaOverride,
    /// Convert a bag multiplicity
    BagCount,
    /// Check operands before running a bag operation
    CheckBags,
    /// Check sequence arguments before a fold
    CheckFold,
    /// Reject a modified module with Java overrides
    ModifiedJava,
    /// Reject an inaccessible native operator
    QualifiedNative,
    /// Reject a configuration override inside a local instance
    LetCfgOverride,
}

/// Which occurrence of a name, or which ENABLED, WF or SF, a node of the lowered trees is.
/// It is given once, when the node is made, and every clone keeps it, so what a pass
/// records for the occurrence holds for a copy of the tree too; a node made anew, such as
/// a name an expansion renames, gets its own
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SiteId(u64);

impl SiteId {
    /// A site no other node made so far has
    pub fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        SiteId(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// The site an [`Ast::Temporal`] node carries, which structural equality of trees ignores
/// as it ignores a [`Name`]'s
#[derive(Clone, Copy, Debug)]
pub struct Site(SiteId);

impl Site {
    /// A site no other node made so far has
    pub fn fresh() -> Self {
        Site(SiteId::fresh())
    }

    /// Which node this is
    pub fn id(self) -> SiteId {
        self.0
    }
}

impl PartialEq for Site {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

/// How a [`Name`]'s current text relates to what TLA+ source wrote
#[derive(Clone)]
enum Spelling {
    /// Original source text matches `Name::text`
    Own,
    /// Rewritten from this original source spelling
    Written(Box<str>),
    /// Compiler-synthesized identifier with no source spelling
    Synthetic,
}

/// Whether a [`Name`] occurrence was written outside an `INSTANCE` expansion or copied inside
/// one to name a definition of the instantiated module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// Written outside an `INSTANCE` expansion, or targeting an already-wrapped definition
    Written,
    /// Copied inside an `INSTANCE` expansion naming an unwrapped definition of that module
    Internal,
}

/// A name as one occurrence of the lowered trees writes it: its text, which equality,
/// ordering and hashing read, and the [`SiteId`] of the occurrence, which they ignore
#[derive(Clone)]
pub struct Name {
    text: String,
    site: SiteId,
    spelling: Spelling,
    origin: Origin,
    synthetic_args: u32,
}

impl Name {
    /// A new occurrence of the name `text`, written outside any `INSTANCE` expansion
    pub fn new(text: impl Into<String>) -> Self {
        Name {
            text: text.into(),
            site: SiteId::fresh(),
            spelling: Spelling::Own,
            origin: Origin::Written,
            synthetic_args: 0,
        }
    }

    /// A compiler-synthesized identifier with no original TLA+ source spelling
    pub fn synthetic(text: impl Into<String>, origin: Origin) -> Self {
        Name {
            text: text.into(),
            site: SiteId::fresh(),
            spelling: Spelling::Synthetic,
            origin,
            synthetic_args: 0,
        }
    }

    /// This occurrence marked as compiler-synthesized while keeping its text, [`SiteId`],
    /// [`Origin`], and synthetic argument count
    pub fn as_synthetic(&self) -> Self {
        Name {
            text: self.text.clone(),
            site: self.site,
            spelling: Spelling::Synthetic,
            origin: self.origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// Which occurrence this is
    pub fn site(&self) -> SiteId {
        self.site
    }

    /// Whether this occurrence was written outside or copied inside an `INSTANCE` expansion
    pub fn origin(&self) -> Origin {
        self.origin
    }

    /// This occurrence with its [`Origin`] set to `origin`
    pub fn with_origin(&self, origin: Origin) -> Self {
        Name {
            text: self.text.clone(),
            site: self.site,
            spelling: self.spelling.clone(),
            origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// Number of leading compiler-added arguments (such as `$use` or instance parameters)
    pub fn synthetic_args(&self) -> u32 {
        self.synthetic_args
    }

    /// This occurrence with `count` additional leading synthetic arguments
    pub fn add_synthetic_args(&self, count: u32) -> Self {
        Name {
            text: self.text.clone(),
            site: self.site,
            spelling: self.spelling.clone(),
            origin: self.origin,
            synthetic_args: self
                .synthetic_args
                .checked_add(count)
                .expect("synthetic argument count overflow"),
        }
    }

    /// The name's text
    pub fn as_str(&self) -> &str {
        &self.text
    }

    /// The name's original written spelling before rewrites, or `None` if compiler-synthesized
    pub fn written(&self) -> Option<&str> {
        match &self.spelling {
            Spelling::Own => Some(&self.text),
            Spelling::Written(w) => Some(w),
            Spelling::Synthetic => None,
        }
    }

    fn rewritten_spelling(&self, new_text: &str) -> Spelling {
        match &self.spelling {
            Spelling::Own if new_text == self.text => Spelling::Own,
            Spelling::Own => Spelling::Written(Box::from(self.text.as_str())),
            Spelling::Written(w) => Spelling::Written(w.clone()),
            Spelling::Synthetic => Spelling::Synthetic,
        }
    }

    /// This occurrence rewritten to `text`, keeping its [`SiteId`], original written spelling,
    /// [`Origin`], and synthetic argument count
    pub fn renamed(&self, text: impl Into<String>) -> Self {
        let text = text.into();
        let spelling = self.rewritten_spelling(&text);
        Name {
            text,
            site: self.site,
            spelling,
            origin: self.origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// A fresh occurrence copying this one with text `text`, preserving its original written
    /// spelling, [`Origin`], and synthetic argument count
    pub fn copied_as(&self, text: impl Into<String>) -> Self {
        self.copied_as_origin(text, self.origin)
    }

    /// A fresh occurrence copying this one with text `text` and [`Origin`] `origin`
    pub(crate) fn copied_as_origin(&self, text: impl Into<String>, origin: Origin) -> Self {
        let text = text.into();
        let spelling = self.rewritten_spelling(&text);
        Name {
            text,
            site: SiteId::fresh(),
            spelling,
            origin,
            synthetic_args: self.synthetic_args,
        }
    }

    /// A fresh occurrence of `text` whose original written spelling was `written`
    pub fn with_written(text: impl Into<String>, written: impl Into<Box<str>>) -> Self {
        let text = text.into();
        let written = written.into();
        let spelling = if *written == *text {
            Spelling::Own
        } else {
            Spelling::Written(written)
        };
        Name {
            text,
            site: SiteId::fresh(),
            spelling,
            origin: Origin::Written,
            synthetic_args: 0,
        }
    }

    /// The name's text, owned
    pub fn into_string(self) -> String {
        self.text
    }
}

impl Deref for Name {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

impl Borrow<str> for Name {
    fn borrow(&self) -> &str {
        &self.text
    }
}

impl AsRef<str> for Name {
    fn as_ref(&self) -> &str {
        &self.text
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl Eq for Name {}

impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.text.cmp(&other.text)
    }
}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.text.hash(state);
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        self.text == other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        self.text == *other
    }
}

impl PartialEq<String> for Name {
    fn eq(&self, other: &String) -> bool {
        self.text == *other
    }
}

impl PartialEq<Name> for str {
    fn eq(&self, other: &Name) -> bool {
        self == other.text
    }
}

impl PartialEq<Name> for &str {
    fn eq(&self, other: &Name) -> bool {
        *self == other.text
    }
}

impl PartialEq<Name> for String {
    fn eq(&self, other: &Name) -> bool {
        *self == other.text
    }
}

impl From<String> for Name {
    fn from(text: String) -> Self {
        Name::new(text)
    }
}

impl From<&str> for Name {
    fn from(text: &str) -> Self {
        Name::new(text)
    }
}

impl From<&String> for Name {
    fn from(text: &String) -> Self {
        Name::new(text.as_str())
    }
}

impl From<Name> for String {
    fn from(name: Name) -> Self {
        name.text
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.text, f)
    }
}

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
    /// Original `(module, name)` when expanded from an `INSTANCE`, preserved across rewrites so
    /// Java module overrides still bind inside `LET` instances
    pub origin: Option<(String, String)>,
    /// Instance provenance, retained when names or bodies are rewritten
    pub instance: InstanceRole,
}

impl Def {
    /// Whether TLC wraps this definition's body in a `SubstInNode`
    pub fn is_wrapped(&self) -> bool {
        self.instance.is_wrapped()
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
    /// For a definition brought in by [`expand`]: the module that defines it and its name
    /// there, which a cfg override scoped `<-[M]` names; empty after [`lower`]
    pub origins: HashMap<String, (String, String)>,
    /// For a definition a bare INSTANCE copied, directly or through a named instance of a
    /// module holding the copy: the module whose bare INSTANCE made the copy, which a cfg
    /// override scoped `<-[M]` to that module reaches; empty after [`lower`]
    pub copied_by: HashMap<String, String>,
    /// For a definition INSTANCE copies brought in: the modules whose bare INSTANCE with
    /// substitutions wrapped its body in a body of its own, innermost first, which a cfg
    /// override scoped `<-[M]` to such a module sets apart from the body it wraps; a bare
    /// INSTANCE without substitutions shares the body it copies; empty after [`lower`]
    pub wrapped_by: HashMap<String, Vec<String>>,
    /// The definitions a named INSTANCE (`I == INSTANCE M`) copied in, `I!Op`, each a
    /// declaration of its own: a cfg override scoped `<-[M]` replaces the body it shares with
    /// M's `Op`, and so reaches it, while an unscoped one, set on the root's declaration,
    /// does not; empty after [`lower`]
    pub named_copies: HashSet<String>,
    /// Each name an INSTANCE copy's body reads that stands for the declaration of the module
    /// that wrote the body, not for the copy of it the INSTANCE made: SANY points a copied
    /// body at the declarations its own module sees, so a cfg override set on the root's
    /// declaration reaches `I!F`'s reference to `G` exactly when that declaration is the one
    /// `F` was written against; empty after [`lower`]
    pub internal_refs: Vec<InternalRef>,
    /// The modules nested in this one, in order, each lowered on its own
    pub inner: Vec<Module>,
}

/// A name an INSTANCE copy's body reads, and the declaration it stands for ([`Module::internal_refs`])
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InternalRef {
    /// The copy whose body reads the name
    pub def: String,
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

/// Lowers a parsed module and the modules nested in it
///
/// A function definition `f[x \in S, y \in T] == e` becomes two definitions, so the function
/// can be applied one argument at a time, as TLC evaluates a recursive one: the operator
/// `f!app($arg)` ([`FUNCTION_APP`], [`FUNCTION_ARG`]), whose body is `CASE` over the argument
/// being in the domain, binding `x` and `y` to the parts of `$arg` in a LET around `e`, where,
/// when `e` mentions `f`, every application `f[a, b]` is `f!app(<<a, b>>)` and every other `f`
/// is the function itself; and `f == [x \in S, y \in T |-> f!app(<<x, y>>)]`
///
/// A subexpression selector is a definition of the selection, as [`lower_selecting`]
/// describes, defined for the selectors `module` itself writes
///
/// Fails only on a number too large for an `i64`, on an `INSTANCE ... WITH` or a
/// parameterized INSTANCE inside a LET, which module level, where the instance is brought,
/// cannot evaluate, and on two LET instances of one name that instantiate different modules
pub fn lower(module: &ast::Module) -> Result<Module, Diagnostic> {
    from_ast::module(module, &Selections::of(module)?)
}

/// Lowers a parsed module as [`lower`] does, defining the subexpression selections of
/// `selections` (those of every module lowered together, [`Selections::of`] each)
///
/// A selector such as `Lbl!lab(1)`, `Q!(2)` or `Ar!<<` is SANY's application of a LAMBDA over
/// the parameters the selection instantiates to the selector's arguments. Here that LAMBDA is
/// the definition [`selection_name`] names (`Lbl!lab`, `Q!@`, `Ar!<<`), whose parameters are
/// the selected-from definition's, then each bound name `!@` or `!(args)` instantiates, each
/// label's and the parameters of a LET definition the selection ends at, and whose body is
/// the selected subexpression inside the LETs it is in. The module or LET that defines the
/// selected-from definition defines it right after that definition, so the selector lowers
/// to an ordinary [`Ast::Apply`] or [`Ast::Ident`] of that name, an INSTANCE brings it as
/// `I!Lbl!lab` with its substitutions, and an operator argument `F(Q!@)` passes it
pub fn lower_selecting(
    module: &ast::Module,
    selections: &Selections,
) -> Result<Module, Diagnostic> {
    from_ast::module(module, selections)
}

/// The numeral a lowering error rejects for not fitting in an `i64`
pub fn too_big_numeral(d: &Diagnostic) -> Option<&str> {
    d.message
        .strip_prefix("the number ")?
        .strip_suffix(" does not fit in 64 bits")
}

/// Parses `src` with [`parse`](crate::parse) and lowers the module with [`lower`]
pub fn parse_module(name: &str, src: &str) -> Result<Module, Diagnostic> {
    lower(&crate::parse(name, src)?)
}

impl Module {
    /// Every module name instantiated by this module, at top level or inside a `LET`
    pub fn instantiated_modules(&self) -> Vec<&str> {
        fn walk<'a>(a: &'a Ast, out: &mut Vec<&'a str>) {
            if let Ast::LetInstance(inst, _) = a {
                out.push(&inst.module);
            }
            for c in children(a) {
                walk(c, out);
            }
        }
        let mut out: Vec<&str> = self.instances.iter().map(|i| i.module.as_str()).collect();
        for d in &self.defs {
            walk(&d.body, &mut out);
        }
        for a in &self.assumes {
            walk(&a.expr, &mut out);
        }
        for i in &self.instances {
            for (_, e) in &i.subs {
                walk(e, &mut out);
            }
        }
        out
    }
}

/// The direct subexpressions of `a`, in evaluation order: for a binder, the bounds' sets
/// before the body
pub fn children(a: &Ast) -> Vec<&Ast> {
    match a {
        Ast::Num(_) | Ast::Str(_) | Ast::Bool(_) | Ast::Ident(_) | Ast::At => vec![],
        Ast::Lambda(_, x) => vec![x],
        Ast::Apply(_, v)
        | Ast::Intrinsic(_, v)
        | Ast::And(v)
        | Ast::Or(v)
        | Ast::Product(v)
        | Ast::SetEnum(v)
        | Ast::Tuple(v)
        | Ast::Temporal(_, v, _) => v.iter().collect(),
        Ast::Label(x)
        | Ast::Prime(x)
        | Ast::Unchanged(x)
        | Ast::Not(x)
        | Ast::Neg(x)
        | Ast::Prefix(_, x)
        | Ast::Field(x, _) => vec![x],
        Ast::Bin(_, x, y) | Ast::FuncSet(x, y) | Ast::BoxAction(x, y) => vec![x, y],
        Ast::If(c, x, y) => vec![c, x, y],
        Ast::Case(arms, other) => {
            let mut v: Vec<&Ast> = arms.iter().flat_map(|(p, e)| [p, e]).collect();
            v.extend(other.as_deref());
            v
        }
        Ast::Let(defs, body) => {
            let mut v: Vec<&Ast> = defs.iter().map(|d| &d.body).collect();
            v.push(body);
            v
        }
        Ast::LetInstance(inst, body) => {
            let mut v: Vec<&Ast> = inst.subs.iter().map(|(_, e)| e).collect();
            v.push(body);
            v
        }
        Ast::Quant(_, bounds, body) | Ast::FuncCons(bounds, body) | Ast::SetMap(body, bounds) => {
            let mut v: Vec<&Ast> = bounds.iter().map(|b| &b.set).collect();
            v.push(body);
            v
        }
        Ast::Choose(bound, body) | Ast::SetFilter(bound, body) => vec![&bound.set, body],
        Ast::Record(fields) | Ast::RecordSet(fields) => fields.iter().map(|(_, e)| e).collect(),
        Ast::Except(f, updates) => {
            let mut v = vec![&**f];
            for (path, e) in updates {
                for el in path {
                    if let PathEl::Idx(ix) = el {
                        v.extend(ix.iter());
                    }
                }
                v.push(e);
            }
            v
        }
        Ast::App(f, args) => {
            let mut v = vec![&**f];
            v.extend(args.iter());
            v
        }
    }
}

/// `a` with each direct subexpression (those [`children`] lists) replaced by `f` of it, and
/// everything else, including bound names and LET definitions' names and parameters, kept
///
/// `f` sees the subexpressions in [`children`]'s order, except that `{e : x \in S}` maps `e`
/// before `S`
pub fn map_children(a: &Ast, f: &mut dyn FnMut(&Ast) -> Ast) -> Ast {
    let b = |x: Ast| Box::new(x);
    let bounds = |bs: &[Bound], f: &mut dyn FnMut(&Ast) -> Ast| -> Vec<Bound> {
        bs.iter()
            .map(|x| Bound {
                names: x.names.clone(),
                tuple: x.tuple,
                set: f(&x.set),
                shares_set: x.shares_set,
            })
            .collect()
    };
    let bound = |x: &Bound, f: &mut dyn FnMut(&Ast) -> Ast| -> Box<Bound> {
        Box::new(Bound {
            names: x.names.clone(),
            tuple: x.tuple,
            set: f(&x.set),
            shares_set: x.shares_set,
        })
    };
    let all = |v: &[Ast], f: &mut dyn FnMut(&Ast) -> Ast| -> Vec<Ast> { v.iter().map(f).collect() };
    match a {
        Ast::Num(_) | Ast::Str(_) | Ast::Bool(_) | Ast::Ident(_) | Ast::At => a.clone(),
        Ast::Lambda(ps, x) => Ast::Lambda(ps.clone(), b(f(x))),
        Ast::Apply(n, v) => Ast::Apply(n.clone(), all(v, f)),
        Ast::Intrinsic(op, v) => Ast::Intrinsic(*op, all(v, f)),
        Ast::And(v) => Ast::And(all(v, f)),
        Ast::Or(v) => Ast::Or(all(v, f)),
        Ast::Product(v) => Ast::Product(all(v, f)),
        Ast::SetEnum(v) => Ast::SetEnum(all(v, f)),
        Ast::Tuple(v) => Ast::Tuple(all(v, f)),
        Ast::Temporal(k, v, site) => Ast::Temporal(k, all(v, f), *site),
        Ast::Label(x) => Ast::Label(b(f(x))),
        Ast::Prime(x) => Ast::Prime(b(f(x))),
        Ast::Unchanged(x) => Ast::Unchanged(b(f(x))),
        Ast::Not(x) => Ast::Not(b(f(x))),
        Ast::Neg(x) => Ast::Neg(b(f(x))),
        Ast::Prefix(k, x) => Ast::Prefix(k, b(f(x))),
        Ast::Field(x, n) => Ast::Field(b(f(x)), n.clone()),
        Ast::Bin(k, x, y) => {
            let x = f(x);
            Ast::Bin(k, b(x), b(f(y)))
        }
        Ast::FuncSet(x, y) => {
            let x = f(x);
            Ast::FuncSet(b(x), b(f(y)))
        }
        Ast::BoxAction(x, y) => {
            let x = f(x);
            Ast::BoxAction(b(x), b(f(y)))
        }
        Ast::If(c, x, y) => {
            let c = f(c);
            let x = f(x);
            Ast::If(b(c), b(x), b(f(y)))
        }
        Ast::Case(arms, other) => {
            let arms = arms
                .iter()
                .map(|(p, e)| {
                    let p = f(p);
                    (p, f(e))
                })
                .collect();
            Ast::Case(arms, other.as_deref().map(|x| b(f(x))))
        }
        Ast::Let(defs, body) => {
            let defs = defs
                .iter()
                .map(|d| {
                    Arc::new(Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body: f(&d.body),
                        in_recursive: d.in_recursive,
                        instance: d.instance,
                        origin: d.origin.clone(),
                    })
                })
                .collect();
            Ast::Let(defs, b(f(body)))
        }
        Ast::LetInstance(inst, body) => {
            let subs = inst.subs.iter().map(|(x, e)| (x.clone(), f(e))).collect();
            Ast::LetInstance(
                Box::new(Instance {
                    subs,
                    ..(**inst).clone()
                }),
                b(f(body)),
            )
        }
        Ast::Quant(k, bs, body) => {
            let bs = bounds(bs, f);
            Ast::Quant(*k, bs, b(f(body)))
        }
        Ast::FuncCons(bs, body) => {
            let bs = bounds(bs, f);
            Ast::FuncCons(bs, b(f(body)))
        }
        Ast::SetMap(body, bs) => {
            // the body is mapped before the sets, as tla-mc's `map_children` maps them
            let body = f(body);
            Ast::SetMap(b(body), bounds(bs, f))
        }
        Ast::Choose(bd, body) => {
            let bd = bound(bd, f);
            Ast::Choose(bd, b(f(body)))
        }
        Ast::SetFilter(bd, body) => {
            let bd = bound(bd, f);
            Ast::SetFilter(bd, b(f(body)))
        }
        Ast::Record(fs) => Ast::Record(fs.iter().map(|(n, e)| (n.clone(), f(e))).collect()),
        Ast::RecordSet(fs) => Ast::RecordSet(fs.iter().map(|(n, e)| (n.clone(), f(e))).collect()),
        Ast::Except(g, updates) => {
            let g = f(g);
            let updates = updates
                .iter()
                .map(|(path, e)| {
                    let path = path
                        .iter()
                        .map(|el| match el {
                            PathEl::Idx(ix) => PathEl::Idx(all(ix, f)),
                            PathEl::Field(n) => PathEl::Field(n.clone()),
                        })
                        .collect();
                    (path, f(e))
                })
                .collect();
            Ast::Except(b(g), updates)
        }
        Ast::App(g, args) => {
            let g = f(g);
            Ast::App(b(g), all(args, f))
        }
    }
}

impl Module {
    /// Record the declaration position before appending an expansion. Scope resolution
    /// still uses the contiguous copy ranges, but TLC evaluates copies in source order
    pub fn record_instance_order(
        &mut self,
        instance: usize,
        group: &[Module],
        copies: &[Arc<Def>],
        prefix: &str,
    ) {
        // ModuleNode.processConstantDefns also processes parameter-free modules in
        // module-table order. A bare instance reuses their values; a named one does not
        fn draws(a: &Ast) -> bool {
            matches!(a, Ast::Ident(n) | Ast::Apply(n, _) if n.rsplit('!').next() == Some("RandomElement"))
                || children(a).into_iter().any(draws)
        }
        self.independent_draws |= group.iter().any(|m| {
            m.independent_draws
                || (m.constants.is_empty()
                    && m.variables.is_empty()
                    && m.defs.iter().any(|d| draws(&d.body)))
        });
        if self.instance_order.is_empty() {
            let positions: HashMap<_, _> = self
                .decls
                .iter()
                .enumerate()
                .filter_map(|(i, d)| match d {
                    Decl::Sym { name, .. } => Some((name.as_str(), i)),
                    Decl::Instance { .. } => None,
                })
                .collect();
            self.instance_order = self
                .defs
                .iter()
                .map(|d| {
                    Some((
                        positions
                            .get(d.name.as_str())
                            .copied()
                            .unwrap_or(usize::MAX),
                        0,
                    ))
                })
                .collect();
        }
        let at = self
            .decls
            .iter()
            .enumerate()
            .filter(|(_, d)| matches!(d, Decl::Instance { .. }))
            .nth(instance)
            .map_or(usize::MAX, |(i, _)| i);
        // LOCAL operators remain callable from the copied bodies, but SANY does not
        // export them or the synthetic WITH bindings as definitions of the caller
        let exported: HashMap<_, _> = group
            .iter()
            .flat_map(|m| {
                let local: std::collections::HashSet<_> = m
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        Decl::Sym {
                            name, local: true, ..
                        } => Some(name.as_str()),
                        _ => None,
                    })
                    .collect();
                m.startup_defs()
                    .into_iter()
                    .filter(move |d| !local.contains(d.name.as_str()))
            })
            .enumerate()
            .map(|(i, d)| (d.name.as_str(), i))
            .collect();
        self.instance_order.extend(copies.iter().map(|d| {
            let name = d.name.strip_prefix(prefix)?;
            exported.get(name).map(|&i| (at, i))
        }));
    }

    /// Operator definitions in TLC's startup evaluation order
    pub fn startup_defs(&self) -> Vec<&Arc<Def>> {
        let mut defs: Vec<_> = self.defs.iter().enumerate().collect();
        if !self.instance_order.is_empty() {
            defs.retain(|(i, _)| !matches!(self.instance_order.get(*i), Some(None)));
            defs.sort_by_key(|(i, _)| {
                self.instance_order
                    .get(*i)
                    .copied()
                    .flatten()
                    .unwrap_or((usize::MAX, 0))
            });
        }
        defs.into_iter().map(|(_, d)| d).collect()
    }
}
