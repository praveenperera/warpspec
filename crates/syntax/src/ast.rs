//! The syntax tree the parser builds, one node kind per construct SANY's parser distinguishes

use std::rc::Rc;

use crate::diag::Range;

/// A name with where it is
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    /// The name as written, except that an operator symbol holds its canonical spelling
    /// after SANY's synonyms, such as `\union` for `\cup` and `∪`
    pub name: Rc<str>,
    /// Where it is
    pub range: Range,
}

/// A module, possibly nested inside another
#[derive(Clone, Debug)]
pub struct Module {
    /// The name after `MODULE`
    pub name: Ident,
    /// The modules named by EXTENDS, in order
    pub extends: Vec<Ident>,
    /// The body, in order
    pub units: Vec<Unit>,
    /// The modules named by every INSTANCE in the body outside inner modules, including
    /// those in LET and proofs, in order; SANY loads the ones that are not inner modules
    pub instantiated: Vec<Ident>,
    /// From the opening dashes through the closing `====`
    pub range: Range,
}

/// Syntactic form of a [`Decl`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    /// `N_IdentDecl`: `x` or `F(_, _)`
    Ident,
    /// `N_PrefixDecl`: `~ _`
    Prefix,
    /// `N_InfixDecl`: `_ + _`
    Infix,
    /// `N_PostfixDecl`: `_ ^+`
    Postfix,
}

/// A declared operator's shape: an identifier with `arity` underscores, or an operator symbol
#[derive(Clone, Debug)]
pub struct Decl {
    /// The declared name or canonical operator symbol
    pub name: Ident,
    /// The raw token spelling as written in the source (before synonym resolution), which SANY
    /// keeps for prefix/postfix parameters of operator definitions and all operator parameters
    /// of parameterized module definitions
    pub raw_name: Rc<str>,
    /// Which syntactic declaration form produced this entry
    pub kind: DeclKind,
    /// How many arguments it takes
    pub arity: usize,
    /// The whole declaration, such as `F(_, _)` or `_ + _`
    pub range: Range,
}

impl Decl {
    /// The symbol name SANY binds for this formal parameter in an operator definition
    /// (`Generator.processOperator`): `N_InfixDecl` resolves synonyms, while `N_PrefixDecl`
    /// and `N_PostfixDecl` keep the raw token spelling
    pub fn op_param_name(&self) -> &Rc<str> {
        match self.kind {
            DeclKind::Prefix | DeclKind::Postfix => &self.raw_name,
            DeclKind::Ident | DeclKind::Infix => &self.name.name,
        }
    }

    /// The symbol name SANY binds for this formal parameter in a parameterized module
    /// definition (`Generator.processModuleDefinition`): raw token spelling for every form
    pub fn instance_param_name(&self) -> &Rc<str> {
        &self.raw_name
    }
}

/// One top-level item of a module body
#[derive(Clone, Debug)]
pub enum Unit {
    /// `VARIABLES x, y`
    Variables {
        /// The declared names
        names: Vec<Ident>,
        /// From the keyword to the last name
        range: Range,
    },
    /// `CONSTANTS N, F(_)`
    Constants {
        /// The declarations
        decls: Vec<Decl>,
        /// From the keyword to the last declaration
        range: Range,
    },
    /// `RECURSIVE F(_)`
    Recursive(Vec<Decl>),
    /// An operator, function or named-instance definition
    Def(Def),
    /// `INSTANCE M WITH ...`, possibly LOCAL
    Instance {
        /// Whether it is LOCAL
        local: bool,
        /// What it instantiates
        instance: Instance,
    },
    /// `ASSUME e`, `ASSUMPTION e`, or `AXIOM e` (optionally named `name == e`)
    Assume {
        /// The assumption's name, when it has one
        name: Option<Ident>,
        /// What is assumed
        expr: Expr,
        /// Whether the keyword was `AXIOM` (TLC's `AssumeNode.getIsAxiom()`, which TLC skips
        /// during `Tool.checkAssumptions()`)
        is_axiom: bool,
        /// The whole assumption
        range: Range,
    },
    /// A THEOREM, LEMMA, PROPOSITION or COROLLARY with its proof
    Theorem(Box<Theorem>),
    /// A module nested in this one
    Module(Box<Module>),
    /// A top-level USE or HIDE
    UseOrHide(UseOrHide),
    /// A `----` line between units
    Separator,
}

/// A definition: operator, function, or named instance
#[derive(Clone, Debug)]
pub struct Def {
    /// Whether it is LOCAL
    pub local: bool,
    /// The defined name or operator symbol
    pub name: Ident,
    /// What it defines
    pub kind: DefKind,
    /// The whole definition
    pub range: Range,
    /// The name and parameters it is written with, `Step(i)`
    pub head: Range,
}

/// What a definition defines
#[derive(Clone, Debug)]
pub enum DefKind {
    /// `F(a, b) == e`, `a + b == e`, `-. a == e`, `a ^+ == e`
    Op {
        /// The formal parameters, in order
        params: Vec<Decl>,
        /// The right-hand side
        body: Expr,
    },
    /// `f[x \in S] == e`
    Fcn {
        /// The bound variables and their domains
        bounds: Vec<QuantBound>,
        /// The right-hand side
        body: Expr,
    },
    /// `I(a) == INSTANCE M WITH ...`
    Instance {
        /// The formal parameters, in order
        params: Vec<Decl>,
        /// What it instantiates
        instance: Instance,
    },
}

/// `INSTANCE M WITH a <- e, ...`
#[derive(Clone, Debug)]
pub struct Instance {
    /// The instantiated module's name
    pub module: Ident,
    /// The explicit substitutions, in order
    pub substs: Vec<Subst>,
    /// From INSTANCE, or the LOCAL before a top-level one, through the last substitution
    pub range: Range,
}

/// `a <- e` in an INSTANCE
#[derive(Clone, Debug)]
pub struct Subst {
    /// The substituted constant or variable
    pub target: Ident,
    /// What replaces it
    pub value: OpOrExpr,
    /// The whole substitution
    pub range: Range,
}

/// An operator argument: an expression, an operator name, or a LAMBDA
#[derive(Clone, Debug)]
pub enum OpOrExpr {
    /// An ordinary expression
    Expr(Expr),
    /// A bare operator symbol such as `+` passed as an argument
    Op(Ident),
    /// `LAMBDA x : e`
    Lambda(Lambda),
}

impl OpOrExpr {
    /// Where it is
    pub fn range(&self) -> Range {
        match self {
            OpOrExpr::Expr(expr) => expr.range,
            OpOrExpr::Op(ident) => ident.range,
            OpOrExpr::Lambda(lambda) => lambda.range,
        }
    }
}

/// `LAMBDA x, y : e`
#[derive(Clone, Debug)]
pub struct Lambda {
    /// The parameters, in order
    pub params: Vec<Ident>,
    /// The body after the colon
    pub body: Box<Expr>,
    /// From LAMBDA through the body
    pub range: Range,
}

/// `x \in S`, `x, y \in S`, or `<<x, y>> \in S`
#[derive(Clone, Debug)]
pub struct QuantBound {
    /// The bound names, in order
    pub names: Vec<Ident>,
    /// Whether the names are a tuple `<<x, y>>`
    pub tuple: bool,
    /// The set they range over
    pub set: Expr,
    /// The whole bound
    pub range: Range,
}

/// THEOREM, LEMMA, PROPOSITION, COROLLARY
#[derive(Clone, Debug)]
pub struct Theorem {
    /// The theorem's name, when it has one (`THEOREM T == ...`)
    pub name: Option<Ident>,
    /// What it states
    pub body: AssumeProveOrExpr,
    /// Its proof, when it has one
    pub proof: Option<Proof>,
    /// The statement and its proof
    pub range: Range,
}

/// A theorem or step body
#[derive(Clone, Debug)]
pub enum AssumeProveOrExpr {
    /// A plain formula
    Expr(Expr),
    /// `ASSUME ... PROVE ...`
    AssumeProve(AssumeProve),
}

/// `ASSUME a, NEW x PROVE g`, possibly labelled
#[derive(Clone, Debug)]
pub struct AssumeProve {
    /// The label in front of it, when it has one
    pub label: Option<Ident>,
    /// Whether it opens with `[]ASSUME`
    pub boxed: bool,
    /// Whether it closes with `[]PROVE`; SANY reports a semantic error when this differs
    /// from [`AssumeProve::boxed`]
    pub box_prove: bool,
    /// The hypotheses, in order
    pub assumes: Vec<Assumption>,
    /// The goal after PROVE
    pub prove: Expr,
    /// From ASSUME through the goal
    pub range: Range,
}

/// One hypothesis of an ASSUME/PROVE
#[derive(Clone, Debug)]
pub enum Assumption {
    /// A formula
    Expr(Expr),
    /// A `NEW` declaration
    New(NewSymb),
    /// A nested ASSUME/PROVE
    AssumeProve(AssumeProve),
}

/// `NEW x \in S`, `NEW CONSTANT F(_)`, `NEW VARIABLE v`, `NEW ACTION A` ...
#[derive(Clone, Debug)]
pub struct NewSymb {
    /// What kind of symbol it declares
    pub kind: NewKind,
    /// The declared name and arity
    pub decl: Decl,
    /// The set in `NEW x \in S`
    pub set: Option<Expr>,
    /// The whole declaration
    pub range: Range,
}

/// The kind of symbol a `NEW` declares
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewKind {
    /// `NEW x` or `NEW CONSTANT x`
    Constant,
    /// `NEW VARIABLE x`
    Variable,
    /// `NEW STATE x`
    State,
    /// `NEW ACTION x`
    Action,
    /// `NEW TEMPORAL x`
    Temporal,
}

/// A proof
#[derive(Clone, Debug)]
pub enum Proof {
    /// `OBVIOUS`
    Obvious(Range),
    /// `OMITTED`
    Omitted(Range),
    /// `BY ...`
    By(UseOrHide),
    /// A sequence of steps ending in QED
    Steps {
        /// The steps, in order
        steps: Vec<Step>,
        /// From the first step through the last
        range: Range,
    },
}

/// `USE`, `HIDE` or `BY` with its facts and DEF list
#[derive(Clone, Debug)]
pub struct UseOrHide {
    /// Which of the three it is
    pub kind: UseKind,
    /// Whether it says ONLY
    pub only: bool,
    /// The facts, in order
    pub facts: Vec<Fact>,
    /// The names after DEF or DEFS, in order
    pub defs: Vec<Fact>,
    /// The whole statement
    pub range: Range,
}

/// Which statement a [`UseOrHide`] is
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseKind {
    /// `USE`
    Use,
    /// `HIDE`
    Hide,
    /// `BY`
    By,
}

/// A fact or definition name in USE, HIDE or BY
#[derive(Clone, Debug)]
pub enum Fact {
    /// `MODULE M`
    Module(Ident),
    /// A formula or a name
    Expr(Expr),
}

/// One proof step
#[derive(Clone, Debug)]
pub struct Step {
    /// The step number as SANY names the step: a numbered step's `<*>` or `<+>` replaced by
    /// the proof's level, leading zeros dropped and trailing dots removed (`<01>2.` is
    /// `<1>2`), and any other step as written, such as `<2>` or `<1>*.`
    pub label: Ident,
    /// The step number as written, which SANY's semantic pass checks: a named step may not
    /// use `<*>` or `<+>`
    pub written: Rc<str>,
    /// What the step says
    pub body: StepBody,
    /// The step's own proof, when it has one
    pub proof: Option<Proof>,
    /// The step and its proof
    pub range: Range,
}

/// What a proof step says
#[derive(Clone, Debug)]
pub enum StepBody {
    /// `USE` or `HIDE`
    UseOrHide(UseOrHide),
    /// `INSTANCE M`
    Instance(Instance),
    /// `DEFINE` or a bare definition
    Define(Vec<Def>),
    /// `HAVE e`
    Have(Expr),
    /// `TAKE x \in S`
    Take(TakeOrPick),
    /// `WITNESS e, f`
    Witness(Vec<Expr>),
    /// `PICK x \in S : P`
    Pick(TakeOrPick, Expr),
    /// `CASE e`
    Case(Expr),
    /// An assertion, possibly SUFFICES
    Assert {
        /// Whether it says SUFFICES
        suffices: bool,
        /// What it asserts
        body: AssumeProveOrExpr,
    },
    /// `QED`
    Qed,
}

/// The bound identifiers of TAKE or PICK
#[derive(Clone, Debug)]
pub enum TakeOrPick {
    /// `TAKE x, y`
    Unbounded(Vec<Ident>),
    /// `TAKE x \in S, y \in T`
    Bounded(Vec<QuantBound>),
}

/// An expression
#[derive(Clone, Debug)]
pub struct Expr {
    /// What it is
    pub kind: ExprKind,
    /// Where it is
    pub range: Range,
}

/// A step of a `!`-separated name: `I(a)!` or a structural selector
#[derive(Clone, Debug)]
pub struct PathElem {
    /// The selector
    pub kind: PathKind,
    /// The parenthesized arguments after it, when it has some
    pub args: Option<OpArgs>,
    /// The selector and its arguments
    pub range: Range,
}

/// SANY's `N_OpArgs`: a parenthesized argument list `(a, b)`
#[derive(Clone, Debug)]
pub struct OpArgs {
    /// The arguments in order
    pub items: Vec<OpOrExpr>,
    /// From `(` to `)`
    pub range: Range,
}

/// The selector of a [`PathElem`]
#[derive(Clone, Debug)]
pub enum PathKind {
    /// An identifier or operator symbol
    Name(Ident),
    /// `!(args)` with no name
    Args,
    /// `<<`, `>>`, `:`, `@` or a number selecting a subexpression
    Struct(Rc<str>),
    /// `N_IdentifierTuple` wrapped in an `N_GeneralId` by SANY's `BraceCases` for `{<<a, b>> \in S}`
    IdentTuple,
}

/// A possibly qualified name with optional arguments: `I!J!Op(a)`; the last element is the
/// name itself, the ones before it are the `!`-separated prefix
#[derive(Clone, Debug)]
pub struct GeneralId {
    /// The elements, outermost first
    pub path: Vec<PathElem>,
    /// The whole name with its arguments
    pub range: Range,
}

impl GeneralId {
    /// The final element
    pub fn last(&self) -> &PathElem {
        self.path
            .last()
            .expect("a general id has at least one element")
    }

    /// The plain identifier this is, when it has no prefix and no arguments
    pub fn simple(&self) -> Option<&Ident> {
        match self.path.as_slice() {
            [
                PathElem {
                    kind: PathKind::Name(ident),
                    args: None,
                    ..
                },
            ] => Some(ident),
            _ => None,
        }
    }
}

/// How a quantifier binds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quant {
    /// `\E` or `\EE`
    Exists,
    /// `\A` or `\AA`
    Forall,
}

/// The kinds of expression
#[derive(Clone, Debug)]
pub enum ExprKind {
    /// A name, possibly qualified and applied to arguments
    Name(GeneralId),
    /// A prefix operator applied; unary minus is named `-.`
    Prefix(Ident, Box<Expr>),
    /// An infix operator applied
    Infix(Ident, Box<Expr>, Box<Expr>),
    /// A postfix operator applied
    Postfix(Ident, Box<Expr>),
    /// `a \X b \X c`
    Times(Vec<Expr>),
    /// `f[a, b]`
    FcnAppl(Box<Expr>, Vec<Expr>),
    /// `r.f`
    Select(Box<Expr>, Ident),
    /// A natural number as written, including `\b`, `\o` and `\h` forms
    Number(Rc<str>),
    /// `1.5`: the integer and fraction digits
    Decimal(Rc<str>, Rc<str>),
    /// A string literal's value, with escapes resolved
    Str(Rc<str>),
    /// `(e)`
    Paren(Box<Expr>),
    /// `{a, b}`
    SetEnum(Vec<Expr>),
    /// `{x \in S : P}`
    SubsetOf(Box<QuantBound>, Box<Expr>),
    /// `{e : x \in S}`
    SetOfAll(Box<Expr>, Vec<QuantBound>),
    /// `[x \in S |-> e]`
    FcnConst(Vec<QuantBound>, Box<Expr>),
    /// `[S -> T]`
    SetOfFcns(Box<Expr>, Box<Expr>),
    /// `[a |-> e, ...]`
    Record(Vec<(Ident, Expr)>),
    /// `[a : S, ...]`
    RecordSet(Vec<(Ident, Expr)>),
    /// `[f EXCEPT ![a] = e, ...]`
    Except(Box<Expr>, Vec<ExceptSpec>),
    /// `[A]_v` (square) or `<<A>>_v`
    Action {
        /// Whether it is `[A]_v` rather than `<<A>>_v`
        square: bool,
        /// The action
        action: Box<Expr>,
        /// The subscript
        sub: Box<Expr>,
    },
    /// `<<a, b>>`
    Tuple(Vec<Expr>),
    /// `WF_v(A)`, `SF_v(A)`
    Fairness {
        /// Whether it is SF rather than WF
        strong: bool,
        /// The subscript
        sub: Box<Expr>,
        /// The action, which SANY's parser lets be an operator that its semantic pass
        /// then rejects
        action: Box<OpOrExpr>,
    },
    /// `[e, ...]` with no function before it, which SANY's parser accepts as a function
    /// application and its semantic pass rejects at the bracket
    BareBracket {
        /// The `[`
        open: Range,
        /// The bracketed expressions
        args: Vec<Expr>,
    },
    /// `\E x \in S : P`, `\A x \in S : P`
    Quant {
        /// Which quantifier
        quant: Quant,
        /// The bound variables and their sets
        bounds: Vec<QuantBound>,
        /// The formula after the colon
        body: Box<Expr>,
    },
    /// `\E x, y : P`, `\A x : P`
    UnboundQuant {
        /// Which quantifier
        quant: Quant,
        /// The bound names
        names: Vec<Ident>,
        /// The formula after the colon
        body: Box<Expr>,
    },
    /// `\EE x : P`, `\AA x : P`
    TemporalQuant {
        /// Which quantifier
        quant: Quant,
        /// The bound names
        names: Vec<Ident>,
        /// The formula after the colon
        body: Box<Expr>,
    },
    /// `IF c THEN a ELSE b`
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `CASE p -> a [] q -> b [] OTHER -> c`
    Case {
        /// The guarded arms, in order
        arms: Vec<(Expr, Expr)>,
        /// The OTHER arm
        other: Option<Box<Expr>>,
    },
    /// `LET defs IN e`
    Let(Vec<LetItem>, Box<Expr>),
    /// `CHOOSE x : P`, `CHOOSE x \in S : P`, `CHOOSE <<x, y>> : P`
    Choose {
        /// The bound names
        names: Vec<Ident>,
        /// Whether the names are a tuple
        tuple: bool,
        /// The set after `\in`, when bounded
        set: Option<Box<Expr>>,
        /// The formula after the colon
        body: Box<Expr>,
    },
    /// A bulleted conjunction list
    Conj(Vec<Expr>),
    /// A bulleted disjunction list
    Disj(Vec<Expr>),
    /// `lab(x) :: e`
    Label {
        /// The label
        name: Ident,
        /// The label's parameters
        params: Vec<Ident>,
        /// The labelled expression
        body: Box<Expr>,
    },
}

/// A LET definition or RECURSIVE declaration
#[derive(Clone, Debug)]
pub enum LetItem {
    /// An operator, function or named-instance definition
    Def(Def),
    /// `RECURSIVE F(_)`
    Recursive(Vec<Decl>),
}

/// `!.f[i] = e` in an EXCEPT
#[derive(Clone, Debug)]
pub struct ExceptSpec {
    /// The selectors after `!`, in order
    pub path: Vec<ExceptComponent>,
    /// The new value
    pub value: Expr,
    /// The whole spec
    pub range: Range,
}

/// One selector of an EXCEPT spec
#[derive(Clone, Debug)]
pub enum ExceptComponent {
    /// `.f`
    Field(Ident),
    /// `[a, b]`
    Index(Vec<Expr>),
}

impl Expr {
    /// Calls `f` on this expression and every expression inside it, LET definitions included,
    /// in no promised order
    pub fn each(&self, f: &mut dyn FnMut(&Expr)) {
        f(self);
        self.kind.each_child(&mut |e| e.each(f));
    }
}

impl Def {
    /// Calls `f` on every expression the definition is written with
    pub fn each_expr(&self, f: &mut dyn FnMut(&Expr)) {
        self.each_child(&mut |e| e.each(f));
    }

    fn each_child(&self, f: &mut dyn FnMut(&Expr)) {
        match &self.kind {
            DefKind::Op { params: _, body } => f(body),
            DefKind::Fcn { bounds, body } => {
                bounds.iter().for_each(|b| f(&b.set));
                f(body);
            }
            DefKind::Instance {
                params: _,
                instance,
            } => instance.substs.iter().for_each(|s| s.value.each_child(f)),
        }
    }
}

impl OpOrExpr {
    fn each_child(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            Self::Expr(e) => f(e),
            Self::Op(_) => {}
            Self::Lambda(l) => f(&l.body),
        }
    }
}

impl ExprKind {
    /// Calls `f` on each direct subexpression
    fn each_child(&self, f: &mut dyn FnMut(&Expr)) {
        match self {
            Self::Number(_) | Self::Decimal(..) | Self::Str(_) => {}
            Self::Name(id) => id
                .path
                .iter()
                .filter_map(|p| p.args.as_ref())
                .flat_map(|a| &a.items)
                .for_each(|a| a.each_child(f)),
            Self::Prefix(_, a)
            | Self::Postfix(_, a)
            | Self::Select(a, _)
            | Self::Paren(a)
            | Self::UnboundQuant { body: a, .. }
            | Self::TemporalQuant { body: a, .. }
            | Self::Label { body: a, .. } => f(a),
            Self::Infix(_, a, b)
            | Self::SetOfFcns(a, b)
            | Self::Action {
                action: a, sub: b, ..
            } => {
                f(a);
                f(b);
            }
            Self::Times(xs)
            | Self::SetEnum(xs)
            | Self::Tuple(xs)
            | Self::BareBracket { args: xs, .. }
            | Self::Conj(xs)
            | Self::Disj(xs) => xs.iter().for_each(f),
            Self::FcnAppl(g, xs) => {
                f(g);
                xs.iter().for_each(f);
            }
            Self::SubsetOf(b, body) => {
                f(&b.set);
                f(body);
            }
            Self::SetOfAll(body, bs) | Self::FcnConst(bs, body) => {
                bs.iter().for_each(|b| f(&b.set));
                f(body);
            }
            Self::Quant { bounds, body, .. } => {
                bounds.iter().for_each(|b| f(&b.set));
                f(body);
            }
            Self::Record(fs) | Self::RecordSet(fs) => fs.iter().for_each(|(_, e)| f(e)),
            Self::Except(g, specs) => {
                f(g);
                for s in specs {
                    for c in &s.path {
                        match c {
                            ExceptComponent::Field(_) => {}
                            ExceptComponent::Index(xs) => xs.iter().for_each(&mut *f),
                        }
                    }
                    f(&s.value);
                }
            }
            Self::Fairness { sub, action, .. } => {
                f(sub);
                action.each_child(f);
            }
            Self::If(c, a, b) => {
                f(c);
                f(a);
                f(b);
            }
            Self::Case { arms, other } => {
                for (p, e) in arms {
                    f(p);
                    f(e);
                }
                other.iter().for_each(|e| f(e));
            }
            Self::Let(items, body) => {
                for item in items {
                    match item {
                        LetItem::Def(d) => d.each_child(f),
                        LetItem::Recursive(_) => {}
                    }
                }
                f(body);
            }
            Self::Choose { set, body, .. } => {
                set.iter().for_each(|e| f(e));
                f(body);
            }
        }
    }
}
