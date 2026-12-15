//! The resolved expression tree the interpreter evaluates: names bound to local slots, state
//! variables, operators or built-in operators once, when the spec loads

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::value::{Atom, Value};

/// A global operator's index in [`crate::load::Program::ops`]
pub type OpId = u32;

/// A local name: the frame `depth` frames out from the innermost, and the slot in it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub depth: u32,
    pub idx: u32,
}

/// The built-in operators of the standard modules, evaluated natively
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bi {
    /// Check the arguments converted by a Java Bags method before its source body
    BagMethod(warpspec_sema::overrides::BagCheck),
    // Naturals, Integers
    Plus,
    Minus,
    Times,
    Div,
    Mod,
    Pow,
    Lt,
    Gt,
    Le,
    Ge,
    Range,
    Neg,
    Nat,
    IntSet,
    Real,
    // sets
    Union,
    Intersect,
    SetMinus,
    Subseteq,
    Subset,
    BigUnion,
    Domain,
    Boolean,
    Strings,
    // Sequences
    Seq,
    Len,
    Concat,
    Append,
    Head,
    Tail,
    SubSeq,
    SelectSeq,
    // FiniteSets
    IsFiniteSet,
    Cardinality,
    // TLC
    Print,
    PrintT,
    Assert,
    JavaTime,
    TlcGet,
    TlcSet,
    ColonGt,
    AtAt,
    Permutations,
    SortSeq,
    RandomElement,
    Any,
    ToString,
    TlcEval,
    // the CommunityModules operators taking an operator argument that TLC overrides in Java,
    // evaluated as the Java method loops: every argument first, then the operator on each
    // element in the method's order, stopping where the method stops
    FoldSet,
    FoldFunction,
    FoldSeq,
    FoldFunctionOnSet,
    FoldLeft,
    FoldRight,
    FoldLeftDomain,
    FoldRightDomain,
    Quantify,
    SelectInSeq,
    SelectInSubSeq,
    SelectLastInSeq,
    SelectLastInSubSeq,
    RemoveFirstMatch,
    FoldBag,
    DotDiGraph,
    /// An operator TLC computes in Java, as the Java does
    Java(crate::java::Java),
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
    /// Whether compiling this LET definition's body resolved any cfg replacement/override
    pub uses_cfg_replace: bool,
    /// Whether this LET definition reaches itself (directly or mutually within its LET group)
    pub recursive: bool,
    /// How the enclosing instance binds this definition
    pub instance: warpspec_syntax::lower::InstanceRole,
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
    Field(Atom),
}

/// A global operator: a definition of the spec or of a module it loads, or a cfg override
#[derive(Debug)]
pub struct OpDef {
    pub name: String,
    /// TLC resolves this definition to a literal when passed as an operator
    pub literal_body: bool,
    /// The arity of each parameter, 0 for a value
    pub params: Vec<u32>,
    pub body: Expr,
    /// Whether the body reads no variable, primed or not, at any depth
    pub constant: bool,
    /// What TLC retains after computing the definition at startup
    pub startup: Cell<warpspec_sema::evaluation::Startup>,
    /// The kept value of a constant zero-argument definition
    pub memo: RefCell<Option<Value>>,
    /// The least level of its body (0 constant, 1 state, 2 action, 3 temporal): SANY's for a
    /// zero-argument definition whose compiled body cannot show it, as one reaching an
    /// INSTANCE the interpreter does not expand, else 0
    pub least_level: u8,
    /// What an INSTANCE substitution's pure, state-level definition keeps between uses
    pub(crate) subst: Option<crate::eval::SubstMemo>,
    /// What a pure state-level 0-arg definition reading a subset of state variables keeps
    /// between calls with identical values of those variables
    pub(crate) state_memo: Option<crate::eval::StateMemo>,
    /// For each parameter, whether evaluating the body reads it at most once
    pub read_once: Vec<bool>,
    /// Whether compiling this operator's body resolved any cfg `CONSTANT X <- Y` replacement
    pub uses_cfg_replace: bool,
    /// Whether this operator reaches itself (directly or mutually) through global definitions
    pub recursive: bool,
    /// Whether this operator was written in a bundled standard or library module, some of whose
    /// operators TLC computes in Java rather than unfolding in `processConfigProps`
    pub library: bool,
    /// Whether this definition is a recursive function, including parameterized instances,
    /// which TLC represents as a lazy `FcnLambdaValue` (`OPCODE_rfs`) and never eagerly builds at startup
    pub rec_fn: bool,
    /// The domain sets evaluated once for a constant recursive function definition
    pub(crate) rec_dom: RefCell<Option<Vec<Value>>>,
    /// For a recursive function's application helper (`f!app`), the `OpId` of `f` so it reuses
    /// `f`'s cached domain instead of re-evaluating the domain expression on every recursive call
    pub(crate) rec_dom_owner: Option<OpId>,
}

/// A variable of an instantiated module that an `ENABLED` the module states primes as a
/// variable of its own, as TLC does even where the INSTANCE substitutes an expression for it
/// or makes two of its variables one (`specs/regress/EnabledLetScope.tla`)
#[derive(Debug)]
pub struct FreshVar {
    /// Its slot in an ENABLED's witness, past the state's variables
    /// ([`crate::load::Program::fresh`])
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

/// A resolved expression
#[derive(Debug)]
pub enum Expr {
    Lit(Value),
    /// A construct TLC always stops on with an evaluation error (such as an unbounded CHOOSE
    /// or quantifier), which TLC catches and ignores if it only appears in an unused startup
    /// definition
    EvalError(Rc<str>),
    /// A construct the interpreter does not evaluate, with why
    Unsupported(Rc<str>),
    Local(Slot),
    /// `L :: e`, preserved so `processConfigProps` and the liveness translator match TLC's
    /// `LabelNode` handling without stripping labels prematurely
    Label(Box<Expr>),
    /// An unprimed state variable
    Var(u32),
    /// `x'` for a state variable `x`
    Primed(u32),
    /// `e'` for any other `e`: `e` evaluated in the next state
    Prime(Box<Expr>),
    /// A variable of an instantiated module that an enclosing `ENABLED` primes apart: its
    /// slot where the state read is that ENABLED's witness, else its substitution
    Fresh(Box<FreshVar>),
    /// A global operator applied
    Call(OpId, Vec<Expr>),
    /// A LET operator, an operator parameter or a LAMBDA applied
    CallLocal(Slot, Vec<Expr>),
    /// A LAMBDA passed as an argument
    Lambda(Rc<Lambda>),
    /// A global operator passed as an argument
    OpRef(OpId),
    Builtin(Bi, Vec<Expr>),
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
    Record(Vec<(Atom, Expr)>),
    RecordSet(Vec<(Atom, Expr)>),
    /// `[f EXCEPT !path = e, ...]`: each `e` is in a frame of one slot, `@`
    Except(Box<Expr>, Vec<(Vec<PathEl>, Expr)>),
    App(Box<Expr>, Vec<Expr>),
    Field(Box<Expr>, Atom),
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
    Temporal(Temporal, Vec<Expr>),
}

impl Expr {
    /// Calls `f` on each direct subexpression
    pub fn each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        let bind = |b: &'a Bind, f: &mut dyn FnMut(&'a Expr)| f(&b.set);
        match self {
            Expr::Lit(_)
            | Expr::EvalError(_)
            | Expr::Unsupported(_)
            | Expr::Local(_)
            | Expr::Var(_)
            | Expr::Primed(_)
            | Expr::OpRef(_) => {}
            Expr::Lambda(l) => f(&l.body),
            Expr::Fresh(v) => f(&v.sub),
            Expr::Prime(x)
            | Expr::Label(x)
            | Expr::Not(x)
            | Expr::Field(x, _)
            | Expr::Unchanged(x)
            | Expr::Enabled(x) => f(x),
            Expr::Call(_, xs)
            | Expr::CallLocal(_, xs)
            | Expr::Builtin(_, xs)
            | Expr::And(xs)
            | Expr::Or(xs)
            | Expr::SetEnum(xs)
            | Expr::Tuple(xs)
            | Expr::Product(xs)
            | Expr::Temporal(_, xs) => xs.iter().for_each(f),
            Expr::Implies(a, b)
            | Expr::Equiv(a, b)
            | Expr::Eq(a, b)
            | Expr::Neq(a, b)
            | Expr::In(a, b)
            | Expr::NotIn(a, b)
            | Expr::FuncSet(a, b)
            | Expr::SquareAct(a, b)
            | Expr::AngleAct(a, b)
            | Expr::Compose(a, b) => {
                f(a);
                f(b);
            }
            Expr::If(c, a, b) => {
                f(c);
                f(a);
                f(b);
            }
            Expr::Case(arms, other) => {
                for (p, e) in arms {
                    f(p);
                    f(e);
                }
                if let Some(o) = other {
                    f(o);
                }
            }
            Expr::Let(g, body) => {
                for d in &g.defs {
                    f(&d.body);
                }
                f(body);
            }
            Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
                for b in bs {
                    bind(b, f);
                }
                f(body);
            }
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
                bind(b, f);
                f(body);
            }
            Expr::Record(fs) | Expr::RecordSet(fs) => fs.iter().for_each(|(_, e)| f(e)),
            Expr::Except(g, ups) => {
                f(g);
                for (path, e) in ups {
                    for el in path {
                        if let PathEl::Idx(ix) = el {
                            ix.iter().for_each(&mut *f);
                        }
                    }
                    f(e);
                }
            }
            Expr::App(g, args) => {
                f(g);
                args.iter().for_each(f);
            }
        }
    }

    /// Calls `f` on each direct subexpression mutably (unshared `Rc` bodies only)
    pub fn each_child_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        match self {
            Expr::Lit(_)
            | Expr::EvalError(_)
            | Expr::Unsupported(_)
            | Expr::Local(_)
            | Expr::Var(_)
            | Expr::Primed(_)
            | Expr::OpRef(_) => {}
            Expr::Lambda(l) => {
                if let Some(l) = Rc::get_mut(l) {
                    f(&mut l.body);
                }
            }
            Expr::Fresh(v) => f(&mut v.sub),
            Expr::Prime(x)
            | Expr::Label(x)
            | Expr::Not(x)
            | Expr::Field(x, _)
            | Expr::Unchanged(x)
            | Expr::Enabled(x) => f(x),
            Expr::Call(_, xs)
            | Expr::CallLocal(_, xs)
            | Expr::Builtin(_, xs)
            | Expr::And(xs)
            | Expr::Or(xs)
            | Expr::SetEnum(xs)
            | Expr::Tuple(xs)
            | Expr::Product(xs)
            | Expr::Temporal(_, xs) => xs.iter_mut().for_each(f),
            Expr::Implies(a, b)
            | Expr::Equiv(a, b)
            | Expr::Eq(a, b)
            | Expr::Neq(a, b)
            | Expr::In(a, b)
            | Expr::NotIn(a, b)
            | Expr::FuncSet(a, b)
            | Expr::SquareAct(a, b)
            | Expr::AngleAct(a, b)
            | Expr::Compose(a, b) => {
                f(a);
                f(b);
            }
            Expr::If(c, a, b) => {
                f(c);
                f(a);
                f(b);
            }
            Expr::Case(arms, other) => {
                for (p, e) in arms {
                    f(p);
                    f(e);
                }
                if let Some(o) = other {
                    f(o);
                }
            }
            Expr::Let(g, body) => {
                for d in &mut g.defs {
                    f(&mut d.body);
                }
                f(body);
            }
            Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
                for b in bs {
                    f(&mut b.set);
                }
                f(body);
            }
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
                f(&mut b.set);
                f(body);
            }
            Expr::Record(fs) | Expr::RecordSet(fs) => fs.iter_mut().for_each(|(_, e)| f(e)),
            Expr::Except(g, ups) => {
                f(g);
                for (path, e) in ups {
                    for el in path {
                        if let PathEl::Idx(ix) = el {
                            ix.iter_mut().for_each(&mut *f);
                        }
                    }
                    f(e);
                }
            }
            Expr::App(g, args) => {
                f(g);
                args.iter_mut().for_each(f);
            }
        }
    }
}

impl Bi {
    /// Catalog identity for builtins that can depend on evaluation order
    pub(crate) fn effect_source(self) -> Option<warpspec_sema::overrides::JavaOverride> {
        use warpspec_sema::overrides::JavaOverride as Id;
        Some(match self {
            Self::Java(j) => j.id(),
            Self::TlcGet => Id::TlcGet,
            Self::TlcSet => Id::TlcSet,
            Self::Print => Id::Print,
            Self::PrintT => Id::PrintT,
            Self::JavaTime => Id::JavaTime,
            Self::RandomElement => Id::RandomElement,
            _ => return None,
        })
    }

    /// Whether memoizing a value across calls can hide effects or stale reads
    pub(crate) fn impure(self) -> bool {
        matches!(self, Self::DotDiGraph) || self.effect_source().is_some_and(|id| !id.pure())
    }
}
