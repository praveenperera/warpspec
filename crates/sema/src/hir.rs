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

use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;
use std::num::NonZeroU64;
use std::ops::Index;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::evaluation::Startup;
use crate::order::Interner;
use crate::overrides::{BagCheck, JavaOverride, OverrideEffect};

/// The identity of one resolved expression node, unique in the process for as long as it runs
///
/// It names a node, not a value: two nodes stated alike have different ids, and a node keeps its
/// id however often it is evaluated, so a side table keyed by it never confuses two
/// occurrences of the same text
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(NonZeroU64);

impl ExprId {
    /// A new id no node has had, from the [`IdSpace`] this thread numbers its nodes in
    fn fresh() -> Self {
        static CHECK: AtomicU64 = AtomicU64::new(1);
        static SPECULATIVE: AtomicU64 = AtomicU64::new(1);
        let n = match IdSpace::current() {
            IdSpace::Check => CHECK.fetch_add(1, Ordering::Relaxed),
            IdSpace::Speculative => SPECULATIVE.fetch_add(1, Ordering::Relaxed),
        };
        // a 63-bit counter cannot fill in any process's lifetime; the check keeps the spaces
        // apart and the id a sentinel-free nonzero value even so
        assert!(n < IdSpace::SPECULATIVE_BIT, "expression ids exhausted");
        let n = match IdSpace::current() {
            IdSpace::Check => n,
            IdSpace::Speculative => n | IdSpace::SPECULATIVE_BIT,
        };
        ExprId(NonZeroU64::new(n).expect("expression ids exhausted"))
    }

    /// The id as a number, for display and stable sorting
    pub fn get(self) -> u64 {
        self.0.get()
    }
}

/// Which numbering a thread's new [`ExprId`]s come from. The two never share an id, so ids stay
/// unique in the process. A check's own programs number their nodes in [`IdSpace::Check`] in
/// the order the process loads and compiles them, and the compiled model and the code cache
/// key it carries read those numbers, so a speculative run loading the same spec beside the
/// check numbers its nodes apart and never shifts the check's
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum IdSpace {
    /// The check's own programs
    #[default]
    Check,
    /// A speculative run's, beside the check's
    Speculative,
}

thread_local! {
    static ID_SPACE: std::cell::Cell<IdSpace> = const { std::cell::Cell::new(IdSpace::Check) };
}

impl IdSpace {
    /// The bit every speculative id holds and no check's id does
    const SPECULATIVE_BIT: u64 = 1 << 63;

    /// The numbering this thread's new nodes take
    pub fn current() -> Self {
        ID_SPACE.with(std::cell::Cell::get)
    }

    /// Runs `f` with this thread's new nodes numbered in `self`, as a thread a run spawns
    /// takes the numbering of the thread that spawned it
    pub fn enter<T>(self, f: impl FnOnce() -> T) -> T {
        struct Restore(IdSpace);
        impl Drop for Restore {
            fn drop(&mut self) {
                ID_SPACE.with(|space| space.set(self.0));
            }
        }
        let _restore = Restore(ID_SPACE.with(|space| space.replace(self)));
        f()
    }
}

/// A string the spec states, a literal or a record field, by its place in the program's
/// [`Names`]
///
/// The tree holds no interner's atom, so it belongs to no one machine and moves between
/// threads: an engine maps each name to its own interner's atom once, where it starts
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Name(u32);

impl Name {
    /// The name's position in its table
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The strings a resolved program states, each once, by [`Name`]
#[derive(Clone, Debug, Default)]
pub struct Names {
    texts: Vec<Box<str>>,
    ids: HashMap<Box<str>, Name>,
}

impl Names {
    /// The text of `name`
    pub fn text(&self, name: Name) -> &str {
        &self.texts[name.index()]
    }

    /// Every name's text, by [`Name`]
    pub fn texts(&self) -> impl ExactSizeIterator<Item = &str> {
        self.texts.iter().map(|t| &**t)
    }

    /// How many names the program states
    pub fn len(&self) -> usize {
        self.texts.len()
    }

    /// Whether the program states no string
    pub fn is_empty(&self) -> bool {
        self.texts.is_empty()
    }

    /// The name of `text`, if the program states it
    pub fn get(&self, text: &str) -> Option<Name> {
        self.ids.get(text).copied()
    }

    fn name(&mut self, text: &str) -> Name {
        if let Some(&n) = self.ids.get(text) {
            return n;
        }
        let n = Name(u32::try_from(self.texts.len()).expect("more than u32::MAX names"));
        self.texts.push(text.into());
        self.ids.insert(text.into(), n);
        n
    }
}

/// The [`Names`] a load records as it resolves, through a shared reference
#[derive(Debug, Default)]
pub struct NameTable(RefCell<Names>);

impl NameTable {
    /// The name of `text`, interned in `interner` as TLC interns the string where the parser
    /// meets it, so the interner's order is the one TLC's would have
    pub fn name(&self, interner: &Interner, text: &str) -> Name {
        interner.atom(text);
        self.0.borrow_mut().name(text)
    }

    /// The names recorded so far, for the resolved program to keep
    pub fn recorded(&self) -> Names {
        self.0.borrow().clone()
    }
}

/// A global operator: its index in [`Ops`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OpId(u32);

impl OpId {
    /// The operator at position `index` of an operator table
    ///
    /// # Panics
    ///
    /// Panics when `index` does not fit 32 bits, which no table the loader builds reaches
    pub fn from_index(index: usize) -> Self {
        OpId(u32::try_from(index).expect("more than u32::MAX operators"))
    }

    /// The operator's position in its table
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for OpId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "op{}", self.0)
    }
}

/// A state variable: its position in the program's variables, in declaration order
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VarId(u32);

impl VarId {
    /// The variable at position `index`
    ///
    /// # Panics
    ///
    /// Panics when `index` does not fit 32 bits
    pub fn from_index(index: usize) -> Self {
        VarId(u32::try_from(index).expect("more than u32::MAX variables"))
    }

    /// The variable's position in the state
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// The variable's slot in a state, below the slots an ENABLED's witness gives the variables
    /// it primes apart ([`FreshVar::slot`])
    pub fn slot(self) -> u32 {
        self.0
    }
}

/// A value the cfg gives a constant (`X = v`, or `X <- c` for a literal or a constant `c`):
/// its index in the program's constant table
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConstId(u32);

impl ConstId {
    /// The constant at position `index` of the constant table
    ///
    /// # Panics
    ///
    /// Panics when `index` does not fit 32 bits
    pub fn from_index(index: usize) -> Self {
        ConstId(u32::try_from(index).expect("more than u32::MAX cfg constants"))
    }

    /// The constant's position in its table
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A local name: the frame `depth` frames out from the innermost, and the slot in it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalSlot {
    pub depth: u32,
    pub idx: u32,
}

/// A literal the spec states
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Int(i64),
    Str(Name),
    Bool(bool),
}

/// The built-in operators of the standard modules, which engines compute natively
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinId {
    /// Check the arguments converted by a Java Bags method before its source body
    BagMethod(BagCheck),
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
    Java(JavaNative),
}

impl BuiltinId {
    /// The catalog identity of a built-in whose value can depend on evaluation order
    pub fn effect_source(self) -> Option<JavaOverride> {
        use JavaOverride as Id;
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

    /// Whether evaluating it may intern a string that is not among its arguments' and that
    /// `read` does not know from the parsed spec. TLC ranks each string as it interns it
    pub fn may_make_string(self, read: impl Fn(&str) -> bool) -> bool {
        match self {
            Self::Concat | Self::Tail | Self::SubSeq | Self::ToString | Self::DotDiGraph => true,
            Self::Java(j) => j.may_make_string(read),
            // TLC computes a definition that calls it at each use rather than at startup
            Self::TlcGet => false,
            Self::BagMethod(_)
            | Self::Plus
            | Self::Minus
            | Self::Times
            | Self::Div
            | Self::Mod
            | Self::Pow
            | Self::Lt
            | Self::Gt
            | Self::Le
            | Self::Ge
            | Self::Range
            | Self::Neg
            | Self::Nat
            | Self::IntSet
            | Self::Real
            | Self::Union
            | Self::Intersect
            | Self::SetMinus
            | Self::Subseteq
            | Self::Subset
            | Self::BigUnion
            | Self::Domain
            | Self::Boolean
            | Self::Strings
            | Self::Seq
            | Self::Len
            | Self::Append
            | Self::Head
            | Self::SelectSeq
            | Self::IsFiniteSet
            | Self::Cardinality
            | Self::Print
            | Self::PrintT
            | Self::Assert
            | Self::JavaTime
            | Self::TlcSet
            | Self::ColonGt
            | Self::AtAt
            | Self::Permutations
            | Self::SortSeq
            | Self::RandomElement
            | Self::Any
            | Self::TlcEval
            // the operator each of these applies is walked on its own
            | Self::FoldSet
            | Self::FoldFunction
            | Self::FoldSeq
            | Self::FoldFunctionOnSet
            | Self::FoldLeft
            | Self::FoldRight
            | Self::FoldLeftDomain
            | Self::FoldRightDomain
            | Self::Quantify
            | Self::SelectInSeq
            | Self::SelectInSubSeq
            | Self::SelectLastInSeq
            | Self::SelectLastInSubSeq
            | Self::RemoveFirstMatch
            | Self::FoldBag => false,
        }
    }

    /// Whether keeping its value across calls can hide an effect or a stale read
    pub fn impure(self) -> bool {
        matches!(self, Self::DotDiGraph) || self.effect_source().is_some_and(|id| !id.pure())
    }

    /// The built-in operator a name means, with its arity, when the name is one
    pub fn named(name: &str) -> Option<(BuiltinId, usize)> {
        Some(match name {
            "Nat" => (Self::Nat, 0),
            "Int" => (Self::IntSet, 0),
            "Real" => (Self::Real, 0),
            "BOOLEAN" => (Self::Boolean, 0),
            "STRING" => (Self::Strings, 0),
            "Seq" => (Self::Seq, 1),
            "Len" => (Self::Len, 1),
            "Append" => (Self::Append, 2),
            "Head" => (Self::Head, 1),
            "Tail" => (Self::Tail, 1),
            "SubSeq" => (Self::SubSeq, 3),
            "SelectSeq" => (Self::SelectSeq, 2),
            "IsFiniteSet" => (Self::IsFiniteSet, 1),
            "Cardinality" => (Self::Cardinality, 1),
            "Print" => (Self::Print, 2),
            "PrintT" => (Self::PrintT, 1),
            "Assert" => (Self::Assert, 2),
            "JavaTime" => (Self::JavaTime, 0),
            "TLCGet" => (Self::TlcGet, 1),
            "TLCSet" => (Self::TlcSet, 2),
            "Permutations" => (Self::Permutations, 1),
            "SortSeq" => (Self::SortSeq, 2),
            "RandomElement" => (Self::RandomElement, 1),
            "Any" => (Self::Any, 0),
            "ToString" => (Self::ToString, 1),
            "TLCEval" => (Self::TlcEval, 1),
            _ => return None,
        })
    }

    /// The built-in operator an infix symbol of the standard modules means
    pub fn infix(op: &str) -> Option<BuiltinId> {
        Some(match op {
            "+" => Self::Plus,
            "-" => Self::Minus,
            "*" => Self::Times,
            "\\div" => Self::Div,
            "%" => Self::Mod,
            "^" => Self::Pow,
            "<" => Self::Lt,
            ">" => Self::Gt,
            "<=" => Self::Le,
            ">=" => Self::Ge,
            ".." => Self::Range,
            "\\cup" => Self::Union,
            "\\cap" => Self::Intersect,
            "\\" => Self::SetMinus,
            "\\subseteq" => Self::Subseteq,
            "\\o" => Self::Concat,
            ":>" => Self::ColonGt,
            "@@" => Self::AtAt,
            _ => return None,
        })
    }
}

// the reference machine implements a subset of the catalog plus two projections of IOEnv
macro_rules! implemented {
    ($($op:ident),* $(,)?) => {
        /// The Java operations the reference machine computes natively
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum JavaNative {
            /// Read one field of IOEnv
            IoEnvField,
            /// Test for a field of IOEnv
            IoEnvHas,
            $(#[doc = concat!("Implementation of the catalog entry ", stringify!($op))]
            $op,)*
        }
        impl JavaNative {
            /// The catalog entry this operation computes
            pub fn id(self) -> JavaOverride {
                match self {
                    Self::IoEnvField | Self::IoEnvHas => JavaOverride::IoEnv,
                    $(Self::$op => JavaOverride::$op,)*
                }
            }
            fn implementation(id: JavaOverride) -> Option<Self> {
                match id {
                    $(JavaOverride::$op => Some(Self::$op),)*
                    _ => None,
                }
            }
        }
    };
}

implemented! {
    IoEnv,
    IoExec,
    IoEnvExec,
    IoExecTemplate,
    IoEnvExecTemplate,
    Serialize,
    Deserialize,
    Atoi,
    CsvWrite,
    CsvWriteRecord,
    CsvRead,
    CsvRecords,
    ToJson,
    ToJsonArray,
    ToJsonObject,
    JsonSerialize,
    JsonDeserialize,
    NdJsonSerialize,
    NdJsonDeserialize,
    ToCbor,
    FromCbor,
    CborSerialize,
    CborDeserialize,
    SvgElemToString,
    NodeOfRingNetwork,
    NodesOfDirectedMultiGraph,
    PointOnLine,
    ChiSquare,
    TlcModelValue,
    TlcGetOrDefault,
    SetToSeq,
    SetToSeqs,
    DyadicReduce,
    ConnectedComponents,
    CausalOrder,
    LongestCommonPrefix,
    IsABag,
    BagIn,
    CopiesIn,
    BagCardinality,
    BagCup,
    IsInjective,
    AntiFunction,
    AllSubSeqs,
    Contains,
    RemoveFirst,
    Suffixes,
    IsPrefix,
    AssertError,
    TlcDefer,
    TlcCache,
    TlcFp,
    PickSuccessor,
    Trace,
    CounterExample,
    ToTrace,
    Counts,
    IoSerialize,
    IoDeserialize,
    RandomSubset,
    RandomSetOfSubsets,
    RandomSubsetSet,
    And,
    Or,
    Xor,
    BitNot,
    BitShiftR,
    AreConnectedIn,
    KSubset,
    ReplaceFirstSubSeq,
    ReplaceAllSubSeqs,
}

impl JavaNative {
    /// The native operation and its arity for the Java method `module!op` that has no source
    /// fallback
    pub fn of(module: &str, op: &str) -> Option<(JavaNative, usize)> {
        let id = JavaOverride::lookup(module, op)?;
        if id.has_fallback() {
            return None;
        }
        Some((Self::implementation(id)?, id.operator().arity))
    }

    /// Whether TLC computes `module!name` in Java, directly and with no fallback, and the
    /// reference machine computes it natively
    pub fn overrides(module: &str, name: &str) -> bool {
        JavaOverride::lookup(module, name).is_some_and(|id| {
            id.direct() && !id.has_fallback() && Self::implementation(id).is_some()
        })
    }

    /// Whether any natively computed Java method has this unqualified name
    pub fn has_op_name(op: &str) -> bool {
        JavaOverride::ALL
            .iter()
            .any(|&id| id.operator().name == op && Self::implementation(id).is_some())
    }

    /// The module and operator name of the method, none for an IOEnv projection
    pub fn source(self) -> Option<(&'static str, &'static str)> {
        let op = self.id().operator();
        (!matches!(self, Self::IoEnvField | Self::IoEnvHas)).then_some((op.module, op.name))
    }

    /// The module-qualified operator name
    pub fn name(self) -> String {
        let op = self.id().operator();
        format!("{}!{}", op.module, op.name)
    }

    /// Whether it gives the record of `exitValue`, `stdout` and `stderr` the Java builds
    pub fn gives_result_record(self) -> bool {
        use JavaNative::*;
        matches!(
            self,
            IoExec | IoEnvExec | IoExecTemplate | IoEnvExecTemplate | Serialize | Deserialize
        )
    }

    /// Whether its value is the same wherever it is evaluated and it interns no new string:
    /// no effect, no read, no register, and a value of numbers, Booleans or the strings it
    /// was given
    pub fn same_everywhere(self) -> bool {
        self.reach() == OverrideEffect::Pure && !self.may_make_string(|_| false)
    }

    /// Whether TLC's Java may intern a string that is not among its arguments' and that `read`
    /// does not know from the parsed spec. An operator not shown here to make none may make one
    pub fn may_make_string(self, read: impl Fn(&str) -> bool) -> bool {
        use JavaNative::*;
        match self {
            Atoi | ToCbor | ChiSquare | SetToSeq | SetToSeqs | AllSubSeqs | AntiFunction
            | Contains | RemoveFirst | Suffixes | IsPrefix | IsABag | IsInjective | BagIn
            | CopiesIn | BagCardinality | BagCup | And | Or | Xor | BitNot | BitShiftR
            | KSubset => false,
            // their Java names record fields the text of their own module states too
            NodeOfRingNetwork | PointOnLine | DyadicReduce | ConnectedComponents
            | AreConnectedIn => false,
            // it interns the name of each option it looks up, whether or not the options have it
            NodesOfDirectedMultiGraph => {
                let sized = [
                    "view_width",
                    "view_height",
                    "algo",
                    "node_width",
                    "node_height",
                ];
                let layered = ["Sugiyama", "Eiglsperger"];
                !sized.into_iter().all(&read) || layered.into_iter().any(&read) && !read("layering")
            }
            _ => true,
        }
    }

    /// The effects and external dependencies that constrain evaluation order and reuse
    pub fn reach(self) -> OverrideEffect {
        self.id().operator().effect
    }

    /// The operator TLC computes in Java, where its `minLevel` is above constant
    pub fn level_op(self) -> Option<crate::level::JavaOp> {
        let (module, op) = self.source()?;
        crate::level::JavaOp::in_module(module, op)
    }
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
    /// Whether resolving this definition's body followed any cfg replacement or override
    pub uses_cfg_replace: bool,
    /// Whether this definition reaches itself, directly or through its LET group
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
    /// Leading arguments added by lowering (such as `$use` or instance parameters) that were not
    /// written at the call site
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
    Temporal(Temporal, Vec<Expr>),
}

impl ExprKind {
    /// Calls `f` on each direct subexpression
    pub fn each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        let bind = |b: &'a Bind, f: &mut dyn FnMut(&'a Expr)| f(&b.set);
        match self {
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::OpRef(_) => {}
            ExprKind::Lambda(l) => f(&l.body),
            ExprKind::Fresh(v) => f(&v.sub),
            ExprKind::Prime(x)
            | ExprKind::Label(x)
            | ExprKind::Not(x)
            | ExprKind::Field(x, _)
            | ExprKind::Unchanged(x)
            | ExprKind::Enabled(x) => f(x),
            ExprKind::Call(_, xs)
            | ExprKind::CallLocal(_, xs)
            | ExprKind::Builtin(_, xs)
            | ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs)
            | ExprKind::Temporal(_, xs) => xs.iter().for_each(f),
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::Eq(a, b)
            | ExprKind::Neq(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b)
            | ExprKind::FuncSet(a, b)
            | ExprKind::SquareAct(a, b)
            | ExprKind::AngleAct(a, b)
            | ExprKind::Compose(a, b) => {
                f(a);
                f(b);
            }
            ExprKind::If(c, a, b) => {
                f(c);
                f(a);
                f(b);
            }
            ExprKind::Case(arms, other) => {
                for (p, e) in arms {
                    f(p);
                    f(e);
                }
                if let Some(o) = other {
                    f(o);
                }
            }
            ExprKind::Let(g, body) => {
                for d in &g.defs {
                    f(&d.body);
                }
                f(body);
            }
            ExprKind::Quant(_, bs, body)
            | ExprKind::FuncCons(bs, body)
            | ExprKind::SetMap(body, bs) => {
                for b in bs {
                    bind(b, f);
                }
                f(body);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                bind(b, f);
                f(body);
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().for_each(|(_, e)| f(e)),
            ExprKind::Except(g, ups) => {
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
            ExprKind::App(g, args) => {
                f(g);
                args.iter().for_each(f);
            }
        }
    }

    /// Calls `f` on each direct subexpression mutably; the body of a LAMBDA another node
    /// shares is left as it is
    pub fn each_child_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        match self {
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Local(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::OpRef(_) => {}
            ExprKind::Lambda(l) => {
                if let Some(l) = Arc::get_mut(l) {
                    f(&mut l.body);
                }
            }
            ExprKind::Fresh(v) => f(&mut v.sub),
            ExprKind::Prime(x)
            | ExprKind::Label(x)
            | ExprKind::Not(x)
            | ExprKind::Field(x, _)
            | ExprKind::Unchanged(x)
            | ExprKind::Enabled(x) => f(x),
            ExprKind::Call(_, xs)
            | ExprKind::CallLocal(_, xs)
            | ExprKind::Builtin(_, xs)
            | ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs)
            | ExprKind::Temporal(_, xs) => xs.iter_mut().for_each(f),
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::Eq(a, b)
            | ExprKind::Neq(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b)
            | ExprKind::FuncSet(a, b)
            | ExprKind::SquareAct(a, b)
            | ExprKind::AngleAct(a, b)
            | ExprKind::Compose(a, b) => {
                f(a);
                f(b);
            }
            ExprKind::If(c, a, b) => {
                f(c);
                f(a);
                f(b);
            }
            ExprKind::Case(arms, other) => {
                for (p, e) in arms {
                    f(p);
                    f(e);
                }
                if let Some(o) = other {
                    f(o);
                }
            }
            ExprKind::Let(g, body) => {
                for d in &mut g.defs {
                    f(&mut d.body);
                }
                f(body);
            }
            ExprKind::Quant(_, bs, body)
            | ExprKind::FuncCons(bs, body)
            | ExprKind::SetMap(body, bs) => {
                for b in bs {
                    f(&mut b.set);
                }
                f(body);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                f(&mut b.set);
                f(body);
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter_mut().for_each(|(_, e)| f(e)),
            ExprKind::Except(g, ups) => {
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
            ExprKind::App(g, args) => {
                f(g);
                args.iter_mut().for_each(f);
            }
        }
    }
}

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
    /// Whether this operator was written in a bundled standard or library module, some of whose
    /// operators TLC computes in Java rather than unfolding in `processConfigProps`
    pub library: bool,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nodes_stated_alike_keep_distinct_ids() {
        let a = Expr::bool(true);
        let b = Expr::bool(true);
        assert_ne!(a.id(), b.id());
        let boxed = Box::new(a);
        let id = boxed.id();
        let moved = *boxed;
        assert_eq!(moved.id(), id, "moving a node keeps its identity");
    }

    #[test]
    fn a_speculative_run_numbers_its_nodes_apart_from_the_checks() {
        let before = Expr::bool(true).id().get();
        let (speculative, nested) = IdSpace::Speculative.enter(|| {
            let id = Expr::bool(true).id().get();
            // a thread the run spawns takes its numbering
            let space = IdSpace::current();
            let nested = std::thread::spawn(move || space.enter(|| Expr::bool(true).id().get()))
                .join()
                .unwrap();
            (id, nested)
        });
        let after = Expr::bool(true).id().get();
        assert_eq!(IdSpace::current(), IdSpace::Check);
        for id in [speculative, nested] {
            assert!(id >= IdSpace::SPECULATIVE_BIT, "{id:#x}");
        }
        assert_ne!(speculative, nested);
        assert!(before < IdSpace::SPECULATIVE_BIT && after < IdSpace::SPECULATIVE_BIT);
        assert!(after > before, "{before} then {after}");
    }

    #[test]
    fn op_table_indexes_by_id_in_push_order() {
        let mut ops = Ops::default();
        let def = |name: &str| OpDef {
            name: name.into(),
            literal_body: false,
            written_operands: Some(0),
            params: vec![],
            body: Expr::bool(false),
            constant: true,
            startup: Startup::PerUse,
            startup_reads_state: false,
            least_level: 0,
            read_once: vec![],
            uses_cfg_replace: false,
            recursive: false,
            library: false,
            rec_fn: false,
            rec_dom_owner: None,
        };
        let a = ops.push(def("A"));
        let b = ops.push(def("B"));
        assert_eq!((a.index(), b.index()), (0, 1));
        assert_eq!(ops[b].name, "B");
        let names: Vec<_> = ops.iter().map(|(id, op)| (id, op.name.as_str())).collect();
        assert_eq!(names, vec![(a, "A"), (b, "B")]);
    }

    #[test]
    fn java_ops_map_to_their_catalog_entries() {
        let (op, arity) = JavaNative::of("IOUtils", "IOExec").expect("IOExec is native");
        assert_eq!(op, JavaNative::IoExec);
        assert_eq!(op.id(), JavaOverride::IoExec);
        assert_eq!(arity, op.id().operator().arity);
        assert_eq!(JavaNative::IoEnvField.id(), JavaOverride::IoEnv);
        assert_eq!(JavaNative::IoEnvField.source(), None);
        assert_eq!(JavaNative::IoExec.name(), "IOUtils!IOExec");
    }

    #[test]
    fn builtin_names_and_infix_symbols_resolve() {
        assert_eq!(BuiltinId::named("Len"), Some((BuiltinId::Len, 1)));
        assert_eq!(BuiltinId::named("Frobnicate"), None);
        assert_eq!(BuiltinId::infix("\\o"), Some(BuiltinId::Concat));
        assert!(BuiltinId::Print.impure());
        assert!(!BuiltinId::Plus.impure());
    }

    #[test]
    #[should_panic(expected = "Expr::with_reference")]
    fn expr_new_rejects_local_reference() {
        let _ = Expr::new(ExprKind::Local(LocalSlot { depth: 0, idx: 0 }));
    }

    #[test]
    #[should_panic(expected = "Expr::with_reference")]
    fn expr_new_rejects_call_reference() {
        let _ = Expr::new(ExprKind::Call(OpId::from_index(0), Vec::new()));
    }

    #[test]
    #[should_panic(expected = "Expr::with_reference")]
    fn expr_new_rejects_call_local_reference() {
        let _ = Expr::new(ExprKind::CallLocal(
            LocalSlot { depth: 0, idx: 0 },
            Vec::new(),
        ));
    }

    #[test]
    #[should_panic(expected = "only accepts Call, CallLocal, or Local")]
    fn expr_with_reference_rejects_non_reference() {
        let _ = Expr::with_reference(ExprKind::Lit(Literal::Bool(true)), Reference::direct());
    }
}
