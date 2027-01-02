//! The operators an engine computes natively: the standard modules' and TLC's Java ones

use crate::overrides::{BagCheck, JavaOverride, OverrideEffect};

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
    /// The Java method TLC computes it with, for one whose operands the table of Java calls
    /// may check
    pub fn java_method(self) -> Option<JavaOverride> {
        use JavaOverride as Id;
        Some(match self {
            Self::Java(j) => j.id(),
            Self::BagMethod(check) => check.method(),
            Self::Cardinality => Id::Cardinality,
            Self::SelectSeq => Id::SelectSeq,
            Self::SortSeq => Id::SortSeq,
            Self::FoldSet => Id::FoldSet,
            Self::Quantify => Id::Quantify,
            Self::FoldFunction => Id::FoldFunction,
            Self::FoldFunctionOnSet => Id::FoldFunctionOnSet,
            Self::FoldSeq => Id::FoldSeq,
            Self::FoldLeft => Id::FoldLeft,
            Self::FoldRight => Id::FoldRight,
            Self::FoldLeftDomain => Id::FoldLeftDomain,
            Self::FoldRightDomain => Id::FoldRightDomain,
            Self::FoldBag => Id::FoldBag,
            Self::SelectInSeq => Id::SelectInSeq,
            Self::SelectInSubSeq => Id::SelectInSubSeq,
            Self::SelectLastInSeq => Id::SelectLastInSeq,
            Self::SelectLastInSubSeq => Id::SelectLastInSubSeq,
            Self::RemoveFirstMatch => Id::RemoveFirstMatch,
            Self::DotDiGraph => Id::DotDiGraph,
            _ => return None,
        })
    }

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
        self.facts().observes_run()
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
    IsStronglyConnected,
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
    UndirectedAreConnectedIn,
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

    /// Whether TLC's Java may intern a string that is not among its arguments' and that `read`
    /// does not know from the parsed spec. An operator not shown here to make none may make one,
    /// and the first call of any IOUtils method interns the whole environment
    pub fn may_make_string(self, read: impl Fn(&str) -> bool) -> bool {
        use JavaNative::*;
        if self.id().environment_init().is_some() {
            return true;
        }
        match self {
            ToCbor | ChiSquare | SetToSeq | SetToSeqs | AllSubSeqs | AntiFunction | Contains
            | RemoveFirst | Suffixes | IsPrefix | IsABag | IsInjective | BagIn | CopiesIn
            | BagCardinality | BagCup | And | Or | Xor | BitNot | BitShiftR | KSubset => false,
            // their Java names record fields the text of their own module states too
            NodeOfRingNetwork
            | PointOnLine
            | DyadicReduce
            | ConnectedComponents
            | IsStronglyConnected
            | AreConnectedIn
            | UndirectedAreConnectedIn => false,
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
}
