//! Java bindings for declarations after SANY scope resolution and module ownership checks
//!
//! Pass the original declaration, not its name at a call site or the importing module.
//! A local CommunityModules file has the same Java bindings as the bundled file. A
//! different module with an identically named operator does not. The loader remains
//! responsible for rejecting modified standard copies and checking source equivalence
//! before optimizing any TLA+ wrapper

mod signatures;

use std::path::PathBuf;
use warpspec_syntax::lower::canonical_name;

use crate::{DeclId, JvmProperties, shadow};

/// Intrinsic effect, in addition to the effects of evaluated arguments and callbacks
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverrideEffect {
    /// Computes a value from its inputs
    Pure,
    /// Reads a file, the environment or the clock
    Read,
    /// Writes a file or prints output
    Write,
    /// Runs a process that can read or change external state
    Process,
    /// Creates a model value visible to later decoders
    Names,
    /// Reads or changes TLC registers
    Registers,
    /// Depends on the run, worker, trace or current evaluation context
    State,
    /// Consumes random draws
    Random,
}

impl OverrideEffect {
    /// Whether evaluation needs permission to change the outside world
    pub const fn requires_permission(self) -> bool {
        matches!(self, Self::Write | Self::Process)
    }
}

/// Why an engine must decline an evaluation it cannot reproduce
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unsupported {
    /// The result exposes Java exception text
    ExceptionText,
    /// The result depends on Java hash map traversal
    HashOrder,
    /// The result needs a Java library or value representation not modeled here
    JavaClass,
    /// TLC looks up and evaluates a definition by name
    DynamicDefinition,
}

/// Evaluation requirements independent of an engine's implementation
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverrideSupport {
    /// No additional restriction beyond the operator's effect
    Available,
    /// Requires an engine that can reproduce the indicated behavior for these inputs
    Conditional(Unsupported),
    /// Neither engine implements this Java behavior
    Refused(Unsupported),
}

// only @TLAPlusOperator checks the Java parameter count before installing a method
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Binding {
    Method,
    Operator,
    Evaluation,
    Wrapper,
}

/// Canonical operator metadata, indexed by a closed JavaOverride identity
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Operator {
    /// Module that supplies the binding, including methods for inherited declarations
    pub module: &'static str,
    /// SANY operator name
    pub name: &'static str,
    /// Number of TLA+ parameters, not the reflective evaluation callback signature
    pub arity: usize,
    /// Effect of the operator itself
    pub effect: OverrideEffect,
    binding: Binding,
}

macro_rules! catalog {
    ($($module:literal { $($id:ident: $name:literal, $arity:literal, $effect:ident, $binding:ident;)+ })+) => {
        /// A Java binding or a source wrapper recognized by an engine
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        pub enum JavaOverride {
            $($(#[doc = concat!("Operator `", $module, "!", $name, "`")]
                $id,)+)+
        }

        impl JavaOverride {
            /// Every catalog identity, including wrappers that are not Java methods
            pub const ALL: &'static [Self] = &[$($(Self::$id,)+)+];

            /// Looks up a declaration by origin and name, including lowered symbol spellings
            pub fn lookup(module: &str, name: &str) -> Option<Self> {
                match (module, canonical_name(name).unwrap_or(name)) {
                    $($(($module, $name) => Some(Self::$id),)+)+
                    _ => None,
                }
            }

            /// The single catalog row for this identity
            pub const fn operator(self) -> &'static Operator {
                match self {
                    $($(Self::$id => &Operator {
                        module: $module, name: $name, arity: $arity,
                        effect: OverrideEffect::$effect, binding: Binding::$binding,
                    },)+)+
                }
            }
        }
    };
}

catalog! {
    "Naturals" {
        Nat: "Nat", 0, Pure, Method;
        NatAdd: "+", 2, Pure, Method;
        NatSub: "-", 2, Pure, Method;
        NatMul: "*", 2, Pure, Method;
        NatLt: "<", 2, Pure, Method;
        NatLe: "\\leq", 2, Pure, Method;
        NatGt: ">", 2, Pure, Method;
        NatGe: "\\geq", 2, Pure, Method;
        NatRange: "..", 2, Pure, Method;
        NatDiv: "\\div", 2, Pure, Method;
        NatMod: "%", 2, Pure, Method;
        NatPow: "^", 2, Pure, Method;
    }
    "Integers" {
        Int: "Int", 0, Pure, Method;
        IntNat: "Nat", 0, Pure, Method;
        IntAdd: "+", 2, Pure, Method;
        IntSub: "-", 2, Pure, Method;
        IntMul: "*", 2, Pure, Method;
        IntLt: "<", 2, Pure, Method;
        IntLe: "\\leq", 2, Pure, Method;
        IntGt: ">", 2, Pure, Method;
        IntGe: "\\geq", 2, Pure, Method;
        IntRange: "..", 2, Pure, Method;
        IntNeg: "-.", 1, Pure, Method;
        IntDiv: "\\div", 2, Pure, Method;
        IntMod: "%", 2, Pure, Method;
        IntPow: "^", 2, Pure, Method;
    }
    "Sequences" {
        Seq: "Seq", 1, Pure, Method;
        Len: "Len", 1, Pure, Method;
        Head: "Head", 1, Pure, Method;
        Tail: "Tail", 1, Pure, Method;
        Append: "Append", 2, Pure, Method;
        Concat: "\\o", 2, Pure, Method;
        SubSeq: "SubSeq", 3, Pure, Method;
        SelectSeq: "SelectSeq", 2, Pure, Method;
    }
    "FiniteSets" {
        IsFiniteSet: "IsFiniteSet", 1, Pure, Method;
        Cardinality: "Cardinality", 1, Pure, Method;
    }
    "TLC" {
        Print: "Print", 2, Write, Method;
        PrintT: "PrintT", 1, Write, Method;
        ToString: "ToString", 1, Pure, Method;
        Assert: "Assert", 2, Pure, Method;
        JavaTime: "JavaTime", 0, Read, Method;
        MakeFcn: ":>", 2, Pure, Method;
        CombineFcn: "@@", 2, Pure, Method;
        SortSeq: "SortSeq", 2, Pure, Method;
        Permutations: "Permutations", 1, Pure, Method;
        RandomElement: "RandomElement", 1, Random, Method;
        Any: "Any", 0, Pure, Method;
        TlcGet: "TLCGet", 1, Registers, Evaluation;
        TlcSet: "TLCSet", 2, Registers, Operator;
        TlcEval: "TLCEval", 1, Pure, Evaluation;
    }
    "TLCExt" {
        AssertError: "AssertError", 2, Pure, Evaluation;
        PickSuccessor: "PickSuccessor", 1, State, Evaluation;
        ToTrace: "ToTrace", 1, Pure, Operator;
        CounterExample: "CounterExample", 0, State, Evaluation;
        Trace: "Trace", 0, State, Evaluation;
        TlcDefer: "TLCDefer", 1, State, Evaluation;
        TlcNoOp: "TLCNoOp", 1, Pure, Operator;
        TlcModelValue: "TLCModelValue", 1, Names, Operator;
        TlcCache: "TLCCache", 2, State, Evaluation;
        TlcFp: "TLCFP", 1, State, Operator;
        TlcEvalDefinition: "TLCEvalDefinition", 1, State, Evaluation;
        TlcGetOrDefault: "TLCGetOrDefault", 2, Registers, Operator;
        TlcGetAndSet: "TLCGetAndSet", 4, Registers, Wrapper;
    }
    // TLC loads its Strings class into the root table, so `STRING` on the right of a `<-` is
    // this method, not a value
    "Strings" { Strings: "STRING", 0, Pure, Method; }
    "AnySet" { AnySet: "ANY", 0, Pure, Method; }
    "Bags" {
        EmptyBag: "EmptyBag", 0, Pure, Method;
        IsABag: "IsABag", 1, Pure, Method;
        BagCardinality: "BagCardinality", 1, Pure, Method;
        BagIn: "BagIn", 2, Pure, Method;
        CopiesIn: "CopiesIn", 2, Pure, Method;
        BagCup: "\\oplus", 2, Pure, Method;
        BagDiff: "\\ominus", 2, Pure, Method;
        BagUnion: "BagUnion", 1, Pure, Method;
        SubBagEq: "\\sqsubseteq", 2, Pure, Method;
        BagOfAll: "BagOfAll", 2, Pure, Method;
        BagToSet: "BagToSet", 1, Pure, Method;
        SetToBag: "SetToBag", 1, Pure, Method;
    }
    "BagsExt" { FoldBag: "FoldBag", 3, Pure, Operator; }
    "Bitwise" {
        And: "And", 4, Pure, Operator;
        Or: "Or", 4, Pure, Operator;
        Xor: "Xor", 4, Pure, Operator;
        BitAnd: "&", 2, Pure, Wrapper;
        BitOr: "|", 2, Pure, Wrapper;
        BitXor: "^^", 2, Pure, Wrapper;
        BitNot: "Not", 1, Pure, Operator;
        BitShiftR: "shiftR", 2, Pure, Operator;
    }
    "CBOR" {
        ToCbor: "ToCBOR", 1, Pure, Operator;
        FromCbor: "FromCBOR", 1, State, Operator;
        CborSerialize: "CBORSerialize", 2, Write, Operator;
        CborDeserialize: "CBORDeserialize", 1, Read, Operator;
    }
    "CSV" {
        CsvWrite: "CSVWrite", 3, Write, Operator;
        CsvWriteRecord: "CSVWriteRecord", 4, Write, Operator;
        CsvRead: "CSVRead", 3, Read, Operator;
        CsvRecords: "CSVRecords", 1, Read, Operator;
    }
    "Combinatorics" {
        Factorial: "factorial", 1, Pure, Operator;
        Choose: "choose", 2, Pure, Operator;
    }
    "DyadicRationals" { DyadicReduce: "Reduce", 1, Pure, Operator; }
    "FiniteSetsExt" {
        Quantify: "Quantify", 2, Pure, Operator;
        KSubset: "kSubset", 2, Pure, Operator;
        FoldSet: "FoldSet", 3, Pure, Operator;
    }
    "Functions" {
        IsInjective: "IsInjective", 1, Pure, Operator;
        AntiFunction: "AntiFunction", 1, Pure, Operator;
        FoldFunction: "FoldFunction", 3, Pure, Operator;
        FoldFunctionOnSet: "FoldFunctionOnSet", 4, Pure, Operator;
        Range: "Range", 1, Pure, Wrapper;
    }
    "GraphViz" { DotDiGraph: "DotDiGraph", 3, State, Operator; }
    "Graphs" {
        SimplePath: "SimplePath", 1, Pure, Operator;
        AreConnectedIn: "AreConnectedIn", 3, Pure, Operator;
        IsStronglyConnected: "IsStronglyConnected", 1, Pure, Operator;
    }
    "IOUtils" {
        IoEnv: "IOEnv", 0, Read, Operator;
        IoExec: "IOExec", 1, Process, Operator;
        IoEnvExec: "IOEnvExec", 2, Process, Operator;
        IoExecTemplate: "IOExecTemplate", 2, Process, Operator;
        IoEnvExecTemplate: "IOEnvExecTemplate", 3, Process, Operator;
        Serialize: "Serialize", 3, Write, Evaluation;
        Deserialize: "Deserialize", 2, Read, Evaluation;
        IoSerialize: "IOSerialize", 3, Write, Operator;
        IoDeserialize: "IODeserialize", 2, Read, Operator;
        Atoi: "atoi", 1, Pure, Operator;
    }
    "Json" {
        ToJson: "ToJson", 1, Pure, Operator;
        ToJsonArray: "ToJsonArray", 1, Pure, Operator;
        ToJsonObject: "ToJsonObject", 1, Pure, Operator;
        JsonSerialize: "JsonSerialize", 2, Write, Operator;
        JsonDeserialize: "JsonDeserialize", 1, Read, Operator;
        NdJsonSerialize: "ndJsonSerialize", 2, Write, Operator;
        NdJsonDeserialize: "ndJsonDeserialize", 1, Read, Operator;
    }
    "Randomization" {
        RandomSubset: "RandomSubset", 2, Random, Method;
        RandomSetOfSubsets: "RandomSetOfSubsets", 3, Random, Method;
        RandomSubsetSet: "RandomSubsetSet", 3, Random, Method;
        TestRandomSetOfSubsets: "TestRandomSetOfSubsets", 3, Random, Wrapper;
        RandomSetOfSubsetsSet: "RandomSetOfSubsetsSet", 4, Random, Wrapper;
    }
    "SVG" {
        SvgElemToString: "SVGElemToString", 1, Pure, Operator;
        SvgSerialize: "SVGSerialize", 3, Write, Wrapper;
        NodeOfRingNetwork: "NodeOfRingNetwork", 5, Pure, Operator;
        NodesOfDirectedMultiGraph: "NodesOfDirectedMultiGraph", 3, Pure, Operator;
        PointOnLine: "PointOnLine", 3, Pure, Operator;
    }
    "SequencesExt" {
        SetToSeq: "SetToSeq", 1, Pure, Operator;
        SetToSeqs: "SetToSeqs", 1, Pure, Operator;
        Contains: "Contains", 2, Pure, Operator;
        LongestCommonPrefix: "LongestCommonPrefix", 1, Pure, Operator;
        FoldSeq: "FoldSeq", 3, Pure, Operator;
        FoldLeft: "FoldLeft", 3, Pure, Operator;
        FoldRight: "FoldRight", 3, Pure, Operator;
        FoldLeftDomain: "FoldLeftDomain", 3, Pure, Operator;
        FoldRightDomain: "FoldRightDomain", 3, Pure, Operator;
        IsPrefix: "IsPrefix", 2, Pure, Operator;
        SelectInSeq: "SelectInSeq", 2, Pure, Operator;
        SelectInSubSeq: "SelectInSubSeq", 4, Pure, Operator;
        SelectLastInSeq: "SelectLastInSeq", 2, Pure, Operator;
        SelectLastInSubSeq: "SelectLastInSubSeq", 4, Pure, Operator;
        RemoveFirst: "RemoveFirst", 2, Pure, Operator;
        RemoveFirstMatch: "RemoveFirstMatch", 2, Pure, Operator;
        ReplaceFirstSubSeq: "ReplaceFirstSubSeq", 3, Pure, Evaluation;
        ReplaceAllSubSeqs: "ReplaceAllSubSeqs", 3, Pure, Evaluation;
        Suffixes: "Suffixes", 1, Pure, Operator;
        AllSubSeqs: "AllSubSeqs", 1, Pure, Operator;
    }
    "ShiViz" {
        Host: "Host", 0, State, Wrapper;
        Clock: "Clock", 0, State, Wrapper;
    }
    "Statistics" { ChiSquare: "ChiSquare", 3, Pure, Operator; }
    "TransitiveClosure" { Warshall: "Warshall", 1, Pure, Method; }
    "UndirectedGraphs" {
        UndirectedSimplePath: "SimplePath", 1, Pure, Operator;
        UndirectedAreConnectedIn: "AreConnectedIn", 3, Pure, Operator;
        ConnectedComponents: "ConnectedComponents", 1, Pure, Operator;
    }
    "VectorClocks" { CausalOrder: "CausalOrder", 4, Pure, Operator; }
    "_JsonTrace" { JsonState: "_TLCState", 1, State, Evaluation; }
    "_Possible" { Counts: "_Counts", 0, Registers, Operator; }
    "_TLCTrace" {
        TraceSerialize: "_TLCTraceSerialize", 2, Write, Operator;
        TraceDeserialize: "_TLCTraceDeserialize", 1, Read, Operator;
        TraceState: "_TLCState", 1, State, Evaluation;
    }
}

impl JavaOverride {
    /// The Java method TLC installs, as its error messages print it after `public static `;
    /// none for a binding no `<-` reaches with another number of arguments
    pub const fn java_method(self) -> Option<&'static str> {
        Some(match self {
            Self::Nat => "tlc2.value.impl.Value tlc2.module.Integers.Nat()",
            Self::NatAdd => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::NatSub => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Minus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::NatMul => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Times(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::NatLt => {
                "tlc2.value.IBoolValue tlc2.module.Integers.LT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::NatLe => {
                "tlc2.value.IBoolValue tlc2.module.Integers.LE(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::NatGt => {
                "tlc2.value.impl.BoolValue tlc2.module.Integers.GT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::NatGe => {
                "tlc2.value.IBoolValue tlc2.module.Integers.GEQ(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::NatRange => {
                "tlc2.value.impl.IntervalValue tlc2.module.Integers.DotDot(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::NatDiv => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Divide(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::NatMod => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Mod(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::NatPow => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Expt(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::Int => "tlc2.value.impl.Value tlc2.module.Integers.Int()",
            Self::IntNat => "tlc2.value.impl.Value tlc2.module.Integers.Nat()",
            Self::IntAdd => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Plus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::IntSub => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Minus(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::IntMul => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Times(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::IntLt => {
                "tlc2.value.IBoolValue tlc2.module.Integers.LT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::IntLe => {
                "tlc2.value.IBoolValue tlc2.module.Integers.LE(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::IntGt => {
                "tlc2.value.impl.BoolValue tlc2.module.Integers.GT(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::IntGe => {
                "tlc2.value.IBoolValue tlc2.module.Integers.GEQ(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::IntRange => {
                "tlc2.value.impl.IntervalValue tlc2.module.Integers.DotDot(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::IntNeg => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Neg(tlc2.value.impl.IntValue)"
            }
            Self::IntDiv => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Divide(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::IntMod => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Mod(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::IntPow => {
                "tlc2.value.impl.IntValue tlc2.module.Integers.Expt(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
            }
            Self::Seq => "tlc2.value.impl.Value tlc2.module.Sequences.Seq(tlc2.value.impl.Value)",
            Self::Len => {
                "tlc2.value.impl.IntValue tlc2.module.Sequences.Len(tlc2.value.impl.Value)"
            }
            Self::Head => "tlc2.value.impl.Value tlc2.module.Sequences.Head(tlc2.value.impl.Value)",
            Self::Tail => "tlc2.value.impl.Value tlc2.module.Sequences.Tail(tlc2.value.impl.Value)",
            Self::Append => {
                "tlc2.value.impl.Value tlc2.module.Sequences.Append(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::Concat => {
                "tlc2.value.impl.Value tlc2.module.Sequences.Concat(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::SubSeq => {
                "tlc2.value.impl.Value tlc2.module.Sequences.SubSeq(tlc2.value.impl.Value,tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::SelectSeq => {
                "tlc2.value.impl.Value tlc2.module.Sequences.SelectSeq(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::IsFiniteSet => {
                "tlc2.value.IBoolValue tlc2.module.FiniteSets.IsFiniteSet(tlc2.value.impl.Value)"
            }
            Self::Cardinality => {
                "tlc2.value.impl.IntValue tlc2.module.FiniteSets.Cardinality(tlc2.value.impl.Value)"
            }
            Self::Print => {
                "tlc2.value.impl.Value tlc2.module.TLC.Print(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::PrintT => "tlc2.value.impl.Value tlc2.module.TLC.PrintT(tlc2.value.impl.Value)",
            Self::ToString => {
                "tlc2.value.impl.Value tlc2.module.TLC.ToString(tlc2.value.impl.Value)"
            }
            Self::Assert => {
                "tlc2.value.impl.Value tlc2.module.TLC.Assert(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::JavaTime => "tlc2.value.impl.Value tlc2.module.TLC.JavaTime()",
            Self::MakeFcn => {
                "tlc2.value.impl.Value tlc2.module.TLC.MakeFcn(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::CombineFcn => {
                "tlc2.value.impl.Value tlc2.module.TLC.CombineFcn(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::SortSeq => {
                "tlc2.value.impl.Value tlc2.module.TLC.SortSeq(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::Permutations => {
                "tlc2.value.impl.Value tlc2.module.TLC.Permutations(tlc2.value.impl.Value)"
            }
            Self::RandomElement => {
                "tlc2.value.impl.Value tlc2.module.TLC.RandomElement(tlc2.value.impl.Value)"
            }
            Self::Any => "tlc2.value.impl.Value tlc2.module.TLC.Any()",
            Self::Strings => "tlc2.value.impl.Value tlc2.module.Strings.STRING()",
            Self::EmptyBag => "tlc2.value.impl.Value tlc2.module.Bags.EmptyBag()",
            Self::IsABag => "tlc2.value.IBoolValue tlc2.module.Bags.IsABag(tlc2.value.impl.Value)",
            Self::BagCardinality => {
                "tlc2.value.impl.IntValue tlc2.module.Bags.BagCardinality(tlc2.value.impl.Value)"
            }
            Self::BagIn => {
                "tlc2.value.IBoolValue tlc2.module.Bags.BagIn(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::CopiesIn => {
                "tlc2.value.impl.IntValue tlc2.module.Bags.CopiesIn(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::BagCup => {
                "tlc2.value.impl.Value tlc2.module.Bags.BagCup(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::BagDiff => {
                "tlc2.value.impl.Value tlc2.module.Bags.BagDiff(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::BagUnion => {
                "tlc2.value.impl.Value tlc2.module.Bags.BagUnion(tlc2.value.impl.Value)"
            }
            Self::SubBagEq => {
                "tlc2.value.IBoolValue tlc2.module.Bags.SqSubseteq(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::BagOfAll => {
                "tlc2.value.impl.Value tlc2.module.Bags.BagOfAll(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::BagToSet => {
                "tlc2.value.impl.Value tlc2.module.Bags.BagToSet(tlc2.value.impl.Value)"
            }
            Self::SetToBag => {
                "tlc2.value.impl.Value tlc2.module.Bags.SetToBag(tlc2.value.impl.Value)"
            }
            Self::RandomSubset => {
                "tlc2.value.impl.Value tlc2.module.Randomization.RandomSubset(tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            Self::RandomSetOfSubsets => {
                "tlc2.value.impl.Value tlc2.module.Randomization.RandomSetOfSubsets(tlc2.value.impl.Value,tlc2.value.impl.Value,tlc2.value.impl.Value)"
            }
            _ => return None,
        })
    }

    /// How TLC prints the method value it holds for a name a `<-` replaced by this Java method,
    /// as a cfg check that finds it in a field's place reports it; none for a method whose
    /// signature the catalog does not record
    pub fn method_value(self) -> Option<String> {
        let method = match self {
            // TLC binds Trace as an evaluation method, whose signature only its method value shows
            Self::Trace => {
                "tlc2.value.impl.TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel) throws java.io.IOException"
            }
            // TLC's fingerprint method is synchronized, which its method value shows
            Self::TlcFp => {
                "synchronized tlc2.value.impl.IntValue tlc2.module.TLCExt.tlcFingerprint(tlc2.value.impl.Value)"
            }
            _ => match self.java_method() {
                Some(method) => method,
                None => {
                    let method = signatures::shown(self)?;
                    return Some(format!("<Java Method: public static {method}>"));
                }
            },
        };
        Some(format!("<Java Method: public static {method}>"))
    }

    /// The error TLC stops with when a `<-` puts this Java method where `given` arguments are
    /// applied, after evaluating them: the method handle refuses the call
    pub fn arity_error(self, given: usize) -> Option<String> {
        let method = self.java_method()?;
        let detail = match (self.operator().arity, given) {
            (0, _) => "cannot convert MethodHandle()Value to (Value[])Value".to_owned(),
            (_, 0) => {
                let ret = method.split(' ').next()?;
                let ret = ret.rsplit('.').next()?;
                format!("handle's method type (IValue[]){ret} but found ()Value")
            }
            (k, _) => format!("array is not of length {k}"),
        };
        Some(format!(
            "Attempted to apply the operator overridden by the Java method\npublic static {method},\nbut it produced the following error:\n{detail}"
        ))
    }
}

/// Point at which the JVM first enters IOUtils and interns its environment
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvironmentInit {
    /// An Evaluation callback receives expressions and calls Tool.eval itself
    BeforeArguments,
    /// A TLAPlusOperator method receives already evaluated values
    AfterArguments,
}

impl JavaOverride {
    /// When calling this override initializes IOUtils, if it does
    pub fn environment_init(self) -> Option<EnvironmentInit> {
        match (self.operator().module, self.operator().binding) {
            ("IOUtils", Binding::Evaluation) => Some(EnvironmentInit::BeforeArguments),
            ("IOUtils", Binding::Operator) => Some(EnvironmentInit::AfterArguments),
            _ => None,
        }
    }

    /// Whether the Java callback can request evaluation of the TLA+ body
    pub const fn has_fallback(self) -> bool {
        matches!(self, Self::ReplaceFirstSubSeq | Self::ReplaceAllSubSeqs)
    }

    /// Direct helper behind a bundled bitwise infix definition
    pub const fn wrapper_helper(self) -> Option<Self> {
        match self {
            Self::BitAnd => Some(Self::And),
            Self::BitOr => Some(Self::Or),
            Self::BitXor => Some(Self::Xor),
            _ => None,
        }
    }

    /// Looks up the qualified name carried by a lowered Java call
    pub fn qualified(name: &str) -> Option<Self> {
        let (module, name) = name.split_once('!')?;
        Self::lookup(module, name)
    }

    /// Whether TLC replaces the definition itself, rather than a helper it calls
    pub const fn direct(self) -> bool {
        !matches!(self.operator().binding, Binding::Wrapper)
    }

    /// The least level TLC gives a call of this method whatever its arguments, the `minLevel`
    /// its annotation declares, where that is above constant
    pub const fn min_level(self) -> Option<crate::Level> {
        use crate::Level::{Action, State};
        Some(match self {
            Self::TlcGet
            | Self::Trace
            | Self::CounterExample
            | Self::TraceState
            | Self::JsonState
            | Self::Counts
            | Self::IoExec
            | Self::IoEnvExec
            | Self::IoExecTemplate
            | Self::IoEnvExecTemplate => State,
            Self::PickSuccessor => Action,
            _ => return None,
        })
    }

    /// When TLC installs this method among those of the loaded modules, the `position`th in
    /// SANY's order: `processModuleOverrides` installs the methods of each module's own class
    /// in module order, then the annotated ones in the order the classes of
    /// `TLCBuiltInOverrides` and `tlc2.overrides.TLCOverrides` list them. Of two methods of
    /// one name, the root table keeps the later
    pub fn install_order(self, position: usize) -> (usize, usize) {
        const INDEX: [&str; 22] = [
            "TLC",
            "TLCExt",
            "_TLCTrace",
            "_JsonTrace",
            "_Possible",
            "IOUtils",
            "SVG",
            "SequencesExt",
            "Json",
            "Bitwise",
            "FiniteSetsExt",
            "Functions",
            "CSV",
            "Combinatorics",
            "BagsExt",
            "DyadicRationals",
            "Statistics",
            "VectorClocks",
            "GraphViz",
            "Graphs",
            "UndirectedGraphs",
            "CBOR",
        ];
        let op = self.operator();
        match op.binding {
            Binding::Method => (0, position),
            Binding::Operator | Binding::Evaluation | Binding::Wrapper => {
                let class = match self {
                    Self::TlcEval => 1,
                    _ => 0,
                };
                let listed = INDEX.iter().position(|m| *m == op.module);
                (1 + listed.unwrap_or(INDEX.len()), class)
            }
        }
    }

    /// Whether the engines compute this entry natively, so that a skipped definition of the
    /// same identifier would leave its uses to be read as this entry's operator
    pub fn computed_natively(self) -> bool {
        canonical_name(self.operator().name).is_none()
            && (self.standard()
                || self == Self::Range
                || crate::hir::JavaNative::implements(self)
                || crate::resolve::is_java_override(self))
    }

    /// Whether this declaration belongs to a standard module with a Java class
    pub fn standard(self) -> bool {
        shadow::is_java_standard(self.operator().module)
    }

    /// Requirements for reproducing this operator, not a promise of backend support
    pub const fn support(self) -> OverrideSupport {
        use OverrideSupport::{Available, Conditional, Refused};
        use Unsupported::{DynamicDefinition, ExceptionText, HashOrder, JavaClass};
        match self {
            Self::AssertError | Self::Serialize | Self::Deserialize => Conditional(ExceptionText),
            Self::IoEnv | Self::CausalOrder => Conditional(HashOrder),
            Self::NodesOfDirectedMultiGraph => Conditional(JavaClass),
            Self::KSubset => Refused(JavaClass),
            Self::TlcEvalDefinition => Refused(DynamicDefinition),
            _ => Available,
        }
    }
}

/// The winning config entry for this declaration, after scope resolution
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ConfigBinding {
    /// No entry targets this declaration
    #[default]
    None,
    /// An unscoped value or a scoped or unscoped replacement
    Direct,
    /// A module-scoped value installed on the body before Java methods
    ScopedValue,
}

/// Run-wide Java class policy, checked before evaluating any declaration
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OverrideClasses {
    /// The TLC and CommunityModules classes modeled by the catalog
    #[default]
    BuiltIn,
    /// A module class or override index found by [`shadow::check_user_module_overrides`]
    Local,
    /// A JVM property that changes the override index
    CustomIndex,
}

impl OverrideClasses {
    /// Combines the loader's class search with TLC's override index property
    pub fn detect(jvm: &JvmProperties, local: Option<&(String, PathBuf)>) -> Self {
        if jvm.custom_override_index().is_some() {
            Self::CustomIndex
        } else if local.is_some() {
            Self::Local
        } else {
            Self::BuiltIn
        }
    }
}

/// Why it is unsafe to use either a native implementation or the source body
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverrideRefusal {
    /// A local Java class can replace arbitrary definitions
    LocalClass,
    /// A nondefault override index can change the available Java methods
    CustomIndex,
    /// TLC installs this method but the declaration has an unsupported signature
    Arity(JavaOverride),
    /// The installed Java implementation cannot be reproduced
    Unsupported(Unsupported),
}

/// Which definition supplies the result of a resolved operator
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverrideResolution {
    /// Dispatch by identity, subject to its effect and evaluation requirements
    Native(JavaOverride),
    /// Evaluate the actual TLA+ definition, including any overrides of its callees
    SourceDefinition,
    /// Evaluate the winning config entry instead
    ReplacedByCfg,
    /// Stop without evaluating a substitute body
    Refused(OverrideRefusal),
}

/// Resolves a declaration using TLC's SpecProcessor order
///
/// Supply the winning config entry before any name-only Java filtering. For example,
/// a scoped value for `factorial[n]` survives because the Java method is unary
///
/// Class discovery is a run-wide precondition, not a per-call fallback. Direct config
/// entries win over Java; Java overwrites scoped values on the body. A TLAPlusOperator
/// annotation with a different parameter count installs nothing, unlike an Evaluation
/// callback or class-named method. For those, decline an unknown signature rather than
/// execute a body TLC bypasses
pub fn resolve_override(
    declaration: &DeclId,
    arity: usize,
    config: ConfigBinding,
    classes: OverrideClasses,
) -> OverrideResolution {
    use OverrideResolution::Refused;
    match classes {
        OverrideClasses::Local => return Refused(OverrideRefusal::LocalClass),
        OverrideClasses::CustomIndex => return Refused(OverrideRefusal::CustomIndex),
        OverrideClasses::BuiltIn => {}
    }
    resolve_declaration(
        declaration.at.origin_module(),
        &declaration.name,
        arity,
        config,
    )
}

/// Resolves an original declaration after the loader has checked the Java class policy
pub fn resolve_declaration(
    module: &str,
    name: &str,
    arity: usize,
    config: ConfigBinding,
) -> OverrideResolution {
    use OverrideResolution::{Native, Refused, ReplacedByCfg, SourceDefinition};
    let source = match config {
        ConfigBinding::Direct => return ReplacedByCfg,
        ConfigBinding::None => SourceDefinition,
        ConfigBinding::ScopedValue => ReplacedByCfg,
    };
    let Some(id) = JavaOverride::lookup(module, name) else {
        return source;
    };
    let op = id.operator();
    if !id.direct() || (op.binding == Binding::Operator && arity != op.arity) {
        return source;
    }
    if arity != op.arity {
        return Refused(OverrideRefusal::Arity(id));
    }
    match id.support() {
        OverrideSupport::Refused(reason) => Refused(OverrideRefusal::Unsupported(reason)),
        OverrideSupport::Available | OverrideSupport::Conditional(_) => Native(id),
    }
}

/// The Java method TLC installs on this declaration, including unsupported ones
pub fn installed_method(module: &str, name: &str, arity: usize) -> Option<JavaOverride> {
    match resolve_declaration(module, name, arity, ConfigBinding::None) {
        OverrideResolution::Native(id) => Some(id),
        OverrideResolution::Refused(_) => JavaOverride::lookup(module, name),
        OverrideResolution::SourceDefinition | OverrideResolution::ReplacedByCfg => None,
    }
}

/// Whether TLC installs Java on this declaration, including unsupported methods
pub fn installed(module: &str, name: &str, arity: usize) -> bool {
    installed_method(module, name, arity).is_some()
}

/// Java string callbacks for SequencesExt, with arguments in TLA+ order
///
/// An empty pattern inserts before each UTF-16 unit. Decline an insertion
/// that would separate a surrogate pair, which Rust strings cannot represent
pub fn replace_string(id: JavaOverride, r: &str, s: &str, t: &str) -> Option<String> {
    match id {
        JavaOverride::ReplaceFirstSubSeq => Some(t.replacen(s, r, 1)),
        JavaOverride::ReplaceAllSubSeqs if !s.is_empty() => Some(t.replace(s, r)),
        JavaOverride::ReplaceAllSubSeqs if t.is_empty() => Some(r.to_owned()),
        JavaOverride::ReplaceAllSubSeqs => {
            let mut out = String::new();
            for c in t.chars() {
                if !r.is_empty() && c.len_utf16() > 1 {
                    return None;
                }
                out.push_str(r);
                out.push(c);
            }
            Some(out)
        }
        _ => None,
    }
}

/// The value SpecProcessor attaches directly to an expression node at startup
pub enum StartupLiteral<'a> {
    /// A numeral admitted by the loader
    Number(i64),
    /// A string literal
    Text(&'a str),
}

impl<'a> StartupLiteral<'a> {
    /// Tool.lookup returns this value even when a definition is passed as an operator
    pub fn of(body: &'a warpspec_syntax::lower::Ast) -> Option<Self> {
        use warpspec_syntax::lower::Ast;
        match body {
            Ast::Num(n) => Some(Self::Number(*n)),
            Ast::Str(s) => Some(Self::Text(s)),
            _ => None,
        }
    }
}

/// The Bags operators TLC computes with a Java method in place of their definitions, by what
/// each method does with its operands
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BagCheck {
    /// Convert the bag to a function and give its domain, without inspecting its counts
    Function,
    /// Map each domain element and combine counts only for equal images
    Image,
    /// Convert both operands before inspecting the counts at matching keys
    Difference,
    /// Compare counts with Java's signed 32-bit subtraction
    Subset,
    /// List and normalize the set, and count each member once
    Set,
    /// Normalize the enumeration and return a sole member unchanged
    Union,
}

impl BagCheck {
    /// Arguments evaluated as values, excluding the mapping operator of BagOfAll
    pub fn values<T>(self, params: &[T]) -> &[T] {
        match self {
            Self::Image => &params[1..],
            Self::Function | Self::Union | Self::Difference | Self::Set | Self::Subset => params,
        }
    }

    /// The Java method TLC runs for the Bags operator `name`, where it is one of these
    pub fn of(name: &str) -> Option<Self> {
        Some(match JavaOverride::lookup("Bags", name)? {
            JavaOverride::BagToSet => Self::Function,
            JavaOverride::BagOfAll => Self::Image,
            JavaOverride::BagDiff => Self::Difference,
            JavaOverride::SubBagEq => Self::Subset,
            JavaOverride::SetToBag => Self::Set,
            JavaOverride::BagUnion => Self::Union,
            _ => return None,
        })
    }
}

/// Preserves source bodies used by Java overrides
pub fn lower_callbacks(module: &mut warpspec_syntax::lower::Module) {
    use std::sync::Arc;
    use warpspec_syntax::lower::Ast;
    for def in &mut module.defs {
        let OverrideResolution::Native(id) = resolve_declaration(
            &module.name,
            &def.name,
            def.params.len(),
            ConfigBinding::None,
        ) else {
            continue;
        };
        let marker = if id.has_fallback() {
            warpspec_syntax::lower::Intrinsic::StringCallback
        } else if module.name == "Bags" && BagCheck::of(&def.name).is_some() {
            warpspec_syntax::lower::Intrinsic::BagMethod
        } else {
            continue;
        };
        let d = &**def;
        let mut args = vec![Ast::Str(d.name.clone())];
        args.extend(
            d.params
                .iter()
                .map(|p| Ast::Ident(warpspec_syntax::lower::Name::new(p.as_str()))),
        );
        args.push(d.body.clone());
        *def = Arc::new(warpspec_syntax::lower::Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body: Ast::Intrinsic(marker, args),
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        });
    }
}

/// Whether a Java binding prevents config changes to helpers from reaching its body
pub fn bypasses_body(module: &str, name: &str, arity: usize) -> bool {
    installed(module, name, arity)
        && !JavaOverride::lookup(module, name).is_some_and(JavaOverride::has_fallback)
}
