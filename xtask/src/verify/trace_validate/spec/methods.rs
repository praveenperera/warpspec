//! SpecProcessor installs methods on definition bodies, before entering any
//! INSTANCE. Only annotated TLAPlusOperator methods require an arity match.
//! Source wrappers are ordinary definitions, even in modules with Java methods.

use std::path::PathBuf;
use warpspec_syntax::resolved::{DefRef, Level};

#[derive(Clone, Copy)]
pub(super) enum Methods {
    Tlc,
    Community,
}

impl Methods {
    pub(super) fn installed(classpath: &[PathBuf]) -> Self {
        if classpath
            .iter()
            .any(|jar| jar.ends_with("CommunityModules-deps.jar"))
        {
            Self::Community
        } else {
            Self::Tlc
        }
    }

    pub(super) fn level(self, def: DefRef<'_>) -> Option<Level> {
        let source = def.written();
        let key = (source.defined_in()?.name(), source.name(), source.arity());
        match key {
            ("TLCExt", "PickSuccessor", _) => Some(Level::Action),
            ("TLC", "TLCGet", _)
            | ("TLCExt", "Trace" | "CounterExample", _)
            | ("_Possible", "_Counts", 0)
            | ("_TLCTrace" | "_JsonTrace", "_TLCState", _) => Some(Level::State),
            ("IOUtils", "Serialize", _)
            | (
                "Naturals",
                "Nat" | "+" | "-" | "*" | "<" | "\\leq" | ">" | "\\geq" | ".." | "\\div" | "%"
                | "^",
                _,
            )
            | (
                "Integers",
                "Int" | "Nat" | "+" | "-" | "*" | "<" | "\\leq" | ">" | "\\geq" | ".." | "-."
                | "\\div" | "%" | "^",
                _,
            )
            | (
                "Sequences",
                "Seq" | "Len" | "Head" | "Tail" | "Append" | "\\o" | "SubSeq" | "SelectSeq"
                | "Cons" | "SelectInSeq" | "Insert",
                _,
            )
            | ("FiniteSets", "IsFiniteSet" | "Cardinality", _)
            | (
                "TLC",
                "Print" | "PrintT" | "ToString" | "Assert" | "JavaTime" | ":>" | "@@" | "SortSeq"
                | "Permutations" | "RandomElement" | "Any" | "TLCEval",
                _,
            )
            | ("TLC", "TLCSet", 2)
            | ("TLCExt", "AssertError" | "TLCDefer" | "TLCCache" | "TLCEvalDefinition", _)
            | ("TLCExt", "ToTrace" | "TLCNoOp" | "TLCModelValue" | "TLCFP", 1)
            | ("TLCExt", "TLCGetOrDefault", 2)
            | ("Strings", "STRING", _)
            | ("AnySet", "ANY", _)
            | (
                "Bags",
                "EmptyBag" | "IsABag" | "BagCardinality" | "BagIn" | "CopiesIn" | "\\oplus"
                | "\\ominus" | "BagUnion" | "\\sqsubseteq" | "BagOfAll" | "BagToSet" | "SetToBag",
                _,
            )
            | (
                "Json",
                "ToJson" | "ToJsonArray" | "ToJsonObject" | "JsonDeserialize" | "ndJsonDeserialize",
                1,
            )
            | ("Json", "JsonSerialize" | "ndJsonSerialize", 2)
            | ("Randomization", "RandomSubset" | "RandomSetOfSubsets" | "RandomSubsetSet", _)
            | ("TransitiveClosure", "Warshall", _)
            | ("_TLCTrace", "_TLCTraceSerialize", 2)
            | ("_TLCTrace", "_TLCTraceDeserialize", 1) => Some(Level::Constant),
            _ if matches!(self, Self::Tlc) => None,
            ("IOUtils", "IOExec", 1)
            | ("IOUtils", "IOEnvExec" | "IOExecTemplate", 2)
            | ("IOUtils", "IOEnvExecTemplate", 3) => Some(Level::State),
            ("BagsExt", "FoldBag", 3)
            | ("Bitwise", "And" | "Or" | "Xor", 4)
            | ("Bitwise", "Not", 1)
            | ("Bitwise", "shiftR", 2)
            | ("CBOR", "ToCBOR" | "FromCBOR" | "CBORDeserialize", 1)
            | ("CBOR", "CBORSerialize", 2)
            | ("CSV", "CSVWrite" | "CSVRead", 3)
            | ("CSV", "CSVWriteRecord", 4)
            | ("CSV", "CSVRecords", 1)
            | ("Combinatorics", "factorial", 1)
            | ("Combinatorics", "choose", 2)
            | ("DyadicRationals", "Reduce", 1)
            | ("FiniteSetsExt", "Quantify" | "kSubset", 2)
            | ("FiniteSetsExt", "FoldSet", 3)
            | ("Functions", "IsInjective" | "AntiFunction", 1)
            | ("Functions", "FoldFunction", 3)
            | ("Functions", "FoldFunctionOnSet", 4)
            | ("GraphViz", "DotDiGraph", 3)
            | ("Graphs", "SimplePath" | "IsStronglyConnected", 1)
            | ("Graphs", "AreConnectedIn", 3)
            | ("IOUtils", "IOEnv", 0)
            | ("IOUtils", "atoi", 1)
            | ("IOUtils", "IODeserialize", 2)
            | ("IOUtils", "IOSerialize", 3)
            | ("IOUtils", "Deserialize", _)
            | ("SVG", "SVGElemToString", 1)
            | ("SVG", "NodeOfRingNetwork", 5)
            | ("SVG", "NodesOfDirectedMultiGraph" | "PointOnLine", 3)
            | (
                "SequencesExt",
                "SetToSeq" | "SetToSeqs" | "LongestCommonPrefix" | "Suffixes" | "AllSubSeqs",
                1,
            )
            | (
                "SequencesExt",
                "Contains" | "IsPrefix" | "SelectInSeq" | "SelectLastInSeq" | "RemoveFirst"
                | "RemoveFirstMatch",
                2,
            )
            | (
                "SequencesExt",
                "FoldSeq" | "FoldLeft" | "FoldRight" | "FoldLeftDomain" | "FoldRightDomain",
                3,
            )
            | ("SequencesExt", "SelectInSubSeq" | "SelectLastInSubSeq", 4)
            | ("SequencesExt", "ReplaceFirstSubSeq" | "ReplaceAllSubSeqs", _)
            | ("Statistics", "ChiSquare", 3)
            | ("UndirectedGraphs", "SimplePath" | "ConnectedComponents", 1)
            | ("UndirectedGraphs", "AreConnectedIn", 3)
            | ("VectorClocks", "CausalOrder", 4) => Some(Level::Constant),
            _ => None,
        }
    }
}
