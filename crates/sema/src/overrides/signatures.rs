//! The signatures TLC prints for the method values [`JavaOverride::java_method`] leaves out

use super::JavaOverride as Id;

const EVALUATION: &str = "tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel";

/// The signature of `id` after `public static `, as `java.lang.reflect.Method` prints it
pub(super) fn shown(id: Id) -> Option<String> {
    let short = match id {
        Id::TlcGet => "$V tlc2.module.TLCGetSet.TLCGetEval($E)",
        Id::TlcSet => "$V tlc2.module.TLCGetSet.TLCSet($V,$V)",
        Id::TlcEval => "$V tlc2.module.TLCEval.tlcEval($E)",
        Id::AssertError => "synchronized $V tlc2.module.TLCExt.assertError($E)",
        Id::PickSuccessor => "synchronized $V tlc2.module.TLCExt.pickSuccessor($E)",
        Id::ToTrace => "$V tlc2.module.TLCExt.lassoOrdinal($V)",
        Id::CounterExample => "$V tlc2.module.TLCExt.error($E) throws java.io.IOException",
        Id::TlcDefer => "$V tlc2.module.TLCExt.tlcDefer($E)",
        Id::TlcNoOp => "$V tlc2.module.TLCExt.tlcNoOp($V)",
        Id::TlcModelValue => "synchronized $V tlc2.module.TLCExt.tlcModelValue($V)",
        Id::TlcCache => "$V tlc2.module.TLCExt.tlcEval2($E)",
        Id::TlcEvalDefinition => "$V tlc2.module.TLCExt.tlcDefByName($E)",
        Id::TlcGetOrDefault => "$V tlc2.module.TLCExt.tlcGetOrDefault($V,$V)",
        Id::AnySet => "$V tlc2.module.AnySet.ANY()",
        Id::FoldBag => "$V tlc2.overrides.BagsExt.foldBag(tlc2.value.impl.OpValue,$V,$V)",
        Id::And => {
            "tlc2.value.impl.IntValue tlc2.overrides.Bitwise.And(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        Id::Or => {
            "tlc2.value.impl.IntValue tlc2.overrides.Bitwise.Or(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        Id::Xor => {
            "tlc2.value.impl.IntValue tlc2.overrides.Bitwise.Xor(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        Id::BitNot => {
            "tlc2.value.impl.IntValue tlc2.overrides.Bitwise.NotR(tlc2.value.impl.IntValue)"
        }
        Id::BitShiftR => {
            "tlc2.value.impl.IntValue tlc2.overrides.Bitwise.shiftR(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue)"
        }
        Id::ToCbor => "tlc2.value.impl.TupleValue tlc2.overrides.CBOR.toCBOR($V)",
        Id::FromCbor => "$V tlc2.overrides.CBOR.fromCBOR($V)",
        Id::CborSerialize => "tlc2.value.impl.BoolValue tlc2.overrides.CBOR.serialize($V,$V)",
        Id::CborDeserialize => "$V tlc2.overrides.CBOR.deserialize($V)",
        Id::CsvWrite => {
            "$V tlc2.overrides.CSV.write(tlc2.value.impl.StringValue,$V,tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::CsvWriteRecord => {
            "$V tlc2.overrides.CSV.writeRecord($V,tlc2.value.impl.StringValue,tlc2.value.impl.BoolValue,tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::CsvRead => {
            "$V tlc2.overrides.CSV.read($V,tlc2.value.impl.StringValue,tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::CsvRecords => {
            "$V tlc2.overrides.CSV.records(tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::Factorial => "$V tlc2.overrides.Combinatorics.fact($V)",
        Id::Choose => "$V tlc2.overrides.Combinatorics.chse($V,$V)",
        Id::DyadicReduce => "$V tlc2.overrides.DyadicRationals.reduce($V)",
        Id::Quantify => "$V tlc2.overrides.FiniteSetsExt.quantify($V,tlc2.value.impl.OpValue)",
        Id::KSubset => "$V tlc2.overrides.FiniteSetsExt.kSubset($V,$V)",
        Id::FoldSet => {
            "$V tlc2.overrides.FiniteSetsExt.foldSet(tlc2.value.impl.OpValue,$V,tlc2.value.impl.Enumerable)"
        }
        Id::IsInjective => "tlc2.value.impl.BoolValue tlc2.overrides.Functions.IsInjective($V)",
        Id::AntiFunction => "$V tlc2.overrides.Functions.antiFunction($V)",
        Id::FoldFunction => {
            "$V tlc2.overrides.Functions.foldFunction(tlc2.value.impl.OpValue,$V,$V)"
        }
        Id::FoldFunctionOnSet => {
            "$V tlc2.overrides.Functions.foldFunctionOnSet(tlc2.value.impl.OpValue,$V,$V,$V)"
        }
        Id::DotDiGraph => {
            "$V tlc2.overrides.GraphViz.dotDiGraph($V,tlc2.value.impl.OpValue,tlc2.value.impl.OpValue) throws java.lang.Exception"
        }
        Id::SimplePath => "$V tlc2.overrides.Graphs.simplePath($V)",
        Id::AreConnectedIn => "$V tlc2.overrides.Graphs.areConnectedIn($V,$V,$V)",
        Id::IsStronglyConnected => "$V tlc2.overrides.Graphs.isStronglyConnected($V)",
        Id::IoEnv => {
            "$V tlc2.overrides.IOUtils.ioEnv() throws java.io.IOException,java.lang.InterruptedException"
        }
        Id::IoExec => {
            "$V tlc2.overrides.IOUtils.ioExec($V) throws java.io.IOException,java.lang.InterruptedException"
        }
        Id::IoEnvExec => {
            "$V tlc2.overrides.IOUtils.ioEnvExec($V,$V) throws java.io.IOException,java.lang.InterruptedException"
        }
        Id::IoExecTemplate => {
            "$V tlc2.overrides.IOUtils.ioExecTemplate($V,$V) throws java.io.IOException,java.lang.InterruptedException"
        }
        Id::IoEnvExecTemplate => {
            "$V tlc2.overrides.IOUtils.ioEnvExecTemplate($V,$V,$V) throws java.io.IOException,java.lang.InterruptedException"
        }
        Id::Serialize => "synchronized $V tlc2.overrides.IOUtils.textSerialize($E)",
        Id::Deserialize => "synchronized $V tlc2.overrides.IOUtils.textDeserialize($E)",
        Id::IoSerialize => {
            "final $I tlc2.overrides.IOUtils.ioSerialize($I,tlc2.value.impl.StringValue,tlc2.value.impl.BoolValue) throws java.io.IOException"
        }
        Id::IoDeserialize => {
            "final $I tlc2.overrides.IOUtils.ioDeserialize(tlc2.value.impl.StringValue,tlc2.value.impl.BoolValue) throws java.io.IOException"
        }
        Id::Atoi => "$V tlc2.overrides.IOUtils.atoi($V)",
        Id::ToJson => {
            "tlc2.value.impl.StringValue tlc2.overrides.Json.toJson($I) throws java.io.IOException"
        }
        Id::ToJsonArray => {
            "tlc2.value.impl.StringValue tlc2.overrides.Json.toJsonArray($I) throws java.io.IOException"
        }
        Id::ToJsonObject => {
            "tlc2.value.impl.StringValue tlc2.overrides.Json.toJsonObject($I) throws java.io.IOException"
        }
        Id::JsonSerialize => {
            "synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize(tlc2.value.impl.StringValue,$V) throws java.io.IOException"
        }
        Id::JsonDeserialize => {
            "$I tlc2.overrides.Json.deserialize(tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::NdJsonSerialize => {
            "synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.ndSerialize(tlc2.value.impl.StringValue,$V) throws java.io.IOException"
        }
        Id::NdJsonDeserialize => {
            "$I tlc2.overrides.Json.ndDeserialize(tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::RandomSubsetSet => "$V tlc2.module.Randomization.RandomSubsetSet($V,$V,$V)",
        Id::SvgElemToString => {
            "$V tlc2.overrides.SVG.SVGElemToString($V) throws java.lang.Exception"
        }
        Id::NodeOfRingNetwork => {
            "$V tlc2.overrides.SVG.ringNetwork(tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue,tlc2.value.impl.IntValue) throws java.lang.Exception"
        }
        Id::NodesOfDirectedMultiGraph => {
            "$V tlc2.overrides.SVG.directedMultiGraph($V,$V,$V) throws java.lang.Exception"
        }
        Id::PointOnLine => {
            "$V tlc2.overrides.SVG.pointOnLine(tlc2.value.impl.RecordValue,tlc2.value.impl.RecordValue,tlc2.value.impl.IntValue) throws java.lang.Exception"
        }
        Id::SetToSeq => "$V tlc2.overrides.SequencesExt.SetToSeq($V)",
        Id::SetToSeqs => "$V tlc2.overrides.SequencesExt.SetToSeqs($V)",
        Id::Contains => "$V tlc2.overrides.SequencesExt.Contains($V,$V)",
        Id::LongestCommonPrefix => "$V tlc2.overrides.SequencesExt.longestCommonPrefix($V)",
        Id::FoldSeq => "$V tlc2.overrides.SequencesExt.foldSeq(tlc2.value.impl.OpValue,$V,$V)",
        Id::FoldLeft => "$V tlc2.overrides.SequencesExt.foldLeft(tlc2.value.impl.OpValue,$V,$V)",
        Id::FoldRight => "$V tlc2.overrides.SequencesExt.foldRight(tlc2.value.impl.OpValue,$V,$V)",
        Id::FoldLeftDomain => {
            "$V tlc2.overrides.SequencesExt.foldLeftDomain(tlc2.value.impl.OpValue,$V,$V)"
        }
        Id::FoldRightDomain => {
            "$V tlc2.overrides.SequencesExt.foldRightDomain(tlc2.value.impl.OpValue,$V,$V)"
        }
        Id::IsPrefix => "$V tlc2.overrides.SequencesExt.isPrefix($V,$V)",
        Id::SelectInSeq => "$V tlc2.overrides.SequencesExt.selectInSeq($V,tlc2.value.impl.OpValue)",
        Id::SelectInSubSeq => {
            "$V tlc2.overrides.SequencesExt.SelectInSubSeq($V,$V,$V,tlc2.value.impl.OpValue)"
        }
        Id::SelectLastInSeq => {
            "$V tlc2.overrides.SequencesExt.selectLastInSeq($V,tlc2.value.impl.OpValue)"
        }
        Id::SelectLastInSubSeq => {
            "$V tlc2.overrides.SequencesExt.SelectLastInSubSeq($V,$V,$V,tlc2.value.impl.OpValue)"
        }
        Id::RemoveFirst => "$V tlc2.overrides.SequencesExt.removeFirst($V,$V)",
        Id::RemoveFirstMatch => {
            "$V tlc2.overrides.SequencesExt.removeFirstMatch($V,tlc2.value.impl.OpValue)"
        }
        Id::ReplaceFirstSubSeq => "$V tlc2.overrides.SequencesExt.replaceFirstSubSeq($E)",
        Id::ReplaceAllSubSeqs => "$V tlc2.overrides.SequencesExt.replaceAllSubSeq($E)",
        Id::Suffixes => "$V tlc2.overrides.SequencesExt.Suffixes($V)",
        Id::AllSubSeqs => "$V tlc2.overrides.SequencesExt.AllSubSeqs($V)",
        Id::ChiSquare => "$V tlc2.overrides.Statistics.chiSquare($V,$V,$V)",
        Id::Warshall => "$V tlc2.module.TransitiveClosure.Warshall($V)",
        Id::UndirectedSimplePath => "$V tlc2.overrides.UndirectedGraphs.simplePath($V)",
        Id::UndirectedAreConnectedIn => {
            "$V tlc2.overrides.UndirectedGraphs.areConnectedIn($V,$V,$V)"
        }
        Id::ConnectedComponents => "$V tlc2.overrides.UndirectedGraphs.connectedComponents($V)",
        Id::CausalOrder => {
            "$V tlc2.overrides.VectorClocks.causalOrder(tlc2.value.impl.TupleValue,tlc2.value.impl.OpValue,tlc2.value.impl.OpValue,tlc2.value.impl.OpValue)"
        }
        Id::JsonState => "$V tlc2.module._JsonTrace.tlcState($E)",
        Id::Counts => "$V tlc2.module._Possible.counts()",
        Id::TraceSerialize => {
            "final $I tlc2.module._TLCTrace.ioSerialize($I,tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::TraceDeserialize => {
            "final $I tlc2.module._TLCTrace.ioDeserialize(tlc2.value.impl.StringValue) throws java.io.IOException"
        }
        Id::TraceState => "$V tlc2.module._TLCTrace.tlcState($E)",
        _ => return None,
    };
    Some(
        short
            .replace("$E", EVALUATION)
            .replace("$V", "tlc2.value.impl.Value")
            .replace("$I", "tlc2.value.IValue"),
    )
}
