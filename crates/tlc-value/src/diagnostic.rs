//! TLC Java override diagnostics and argument printing precedence
use crate::{Budget, RuntimeClass, Value, formats::ppr};
use warpspec_value::Fault;

#[derive(Clone, Copy)]
pub(crate) enum Position {
    Only,
    First,
    Second,
    Third,
    Fourth,
}

pub(crate) fn argument(
    position: Position,
    op: &str,
    expected: &str,
    v: &Value,
    b: Budget<'_>,
) -> Fault {
    let which = match position {
        Position::Only => "",
        Position::First => "first ",
        Position::Second => "second ",
        Position::Third => "third ",
        Position::Fourth => "fourth ",
    };
    match v.to_message_string(b) {
        Ok(s) => Fault::module(format!(
            "The {which}argument of {op} should be a {expected}, but instead it is:\n{}",
            ppr(&s)
        )),
        Err(f) => f,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Method {
    BagDiff,
    BagUnion,
    BagOfAll,
    SqSubseteq,
    BagCup,
    BagIn,
    CopiesIn,
    IsFiniteSet,
    LongestCommonPrefix,
    Cardinality,
    FoldSet,
    CsvRead,
    SetToSeq,
    IsPrefix,
    ChiSquare,
    PointOnLine,
}

impl Method {
    fn signature(self) -> String {
        const V: &str = "tlc2.value.impl.Value";
        const BOOL: &str = "tlc2.value.IBoolValue";
        let (result, name, arity) = match self {
            Self::BagDiff => (V, "module.Bags.BagDiff", 2),
            Self::BagUnion => (V, "module.Bags.BagUnion", 1),
            Self::BagOfAll => (V, "module.Bags.BagOfAll", 2),
            Self::SqSubseteq => (BOOL, "module.Bags.SqSubseteq", 2),
            Self::BagCup => (V, "module.Bags.BagCup", 2),
            Self::BagIn => (BOOL, "module.Bags.BagIn", 2),
            Self::CopiesIn => ("tlc2.value.impl.IntValue", "module.Bags.CopiesIn", 2),
            Self::IsFiniteSet => (BOOL, "module.FiniteSets.IsFiniteSet", 1),
            Self::LongestCommonPrefix => (V, "overrides.SequencesExt.longestCommonPrefix", 1),
            Self::Cardinality => (
                "tlc2.value.impl.IntValue",
                "module.FiniteSets.Cardinality",
                1,
            ),
            Self::SetToSeq => (V, "overrides.SequencesExt.SetToSeq", 1),
            Self::IsPrefix => (V, "overrides.SequencesExt.isPrefix", 2),
            Self::ChiSquare => (V, "overrides.Statistics.chiSquare", 3),
            Self::PointOnLine => {
                const R: &str = "tlc2.value.impl.RecordValue";
                return format!(
                    "{V} tlc2.overrides.SVG.pointOnLine({R},{R},tlc2.value.impl.IntValue) throws java.lang.Exception"
                );
            }
            Self::FoldSet => {
                return format!(
                    "{V} tlc2.overrides.FiniteSetsExt.foldSet(tlc2.value.impl.OpValue,{V},tlc2.value.impl.Enumerable)"
                );
            }
            Self::CsvRead => {
                return format!(
                    "{V} tlc2.overrides.CSV.read({V},tlc2.value.impl.StringValue,tlc2.value.impl.StringValue) throws java.io.IOException"
                );
            }
        };
        let args = [V; 3][..arity].join(",");
        format!("{result} tlc2.{name}({args})")
    }

    fn message(self, detail: &str) -> String {
        format!(
            "Attempted to apply the operator overridden by the Java method\npublic static {},\nbut it produced the following error:\n{detail}",
            self.signature()
        )
    }

    pub(crate) fn null(self, detail: &str) -> Fault {
        Fault::module(self.message(detail))
    }

    pub(crate) fn core(self, detail: &str) -> Fault {
        Fault::eval(self.message(detail))
    }

    pub(crate) fn wrap(self, fault: Fault) -> Fault {
        match fault {
            Fault::Eval(m) | Fault::Method(m) => self.core(&m),
            Fault::Sourced(m) => self.core(&m).sourced(),
            other => other,
        }
    }

    fn class(v: &Value) -> String {
        use RuntimeClass as C;
        let from = match v.runtime_class() {
            C::Bool => "BoolValue",
            C::Int => "IntValue",
            C::String => "StringValue",
            C::Model => "ModelValue",
            C::Tuple => "TupleValue",
            C::Record => "RecordValue",
            C::FcnRcd => "FcnRcdValue",
            C::FcnLambda => "FcnLambdaValue",
            C::SetEnum => "SetEnumValue",
            C::Interval => "IntervalValue",
            C::Nat | C::Integers | C::Strings | C::Sequences | C::Any => "UserValue",
            C::Subset => "SubsetValue",
            C::SetOfFcns => "SetOfFcnsValue",
            C::SetOfRecords => "SetOfRcdsValue",
            C::SetOfTuples => "SetOfTuplesValue",
            C::SetCup => "SetCupValue",
            C::SetCap => "SetCapValue",
            C::SetDiff => "SetDiffValue",
            C::Union => "UnionValue",
            C::SetPred => "SetPredValue",
        };
        format!("tlc2.value.impl.{from}")
    }

    pub(crate) fn parameter_cast(self, v: &Value, to: &str) -> Fault {
        let from = Self::class(v);
        self.core(&format!("Cannot cast {from} to tlc2.value.impl.{to}"))
    }

    pub(crate) fn cast(self, v: &Value) -> Fault {
        if matches!(self, Self::FoldSet) {
            return self.parameter_cast(v, "Enumerable");
        }
        let from = Self::class(v);
        let to = if matches!(self, Self::CsvRead) {
            "tlc2.value.impl.StringValue"
        } else {
            "tlc2.value.impl.IntValue"
        };
        self.core(&format!("class {from} cannot be cast to class {to} ({from} and {to} are in unnamed module of loader 'app')"))
    }
}
