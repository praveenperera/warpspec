//! TLC Java override diagnostics and argument printing precedence
use crate::java_call::row;
use crate::{Budget, RuntimeClass, Value, formats::ppr};
use warpspec_sema::overrides::JavaOverride as Id;
use warpspec_value::Fault;

#[derive(Clone, Copy)]
pub(crate) enum Position {
    Only,
    First,
    Second,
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
    };
    match v.argument_text(b) {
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
    IsPrefix,
    ChiSquare,
    PointOnLine,
}

impl Method {
    fn signature(self) -> String {
        const V: &str = "tlc2.value.impl.Value";
        const BOOL: &str = "tlc2.value.IBoolValue";
        let (result, name, arity) = match self {
            Self::BagDiff => return row(Id::BagDiff).signature(),
            Self::BagUnion => return row(Id::BagUnion).signature(),
            Self::BagOfAll => return row(Id::BagOfAll).signature(),
            Self::SqSubseteq => return row(Id::SubBagEq).signature(),
            Self::BagCup => return row(Id::BagCup).signature(),
            Self::BagIn => return row(Id::BagIn).signature(),
            Self::CopiesIn => return row(Id::CopiesIn).signature(),
            Self::IsFiniteSet => (BOOL, "module.FiniteSets.IsFiniteSet", 1),
            Self::IsPrefix => (V, "overrides.SequencesExt.isPrefix", 2),
            Self::ChiSquare => (V, "overrides.Statistics.chiSquare", 3),
            Self::PointOnLine => {
                const R: &str = "tlc2.value.impl.RecordValue";
                return format!(
                    "{V} tlc2.overrides.SVG.pointOnLine({R},{R},tlc2.value.impl.IntValue) throws java.lang.Exception"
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

    pub(crate) fn parameter_cast(self, v: &Value, to: &str) -> Fault {
        let from = format!("tlc2.value.impl.{}", class_name(v));
        self.core(&format!("Cannot cast {from} to tlc2.value.impl.{to}"))
    }

    pub(crate) fn cast(self, v: &Value) -> Fault {
        let from = format!("tlc2.value.impl.{}", class_name(v));
        let to = "tlc2.value.impl.IntValue";
        self.core(&format!("class {from} cannot be cast to class {to} ({from} and {to} are in unnamed module of loader 'app')"))
    }
}

/// The class of TLC's that holds `v`, without its package
pub fn class_name(v: &Value) -> &'static str {
    use RuntimeClass as C;
    match v.runtime_class() {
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
    }
}
