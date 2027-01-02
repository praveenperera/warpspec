//! How TLC calls the Java methods that check their own operands: the parameters it evaluates,
//! left to right, and the checks each method then makes, in order, before it computes
//!
//! The interpreter and the compiler both read these rows, so an operand of the wrong kind
//! raises the same error, before or after the same other operand's, whichever engine runs.
//! The rows come from the Java of TLC's standard modules and of CommunityModules

use warpspec_abi::FaultCause;

use super::JavaOverride;

/// The Java type of a parameter
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JavaParam {
    /// Any value
    Value,
    /// A set TLC enumerates, to which the call casts
    Enumerable,
    /// A sequence TLC holds as a tuple, to which the call casts
    Tuple,
    /// An operator, to which the call casts
    Operator,
    /// An operator declared as a value, which the method checks for itself
    OperatorValue,
}

impl JavaParam {
    /// Whether an operator, which TLC passes unevaluated, is what the parameter takes
    pub const fn takes_operator(self) -> bool {
        matches!(self, Self::Operator | Self::OperatorValue)
    }

    const fn class(self) -> &'static str {
        match self {
            Self::Value | Self::OperatorValue => "Value",
            Self::Enumerable => "Enumerable",
            Self::Tuple => "TupleValue",
            Self::Operator => "OpValue",
        }
    }

    /// The cast the call makes of the argument `operand`, before the method runs
    fn cast(self, operand: usize) -> Option<Check> {
        let wants = match self {
            Self::Value | Self::OperatorValue => return None,
            Self::Enumerable => Wants::Enumerable,
            Self::Tuple => Wants::Tuple,
            Self::Operator => Wants::Operator,
        };
        let to = self.class();
        Some(Check::new(operand, wants, Fails::Cast { to }))
    }
}

/// What a check asks of one operand
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wants {
    /// A value `toTuple` converts, which a string is not
    Sequence,
    /// A tuple, not a function with the same graph
    Tuple,
    /// A finite set `toSetEnum` lists
    Set,
    /// [`Self::Set`], with a member
    NonemptySet,
    /// A set with an enumeration
    Enumerable,
    /// A set with an enumeration that `isFinite` holds of
    FiniteSet,
    /// A function of any form
    Function,
    Integer,
    /// An integer that is not negative
    Natural,
    Text,
    /// What `CounterExample` gives, not a record equal to it
    CounterExample,
    /// A record, not a function with the same graph
    Record,
    /// A record, or a function on strings, which `toRcd` converts
    Fields,
    /// [`Self::Fields`] with a field of this name that is a [`Self::Set`]
    SetField(&'static str),
    /// An operator, not the literal startup keeps for a definition
    Operator,
    /// [`Self::Operator`], unless the sequence that is operand 0 is empty
    OperatorUnlessEmpty,
}

/// How TLC reports an operand that fails a check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fails {
    /// The message that names the argument by its place, or the only one
    Argument {
        place: Option<&'static str>,
        /// The operator the message names, which another operator's method may share
        operator: &'static str,
        /// What it should be, with its article
        expected: &'static str,
    },
    /// The message of an operator applied to a value of the wrong kind
    Applied {
        operator: &'static str,
        expected: &'static str,
    },
    /// A message that ends with the value
    Computed(&'static str),
    /// Java's own exception, which TLC reports with the method
    Null(&'static str),
    /// A cast to this class of TLC's values
    Cast { to: &'static str },
}

impl Fails {
    /// The class of the error
    pub const fn cause(self) -> FaultCause {
        match self {
            Self::Argument { .. } | Self::Applied { .. } | Self::Computed(_) | Self::Null(_) => {
                FaultCause::ModuleError
            }
            Self::Cast { .. } => FaultCause::EvalError,
        }
    }

    /// What the error says of any operand that fails the check
    pub fn label(self) -> String {
        match self {
            Self::Argument {
                place,
                operator,
                expected,
            } => {
                let place = place.map(|p| format!("{p} ")).unwrap_or_default();
                format!("The {place}argument of {operator} should be {expected}")
            }
            Self::Applied { operator, expected } => {
                format!("Applying {operator} to a value which is not {expected}")
            }
            Self::Computed(text) | Self::Null(text) => text.to_owned(),
            Self::Cast { to } => format!("Cannot cast an argument to tlc2.value.impl.{to}"),
        }
    }

    /// TLC's message for the operand `class`, a class of its values, which it prints as
    /// `printed`. TLC wraps one that is not [`Self::raised_by_method`] in
    /// [`JavaCall::exception`]
    pub fn message(self, class: &str, printed: &str) -> String {
        match self {
            Self::Argument { .. } => {
                format!("{}, but instead it is:\n{printed}", self.label())
            }
            Self::Applied { operator, expected } => format!(
                "Applying {operator} to the following value,\nwhich is not {expected}:\n{printed}"
            ),
            Self::Computed(text) => format!("{text}\n{printed}"),
            Self::Null(detail) => detail.to_owned(),
            Self::Cast { to } => {
                format!("Cannot cast tlc2.value.impl.{class} to tlc2.value.impl.{to}")
            }
        }
    }

    /// Whether the method raises the error itself, and TLC reports it as it is
    pub const fn raised_by_method(self) -> bool {
        self.prints()
    }

    /// Whether the message prints the operand
    pub const fn prints(self) -> bool {
        matches!(
            self,
            Self::Argument { .. } | Self::Applied { .. } | Self::Computed(_)
        )
    }
}

/// One check of one operand
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Check {
    /// The operand's place among the parameters
    pub operand: usize,
    pub wants: Wants,
    pub fails: Fails,
}

impl Check {
    const fn new(operand: usize, wants: Wants, fails: Fails) -> Self {
        Self {
            operand,
            wants,
            fails,
        }
    }
}

const fn argument(
    operand: usize,
    wants: Wants,
    place: &'static str,
    operator: &'static str,
    expected: &'static str,
) -> Check {
    let place = Some(place);
    Check::new(
        operand,
        wants,
        Fails::Argument {
            place,
            operator,
            expected,
        },
    )
}

const fn gives(place: &'static str, operator: &'static str, expected: &'static str) -> Fails {
    let place = Some(place);
    Fails::Argument {
        place,
        operator,
        expected,
    }
}

const fn only(wants: Wants, operator: &'static str, expected: &'static str) -> Check {
    Check::new(
        0,
        wants,
        Fails::Argument {
            place: None,
            operator,
            expected,
        },
    )
}

const fn applied(
    operand: usize,
    wants: Wants,
    operator: &'static str,
    expected: &'static str,
) -> Check {
    Check::new(operand, wants, Fails::Applied { operator, expected })
}

/// The Java method of one operator
#[derive(Clone, Copy, Debug)]
pub struct JavaCall {
    /// Its class, without TLC's package
    class: &'static str,
    method: &'static str,
    /// The class of its result
    result: &'static str,
    /// Its parameters, which TLC evaluates in order before it casts any
    pub params: &'static [JavaParam],
    body: &'static [Check],
    /// The error of an operator that must give a Boolean and does not, whose message prints
    /// the operator
    asks: Option<Fails>,
}

impl JavaCall {
    /// The error of a value that is no Boolean, from an operator the method asks for one
    pub fn no_boolean(&self) -> Fails {
        self.asks
            .expect("a method that tests what its operator gives")
    }

    /// The checks of the operands in the order TLC makes them: the call's casts, then the
    /// method's own
    pub fn checks(&self) -> impl Iterator<Item = Check> {
        let casts = (self.params.iter().enumerate()).filter_map(|(i, param)| param.cast(i));
        casts.chain(self.body.iter().copied())
    }

    /// Whether an argument is an operator
    pub fn takes_operator(&self) -> bool {
        self.params.iter().any(|param| param.takes_operator())
    }

    /// The operator the method's own errors name
    pub fn operator(&self) -> &'static str {
        let named = self.body.iter().find_map(|check| match check.fails {
            Fails::Argument { operator, .. } | Fails::Applied { operator, .. } => Some(operator),
            Fails::Computed(_) | Fails::Null(_) | Fails::Cast { .. } => None,
        });
        named.unwrap_or(self.method)
    }

    /// The method as TLC's messages print it
    pub fn signature(&self) -> String {
        let params: Vec<_> = (self.params.iter())
            .map(|p| format!("tlc2.value.impl.{}", p.class()))
            .collect();
        // only DotDiGraph's method declares what it throws
        let throws = match self.method {
            "dotDiGraph" => " throws java.lang.Exception",
            _ => "",
        };
        format!(
            "tlc2.value.{} tlc2.{}.{}({}){throws}",
            self.result,
            self.class,
            self.method,
            params.join(",")
        )
    }

    /// TLC's message for an exception with the message `detail` that left the method
    pub fn exception(&self, detail: &str) -> String {
        format!(
            "Attempted to apply the operator overridden by the Java method\npublic static {},\nbut it produced the following error:\n{detail}",
            self.signature()
        )
    }
}

macro_rules! calls {
    ($($id:ident => $class:literal, $method:literal -> $result:literal, $params:expr, $checks:expr
        $(, asks $asks:expr)?;)+) => {
        impl JavaOverride {
            /// How TLC calls the method, none for one whose operands an engine still checks
            /// where it computes them
            pub fn call(self) -> Option<&'static JavaCall> {
                use self::{JavaParam::*, Wants as W};
                Some(match self {
                    $(Self::$id => {
                        const ASKS: &[Fails] = &[$($asks)?];
                        const CALL: JavaCall = JavaCall {
                            class: $class, method: $method, result: $result,
                            params: $params, body: $checks, asks: ASKS.first().copied(),
                        };
                        &CALL
                    })+
                    _ => return None,
                })
            }
        }
    };
}

const V: &str = "a function with a finite domain";

/// The method reads what `toFcnRcd` gave without asking whether it gave anything
const NO_BAG: Fails = Fails::Null(r#"Cannot read field "values" because "fcn" is null"#);

calls! {
    SelectSeq => "module.Sequences", "SelectSeq" -> "impl.Value", &[Value, OperatorValue], &[
        argument(0, W::Sequence, "first", "SelectSeq", "a sequence"),
        argument(1, W::OperatorUnlessEmpty, "second", "SelectSeq", "a operator"),
    ], asks gives("second", "SelectSeq", "a boolean-valued operator");
    SortSeq => "module.TLC", "SortSeq" -> "impl.Value", &[Value, OperatorValue], &[
        argument(0, W::Sequence, "first", "SortSeq", "a natural number"),
        argument(1, W::Operator, "second", "SortSeq", "a operator"),
    ], asks gives("second", "SortSeq", "a boolean function");
    BagOfAll => "module.Bags", "BagOfAll" -> "impl.Value", &[OperatorValue, Value], &[
        argument(0, W::Operator, "first", "BagOfAll", "an operator"),
        argument(1, W::Function, "second", "BagOfAll", V),
    ];
    SubBagEq => "module.Bags", "SqSubseteq" -> "IBoolValue", &[Value, Value], &[
        applied(0, W::Function, "\\sqsubseteq", V),
        applied(1, W::Function, "\\sqsubseteq", V),
    ];
    BagToSet => "module.Bags", "BagToSet" -> "impl.Value", &[Value], &[
        applied(0, W::Function, "BagToSet", V),
    ];
    // the method raises BagToSet's message
    SetToBag => "module.Bags", "SetToBag" -> "impl.Value", &[Value], &[
        applied(0, W::Set, "BagToSet", V),
    ];
    BagDiff => "module.Bags", "BagDiff" -> "impl.Value", &[Value, Value], &[
        argument(0, W::Function, "first", "(-)", "a bag"),
        argument(1, W::Function, "second", "(-)", "a bag"),
    ];
    BagUnion => "module.Bags", "BagUnion" -> "impl.Value", &[Value], &[
        applied(0, W::Set, "BagUnion", "a finite enumerable set"),
    ];
    BagCardinality => "module.Bags", "BagCardinality" -> "impl.IntValue", &[Value], &[
        applied(0, W::Function, "BagCardinality", V),
    ];
    Cardinality => "module.FiniteSets", "Cardinality" -> "impl.IntValue", &[Value], &[
        Check::new(0, W::Set, Fails::Computed(
            "Attempted to compute cardinality of the value",
        )),
    ];
    RandomSubset => "module.Randomization", "RandomSubset" -> "impl.Value", &[Value, Value], &[
        argument(0, W::Integer, "first", "RandomSubset", "a nonnegative integer"),
        argument(1, W::FiniteSet, "second", "RandomSubset", "a finite set"),
    ];
    RandomSetOfSubsets => "module.Randomization", "RandomSetOfSubsets" -> "impl.Value",
        &[Value, Value, Value], &[
        argument(0, W::Natural, "first", "RandomSetOfSubsets", "a nonnegative integer"),
        argument(1, W::Natural, "second", "RandomSetOfSubsets", "a nonnegative integer"),
        argument(2, W::FiniteSet, "third", "RandomSetOfSubsets", "a finite set"),
    ];
    TlcModelValue => "module.TLCExt", "tlcModelValue" -> "impl.Value", &[Value], &[
        only(W::Text, "ModelValue", "a string"),
    ];
    ToTrace => "module.TLCExt", "lassoOrdinal" -> "impl.Value", &[Value], &[
        only(W::CounterExample, "ToTrace", "a CounterExample"),
    ];
    BagIn => "module.Bags", "BagIn" -> "IBoolValue", &[Value, Value], &[
        Check::new(1, W::Function, NO_BAG),
    ];
    CopiesIn => "module.Bags", "CopiesIn" -> "impl.IntValue", &[Value, Value], &[
        Check::new(1, W::Function, NO_BAG),
    ];
    BagCup => "module.Bags", "BagCup" -> "impl.Value", &[Value, Value], &[
        Check::new(0, W::Function, NO_BAG), Check::new(1, W::Function, NO_BAG),
    ];
    FoldSet => "overrides.FiniteSetsExt", "foldSet" -> "impl.Value",
        &[Operator, Value, Enumerable], &[];
    Quantify => "overrides.FiniteSetsExt", "quantify" -> "impl.Value", &[Value, Operator], &[
        argument(0, W::Set, "first", "Quantify", "a set"),
    ], asks gives("second", "Quantify", "a boolean-valued operator");
    FoldFunction => "overrides.Functions", "foldFunction" -> "impl.Value",
        &[Operator, Value, Value], &[
        argument(2, W::Function, "third", "FoldFunction", "a function"),
    ];
    FoldFunctionOnSet => "overrides.Functions", "foldFunctionOnSet" -> "impl.Value",
        &[Operator, Value, Value, Value], &[
        argument(2, W::Function, "third", "FoldFunctionOnSet", "a function"),
        argument(3, W::Set, "fourth", "FoldFunctionOnSet", "a set"),
    ];
    // the method is FoldFunction's, whose message it raises
    FoldSeq => "overrides.SequencesExt", "foldSeq" -> "impl.Value", &[Operator, Value, Value], &[
        argument(2, W::Function, "third", "FoldFunction", "a function"),
    ];
    FoldLeft => "overrides.SequencesExt", "foldLeft" -> "impl.Value", &[Operator, Value, Value], &[
        argument(2, W::Sequence, "third", "FoldLeft", "a sequence"),
    ];
    FoldRight => "overrides.SequencesExt", "foldRight" -> "impl.Value",
        &[Operator, Value, Value], &[
        argument(1, W::Sequence, "second", "FoldRight", "a sequence"),
    ];
    FoldLeftDomain => "overrides.SequencesExt", "foldLeftDomain" -> "impl.Value",
        &[Operator, Value, Value], &[
        argument(2, W::Sequence, "third", "FoldLeftDomain", "a sequence"),
    ];
    FoldRightDomain => "overrides.SequencesExt", "foldRightDomain" -> "impl.Value",
        &[Operator, Value, Value], &[
        argument(1, W::Sequence, "second", "FoldRightDomain", "a sequence"),
    ];
    FoldBag => "overrides.BagsExt", "foldBag" -> "impl.Value", &[Operator, Value, Value], &[
        argument(2, W::Function, "third", "FoldBag", "a bag"),
    ];
    SelectInSeq => "overrides.SequencesExt", "selectInSeq" -> "impl.Value", &[Value, Operator], &[
        argument(0, W::Sequence, "first", "SelectInSeq", "a sequence"),
    ], asks gives("third", "SelectInSeq", "a boolean-valued operator");
    SelectLastInSeq => "overrides.SequencesExt", "selectLastInSeq" -> "impl.Value",
        &[Value, Operator], &[
        argument(0, W::Sequence, "first", "SelectLastInSeq", "a sequence"),
    ], asks gives("third", "SelectLastInSeq", "a boolean-valued function");
    SelectInSubSeq => "overrides.SequencesExt", "SelectInSubSeq" -> "impl.Value",
        &[Value, Value, Value, Operator], &[
        argument(0, W::Sequence, "first", "SelectInSubSeq", "a sequence"),
        argument(1, W::Integer, "second", "SelectInSubSeq", "a natural"),
        argument(2, W::Integer, "third", "SelectInSubSeq", "a natural"),
    ], asks gives("fourth", "SelectInSubSeq", "a boolean-valued operator");
    SelectLastInSubSeq => "overrides.SequencesExt", "SelectLastInSubSeq" -> "impl.Value",
        &[Value, Value, Value, Operator], &[
        argument(0, W::Sequence, "first", "SelectLastInSubSeq", "a sequence"),
        argument(1, W::Integer, "second", "SelectLastInSubSeq", "a natural"),
        argument(2, W::Integer, "third", "SelectLastInSubSeq", "a natural"),
    ], asks gives("fourth", "SelectLastInSubSeq", "a boolean-valued function");
    RemoveFirst => "overrides.SequencesExt", "removeFirst" -> "impl.Value", &[Value, Value], &[
        argument(0, W::Sequence, "first", "RemoveFirst", "a sequence"),
    ];
    RemoveFirstMatch => "overrides.SequencesExt", "removeFirstMatch" -> "impl.Value",
        &[Value, Operator], &[
        argument(0, W::Sequence, "first", "RemoveFirstMatch", "a sequence"),
    ], asks gives("second", "RemoveFirstMatch", "a boolean-valued function");
    Contains => "overrides.SequencesExt", "Contains" -> "impl.Value", &[Value, Value], &[
        only(W::Sequence, "Contains", "a sequence"),
    ];
    SetToSeq => "overrides.SequencesExt", "SetToSeq" -> "impl.Value", &[Value], &[
        Check::new(0, W::Set, Fails::Null(
            r#"Cannot invoke "tlc2.value.impl.Value.normalize()" because the return value of "tlc2.value.impl.Value.toSetEnum()" is null"#,
        )),
    ];
    SetToSeqs => "overrides.SequencesExt", "SetToSeqs" -> "impl.Value", &[Value], &[
        applied(0, W::Set, "SetToSeqs", "a finite set"),
    ];
    LongestCommonPrefix => "overrides.SequencesExt", "longestCommonPrefix" -> "impl.Value",
        &[Value], &[
        only(W::NonemptySet, "LongestCommonPrefix", "a non-empty set"),
    ];
    Suffixes => "overrides.SequencesExt", "Suffixes" -> "impl.Value", &[Value], &[
        only(W::Sequence, "Suffixes", "a sequence"),
    ];
    AllSubSeqs => "overrides.SequencesExt", "AllSubSeqs" -> "impl.Value", &[Value], &[
        only(W::Sequence, "AllSubSeqs", "a sequence"),
    ];
    AntiFunction => "overrides.Functions", "antiFunction" -> "impl.Value", &[Value], &[
        only(W::Function, "AntiFunction", "a functions"),
    ];
    // the message names an operator of an older module
    DyadicReduce => "overrides.DyadicRationals", "reduce" -> "impl.Value", &[Value], &[
        only(W::Record, "Half", "a record"),
    ];
    ConnectedComponents => "overrides.UndirectedGraphs", "connectedComponents" -> "impl.Value",
        &[Value], &[
        argument(0, W::Fields, "first", "ConnectedComponents",
            "a undirected graph record with a node and an edge field"),
        argument(0, W::SetField("node"), "first", "ConnectedComponents",
            "a undirected graph record whose node field is a set"),
        argument(0, W::SetField("edge"), "first", "ConnectedComponents",
            "a undirected graph record whose edge field is a set"),
    ];
    IsStronglyConnected => "overrides.Graphs", "isStronglyConnected" -> "impl.Value", &[Value], &[
        argument(0, W::Fields, "first", "IsStronglyConnected",
            "a graph record with a node and an edge field"),
        argument(0, W::SetField("node"), "first", "IsStronglyConnected",
            "a graph record whose node field is a set"),
        argument(0, W::SetField("edge"), "first", "IsStronglyConnected",
            "a graph record whose edge field is a set"),
    ];
    DotDiGraph => "overrides.GraphViz", "dotDiGraph" -> "impl.Value",
        &[Value, Operator, Operator], &[];
    CausalOrder => "overrides.VectorClocks", "causalOrder" -> "impl.Value",
        &[Tuple, Operator, Operator, Operator], &[];
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_agree_with_the_catalog() {
        let rows = JavaOverride::ALL
            .iter()
            .filter_map(|&id| Some((id, id.call()?)));
        for (id, call) in rows {
            assert_eq!(call.params.len(), id.operator().arity, "{id:?}");
            for check in call.checks() {
                let param = call.params[check.operand];
                let operator = matches!(check.wants, Wants::Operator | Wants::OperatorUnlessEmpty);
                assert_eq!(operator, param.takes_operator(), "{id:?}: {check:?}");
            }
            if let Some(method) = id.java_method() {
                assert_eq!(call.signature(), method, "{id:?}");
            }
        }
    }

    #[test]
    fn casts_precede_the_checks_of_the_method() {
        let call = JavaOverride::Quantify.call().expect("a row");
        let wants: Vec<_> = call.checks().map(|c| (c.operand, c.wants)).collect();
        assert_eq!(wants, [(1, Wants::Operator), (0, Wants::Set)]);
        let call = JavaOverride::BagOfAll.call().expect("a row");
        let wants: Vec<_> = call.checks().map(|c| (c.operand, c.wants)).collect();
        assert_eq!(wants, [(0, Wants::Operator), (1, Wants::Function)]);
    }
}
