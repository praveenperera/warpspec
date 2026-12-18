//! TLC constant processing and reuse of evaluated values

use crate::Level;
use crate::overrides::{JavaOverride, OverrideEffect};

/// How SpecProcessor resolves a definition in the module's startup walk
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionSlot {
    /// The name can already hold a value computed at an earlier slot
    Own,
    /// A replaced name still points at the target definition, not its saved value
    Replacement,
}

impl DefinitionSlot {
    /// Selects whether lookup returns a stored value or the target's body
    pub fn of<T: PartialEq>(original: T, target: T) -> Self {
        if original == target {
            Self::Own
        } else {
            Self::Replacement
        }
    }
}

/// What SpecProcessor retains after a successful evaluation
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Startup {
    /// Evaluate in the caller's context
    #[default]
    PerUse,
    /// Keep the result of the definition
    Value,
    /// Keep a recursive function's domain and defer its entries until application
    Domain,
}

impl Startup {
    /// Selects the cached object for a definition eligible for constant processing
    pub fn of(level: Level, eligible: bool, recursive_function: bool) -> Self {
        match (level, eligible, recursive_function) {
            (Level::Constant, true, true) => Self::Domain,
            (Level::Constant, true, false) => Self::Value,
            _ => Self::PerUse,
        }
    }

    /// Whether a reference can read the computed value directly
    pub fn keeps_value(self) -> bool {
        self == Self::Value
    }

    /// Whether application shares the original domain
    pub fn keeps_domain(self) -> bool {
        self == Self::Domain
    }
}

impl JavaOverride {
    /// Operators whose values depend on the active checker even with constant arguments
    pub fn per_use(self) -> bool {
        matches!(
            self,
            Self::TlcGet
                | Self::Trace
                | Self::CounterExample
                | Self::Counts
                | Self::TlcCache
                | Self::PickSuccessor
        )
    }

    /// Whether the operator can change what a later file read observes
    pub fn changes_files(self) -> bool {
        self.operator().effect.requires_permission() && !matches!(self, Self::Print | Self::PrintT)
    }

    /// Whether evaluation can change a numbered TLC register. A definition
    /// selected by name can call a writer outside the static call graph
    pub fn may_write_registers(self) -> bool {
        matches!(
            self,
            Self::TlcSet | Self::TlcGetAndSet | Self::TlcEvalDefinition
        )
    }

    /// Whether evaluating a constant needs its position in TLC's startup order
    pub fn startup_eager(self) -> bool {
        !self.pure() && !self.per_use()
    }

    /// Whether the operation observes or changes the outside world or consumes a draw
    pub fn observable_io(self) -> bool {
        matches!(
            self.operator().effect,
            OverrideEffect::Read
                | OverrideEffect::Write
                | OverrideEffect::Process
                | OverrideEffect::Random
        )
    }

    /// Whether an extra evaluation can change a value or leave a visible effect
    pub fn shows_when_repeated(self, changes_files: bool) -> bool {
        match self {
            Self::AnySet
            | Self::FoldBag
            | Self::DyadicReduce
            | Self::ChiSquare
            | Self::Warshall
            | Self::CausalOrder
            | Self::Nat
            | Self::NatAdd
            | Self::NatSub
            | Self::NatMul
            | Self::NatLt
            | Self::NatLe
            | Self::NatGt
            | Self::NatGe
            | Self::NatRange
            | Self::NatDiv
            | Self::NatMod
            | Self::NatPow
            | Self::Int
            | Self::IntNat
            | Self::IntAdd
            | Self::IntSub
            | Self::IntMul
            | Self::IntLt
            | Self::IntLe
            | Self::IntGt
            | Self::IntGe
            | Self::IntRange
            | Self::IntNeg
            | Self::IntDiv
            | Self::IntMod
            | Self::IntPow
            | Self::Seq
            | Self::Len
            | Self::Head
            | Self::Tail
            | Self::Append
            | Self::Concat
            | Self::SubSeq
            | Self::SelectSeq
            | Self::IsFiniteSet
            | Self::Cardinality
            | Self::ToString
            | Self::Assert
            | Self::MakeFcn
            | Self::CombineFcn
            | Self::SortSeq
            | Self::Permutations
            | Self::Any
            | Self::TlcEval
            | Self::AssertError
            | Self::ToTrace
            | Self::TlcNoOp
            | Self::EmptyBag
            | Self::IsABag
            | Self::BagCardinality
            | Self::BagIn
            | Self::CopiesIn
            | Self::BagCup
            | Self::BagDiff
            | Self::BagUnion
            | Self::SubBagEq
            | Self::BagOfAll
            | Self::BagToSet
            | Self::SetToBag
            | Self::And
            | Self::Or
            | Self::Xor
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::BitNot
            | Self::BitShiftR
            | Self::ToCbor
            | Self::Factorial
            | Self::Choose
            | Self::Quantify
            | Self::KSubset
            | Self::FoldSet
            | Self::IsInjective
            | Self::AntiFunction
            | Self::FoldFunction
            | Self::FoldFunctionOnSet
            | Self::Range
            | Self::SimplePath
            | Self::AreConnectedIn
            | Self::IsStronglyConnected
            | Self::IoEnv
            | Self::Atoi
            | Self::ToJson
            | Self::ToJsonArray
            | Self::ToJsonObject
            | Self::SvgElemToString
            | Self::NodeOfRingNetwork
            | Self::NodesOfDirectedMultiGraph
            | Self::PointOnLine
            | Self::SetToSeq
            | Self::SetToSeqs
            | Self::Contains
            | Self::LongestCommonPrefix
            | Self::FoldSeq
            | Self::FoldLeft
            | Self::FoldRight
            | Self::FoldLeftDomain
            | Self::FoldRightDomain
            | Self::IsPrefix
            | Self::SelectInSeq
            | Self::SelectInSubSeq
            | Self::SelectLastInSeq
            | Self::SelectLastInSubSeq
            | Self::RemoveFirst
            | Self::RemoveFirstMatch
            | Self::ReplaceFirstSubSeq
            | Self::ReplaceAllSubSeqs
            | Self::Suffixes
            | Self::AllSubSeqs
            | Self::UndirectedSimplePath
            | Self::UndirectedAreConnectedIn
            | Self::ConnectedComponents => false,
            Self::CborDeserialize
            | Self::CsvRead
            | Self::CsvRecords
            | Self::Deserialize
            | Self::IoDeserialize
            | Self::JsonDeserialize
            | Self::NdJsonDeserialize
            | Self::TraceDeserialize => changes_files,
            Self::Print
            | Self::PrintT
            | Self::JavaTime
            | Self::RandomElement
            | Self::TlcGet
            | Self::TlcSet
            | Self::PickSuccessor
            | Self::CounterExample
            | Self::Trace
            | Self::TlcDefer
            | Self::TlcModelValue
            | Self::TlcCache
            | Self::TlcFp
            | Self::TlcEvalDefinition
            | Self::TlcGetOrDefault
            | Self::TlcGetAndSet
            | Self::FromCbor
            | Self::CborSerialize
            | Self::CsvWrite
            | Self::CsvWriteRecord
            | Self::IoExec
            | Self::IoEnvExec
            | Self::IoExecTemplate
            | Self::IoEnvExecTemplate
            | Self::Serialize
            | Self::IoSerialize
            | Self::JsonSerialize
            | Self::NdJsonSerialize
            | Self::RandomSubset
            | Self::RandomSetOfSubsets
            | Self::RandomSubsetSet
            | Self::TestRandomSetOfSubsets
            | Self::RandomSetOfSubsetsSet
            | Self::SvgSerialize
            | Self::Host
            | Self::Clock
            | Self::TraceSerialize
            | Self::TraceState
            | Self::DotDiGraph
            | Self::JsonState
            | Self::Counts => true,
        }
    }

    /// Whether the result can be reused solely on the basis of arguments and state
    pub fn pure(self) -> bool {
        self.operator().effect == OverrideEffect::Pure
    }

    /// File writers supported during sequential state enumeration
    pub fn runtime_writer(self) -> bool {
        matches!(
            self,
            Self::JsonSerialize | Self::CsvWrite | Self::CsvWriteRecord | Self::CborSerialize
        )
    }
}
