//! TLC evaluation entry, application order and reuse of evaluated values

use crate::Level;
use crate::hir::{BuiltinId, Expr, ExprKind, Lambda, LocalSlot, OpId, Ops};
use crate::overrides::{JavaOverride, OverrideEffect};

/// How TLC handles the conjuncts after the last assignment in Next
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AfterAssigned {
    /// Test each remaining predicate once, short-circuiting alternatives
    #[default]
    Test,
    /// Keep enumerating alternatives, as under `-nowarning` or in ENABLED
    Walk,
}

/// The state being constructed by an action walk
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Walk {
    /// Assign unprimed variables
    Init,
    /// Assign primed variables
    Next(AfterAssigned),
}

/// How Tool enters an expression, independent of its syntactic level
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Entry {
    /// An initial predicate that can still assign variables
    Init,
    /// A successor predicate that can still assign variables
    PartialNext,
    /// A complete successor still enumerated under `-nowarning`
    EnumerateNext,
    /// An initial predicate after the last assignment
    BoundInit,
    /// A successor predicate after the last assignment
    BoundNext,
    /// A value, including an assignment's right side or a checked predicate
    Value,
}

impl Walk {
    /// Selects the continuation rule of Tool.getInitStates and Tool.getNextStates0
    pub fn entry<T>(self, slots: &[T], assigned: impl Fn(&T) -> bool) -> Entry {
        let complete = !slots.is_empty() && slots.iter().all(assigned);
        match (self, complete) {
            (Self::Init, false) => Entry::Init,
            (Self::Init, true) => Entry::BoundInit,
            (Self::Next(_), false) => Entry::PartialNext,
            (Self::Next(AfterAssigned::Test), true) => Entry::BoundNext,
            (Self::Next(AfterAssigned::Walk), true) => Entry::EnumerateNext,
        }
    }
}

impl Entry {
    /// Every evaluation entry mode in canonical order
    pub const ALL: [Self; 6] = [
        Self::Init,
        Self::PartialNext,
        Self::EnumerateNext,
        Self::BoundInit,
        Self::BoundNext,
        Self::Value,
    ];

    /// Exhaustive index into [`Self::ALL`] so adding a variant requires updating `ALL`
    pub const fn index(self) -> usize {
        match self {
            Self::Init => 0,
            Self::PartialNext => 1,
            Self::EnumerateNext => 2,
            Self::BoundInit => 3,
            Self::BoundNext => 4,
            Self::Value => 5,
        }
    }
}

const _: () = {
    let mut i = 0;
    while i < Entry::ALL.len() {
        assert!(Entry::ALL[i].index() == i);
        i += 1;
    }
};

impl Entry {
    /// Whether the expression must return a value rather than extend a state
    pub fn evaluates_value(self) -> bool {
        matches!(self, Self::Value | Self::BoundInit | Self::BoundNext)
    }

    /// Tool.getInitStatesAppl alone omits KeepLazy on a function target
    pub fn function_target(self) -> FunctionTarget {
        match self {
            Self::Init => FunctionTarget::Reduce,
            Self::PartialNext
            | Self::EnumerateNext
            | Self::BoundInit
            | Self::BoundNext
            | Self::Value => FunctionTarget::KeepLazy,
        }
    }
}

/// The control TLC passes to the function operand, not to its key
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionTarget {
    /// Build a nonrecursive function on reducible domains before the key
    Reduce,
    /// Enter only the selected body of an unbuilt function
    KeepLazy,
}

/// Whether TLC can materialize a function before application
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constructor {
    /// A recursive function retains its parameter domains
    Recursive,
    /// All bounds are reducible sets
    Reducible,
    /// A bound prevents eager construction
    Unreduced,
}

impl Constructor {
    /// Bounds known to be reducible without resolving names or evaluating operands
    pub fn listed_bound(set: &Expr) -> bool {
        // configuration sets name their members one by one
        matches!(
            set.kind,
            ExprKind::Const(_)
                | ExprKind::SetEnum(_)
                | ExprKind::SetMap(..)
                | ExprKind::Builtin(BuiltinId::Boolean | BuiltinId::Range, _)
        )
    }

    /// Classify the evaluated bounds before deciding whether to build any entries
    pub fn of(recursive: bool, reducible: impl IntoIterator<Item = bool>) -> Self {
        if recursive {
            Self::Recursive
        } else if reducible.into_iter().all(|bound| bound) {
            Self::Reducible
        } else {
            Self::Unreduced
        }
    }

    /// Only a reducible constructor outside KeepLazy builds before the key
    pub fn builds(self, target: FunctionTarget) -> bool {
        self == Self::Reducible && target == FunctionTarget::Reduce
    }

    /// The control an unbuilt function evaluated under `target` keeps for its entries, which it
    /// reads them under but where an application brings its own
    pub fn entries(self, target: FunctionTarget) -> FunctionTarget {
        match self {
            Self::Recursive => FunctionTarget::KeepLazy,
            Self::Reducible | Self::Unreduced => target,
        }
    }
}

/// A resolved operator actual, retaining the lexical scope needed for capture
#[derive(Clone, Copy, Debug)]
pub enum OperatorSource<'p> {
    /// A module definition
    Global(OpId),
    /// An anonymous operator in the caller's scope
    Lambda(&'p Lambda),
    /// An operator parameter or a local definition
    Local(LocalSlot),
}

impl<'p> OperatorSource<'p> {
    /// Resolve an operator argument before any value evaluation
    pub fn of(a: &'p Expr) -> Option<Self> {
        match &a.kind {
            ExprKind::OpRef(id) => Some(Self::Global(*id)),
            ExprKind::Lambda(l) => Some(Self::Lambda(l)),
            ExprKind::Local(s) => Some(Self::Local(*s)),
            ExprKind::CallLocal(s, args) if args.is_empty() => Some(Self::Local(*s)),
            _ => None,
        }
    }
}

/// Whether the operator argument `a` names an operator nothing defines, which TLC passes on
/// and fails on only where a callee applies it. The resolver gives an operator position a
/// name, a LAMBDA, a refusal or this error, so an error there is never a failed value
pub fn undefined_operator(a: &Expr) -> bool {
    matches!(a.kind, ExprKind::EvalError(_))
}

/// When an ordinary operator or LAMBDA evaluates a value argument
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Defer {
    /// Substitute on each use in the changing action state
    EachUse,
    /// Evaluate on first demand and reuse while the state and control permit
    FirstUse,
    /// Substitute a value read at most once
    Once,
}

impl Defer {
    /// Value evaluation can omit storage for an argument read at most once
    pub fn value(read_once: bool) -> Self {
        if read_once {
            Self::Once
        } else {
            Self::FirstUse
        }
    }
}

/// What Tool.evalImplOpArgKind hands a Java method in an operator position
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JavaOperator {
    /// The operator or lambda, applied only when the method calls it
    Callable,
    /// Lookup replaced the definition by its numeral or string body
    Literal,
}

impl JavaOperator {
    /// Classifies the resolved definition, not the spelling of its use
    pub fn of(literal_body: bool) -> Self {
        if literal_body {
            Self::Literal
        } else {
            Self::Callable
        }
    }
}

impl Expr {
    /// The result of the lowered function helper after a successful domain check
    pub fn function_result(&self) -> Option<&Expr> {
        let ExprKind::Case(arms, None) = &self.kind else {
            return None;
        };
        let [(_, result)] = arms.as_slice() else {
            return None;
        };
        Some(result)
    }
}

/// The source of a recursive application helper's domain
impl Ops {
    /// The function whose startup domain the helper must reuse, if any
    pub fn saved_domain_owner(&self, helper: OpId) -> Option<OpId> {
        self[helper]
            .rec_dom_owner
            .filter(|&id| self[id].startup.keeps_domain())
    }
}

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
            | Self::Strings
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
