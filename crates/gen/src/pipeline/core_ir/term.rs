//! The operands and expressions of the region program, each a pure computation or one that
//! names the site where it stops

use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultKind, FaultStage, TrapReason};
use warpspec_sema::hir::{ExprId, VarId};
use warpspec_value::canon::{CanonValue, Held};

use super::{Block, IterPlan};
use crate::pipeline::schema::Sort;

/// Identifier of an ANF temporary in a [`crate::pipeline::core_ir::CoreProgram`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TempId(pub u32);

/// Identifier of a named runtime fault site in a [`crate::pipeline::core_ir::CoreProgram`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FaultSiteId(pub u32);

/// Residual or constant value manipulated by the specializer
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CoreVal {
    Static(CanonValue),
    Dynamic(TempId, Sort),
}

/// Named fault site recorded in a [`crate::pipeline::core_ir::CoreProgram`] so every check maps to an explicit TLC fault
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FaultSite {
    pub id: FaultSiteId,
    pub cause: SiteCause,
    pub label: String,
    pub expr: Option<ExprId>,
}

/// What reaching a [`FaultSite`] means
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteCause {
    /// A module evaluation error in a composed action.
    ComposedModule,
    /// TLC raises this error here
    Fault(FaultKind),
    /// The compiled model does not know TLC's answer past here, so the run stops without one
    Trap {
        reason: TrapReason,
        /// The check stage the point belongs to
        stage: FaultStage,
    },
}

impl FaultSite {
    /// Whether a run stops here for want of TLC's answer, not because TLC raises an error
    pub(crate) fn traps(&self) -> bool {
        matches!(self.cause, SiteCause::Trap { .. })
    }

    /// The fault a run reports for a stop here: a trap carries its typed [`TrapReason`], which
    /// no report takes for an error of the model
    pub fn fault(&self) -> FaultKind {
        match self.cause {
            SiteCause::ComposedModule => FaultKind::new(FaultCause::ModuleError, FaultStage::Next),
            SiteCause::Fault(fault) => fault,
            SiteCause::Trap { reason, stage } => FaultKind::new(FaultCause::Trap(reason), stage),
        }
    }
}

/// A point of a compiled model that stops a run reaching it without an answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trap {
    /// Why the run stops there
    pub reason: TrapReason,
    /// What the compiler could not decide
    pub label: String,
    /// The source expression the point belongs to
    pub expr: Option<ExprId>,
}

/// Pure unary operations in ANF `CoreExpr`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoreUnOp {
    Not,
    /// Complement up to the highest set bit of a positive Java int, zero otherwise
    BitNot,
    Neg,
    Card,
    Domain,
    Len,
    Head,
    Tail,
}

/// Binary operations on Java's signed 32-bit integers
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BitOp {
    /// Bitwise intersection
    And,
    /// Bitwise union
    Or,
    /// Bitwise exclusive or
    Xor,
    /// Zero-fill right shift by the low five bits of the distance
    ShiftRight,
}

/// Pure binary operations in ANF `CoreExpr`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoreBinOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    /// A Java integer operation, distinct from Boolean conjunction and disjunction
    Bit(BitOp),
    Div,
    Mod,
    Pow,
    Range,
    In,
    SubsetEq,
    Append,
    Concat,
    Apply,
    And,
    Or,
}

/// A set combination on normalized operands
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SetOp {
    Union,
    Intersect,
    Difference,
}

/// How a bounded set collects results in TLC enumeration order
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Collect {
    /// Retain the single bound member when the body is true
    Filter,
    /// Evaluate the body once per context before removing duplicates
    Map,
}

/// A producer of canonical members, separate from the capacity of a stored state
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SetSource {
    /// All operands in source order, including repetitions
    Listed(Vec<CoreVal>),
    /// A binary set operation
    Combine(SetOp, CoreVal, CoreVal),
    /// Union of the members of a set of sets
    Flatten(CoreVal),
    /// All subsets in size and member order
    Power(CoreVal),
    /// What a function known at compile time gives the members of `base`, one entry of `graph`
    /// for each member it may have
    Image {
        base: CoreVal,
        graph: Vec<(CanonValue, CanonValue)>,
    },
    /// A scoped producer that evaluates its body only on live members
    Comprehension {
        kind: Collect,
        plan: IterPlan,
        body: Block,
    },
}

/// Maximum live entries of a temporary, independent of the member universe
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SetExpr {
    /// Bound on the distinct result count
    pub capacity: u32,
    /// The computation, before normalization
    pub source: SetSource,
    /// Which classes TLC may hold the members' functions in
    pub held: Held,
}

/// Most keys every function of a sort has a slot for, whichever of them it has. Past it, one
/// may be held as a list of those it has
pub const SLOTS: usize = 64;

/// The keys a loop may give a function
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PutKeys {
    /// Every key it may give
    pub(in crate::pipeline) listed: Rc<[CanonValue]>,
    /// The most of them one function has
    pub(in crate::pipeline) most: u32,
}

/// ANF expression node over [`CoreVal`] operands
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CoreExpr {
    Val(CoreVal),
    ReadVar(VarId),
    ReadPrime(VarId),
    Unary(CoreUnOp, CoreVal),
    Binary(CoreBinOp, CoreVal, CoreVal),
    Select {
        cond: CoreVal,
        then_val: CoreVal,
        else_val: CoreVal,
    },
    /// A bounded set temporary
    Set(Box<SetExpr>),
    /// The first member of a set in TLC's order, partial: the check just before it must
    /// prove `Cardinality(set) > 0`
    First(CoreVal),
    MakeSeq(Vec<CoreVal>),
    MakeRecord(Vec<(String, CoreVal)>),
    Except {
        base: CoreVal,
        key: CoreVal,
        value: CoreVal,
    },
    /// `base` with `value` at the constant `key`, whether or not `base` has the key: how a
    /// function on a domain known only at run time is built, one listed key at a time
    Insert {
        base: CoreVal,
        key: CanonValue,
        value: CoreVal,
    },
    /// `base`, which a loop over a set builds from the empty function, with `value` at `key`, a
    /// member of the set the loop has come to
    Put {
        base: CoreVal,
        key: CoreVal,
        value: CoreVal,
        domain: PutKeys,
    },
    /// `value` in the sort of the temporary it is bound to, where one of the two holds values
    /// of varying shape: a run stops at `site` on a value the sort has none for
    Convert {
        value: CoreVal,
        site: FaultSiteId,
    },
    /// `op` on whole values of varying shape, which a run stops at `site` where it fails
    Arena {
        op: ArenaOp,
        /// What is known of how TLC holds the operands
        held: Held,
        args: Vec<CoreVal>,
        site: FaultSiteId,
    },
}

/// An operation the run's arena computes as TLC does on whole canonical values of any kinds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArenaOp {
    /// Equality. Where an operand is `reflexive`, two equal handles are equal values. Without
    /// that a value may fail to equal itself, as one holding a set TLC cannot sort does
    Eq {
        reflexive: bool,
    },
    /// Test the graph directly when the receiver or its counts vary in kind
    IsABag,
    /// Membership of a whole history in Seq(Nat)
    InNatSeq,
    /// Cartesian product membership before checking the individual factors
    ProductArity(usize),
    /// Whether a record update has a string key, before checking its domain
    RecordKey,
    /// Membership of the first operand in the second
    In,
    SubsetEq,
    /// `Functions!IsInjective`
    IsInjective,
    Combine(SetOp),
    /// `lo..hi`, whose ends are integers in registers
    Interval,
    Flatten,
    Power,
    /// Core set-size check used to bound sets for `SUBSET`, `UNION`, `\cup`/`\cap`/`\`, set maps,
    /// set filters, and function constructors (raises TLC core `EvalError` on non-sets, never
    /// `FiniteSets`)
    SetSize,
    /// Exact canonical handle check `v == {}` (true only for the empty set, never faults)
    IsEmptySet,
    /// Whether the value is a set, which never faults
    IsSet,
    Card,
    /// The first member of a set in TLC's order, which an empty one fails to give
    First,
    Domain,
    /// Function validation for standard-module operators (`Bags!BagToSet`, `FoldFunction`,
    /// `FoldFunctionOnSet`, `FoldBag`), raising `ModuleError` on non-functions
    ModuleDomain,
    /// Core tuple length check for tuple-binder destructuring (`<<a, b>> \in S`), rejecting
    /// strings and non-sequences with TLC core `EvalError`
    TupleLen,
    Len,
    Head,
    Tail,
    Append,
    Concat,
    /// `SubSeq`, whose bounds are integers in registers
    SubSeq,
    Apply,
    Except,
    /// `x :> y`
    Single,
    /// `f @@ g`
    Merge,
}

impl ArenaOp {
    /// The sorts of the operands and of the result
    pub fn sorts(self) -> (&'static [Sort], Sort) {
        const ANY: Sort = Sort::Dynamic;
        match self {
            Self::Eq { .. } | Self::In | Self::SubsetEq | Self::IsEmptySet => {
                (&[ANY, ANY], Sort::Bool)
            }
            Self::IsABag
            | Self::IsInjective
            | Self::InNatSeq
            | Self::ProductArity(_)
            | Self::RecordKey
            | Self::IsSet => (&[ANY], Sort::Bool),
            Self::SetSize | Self::Card | Self::TupleLen | Self::Len => (&[ANY], Sort::Int),
            Self::Flatten
            | Self::Power
            | Self::First
            | Self::Domain
            | Self::ModuleDomain
            | Self::Head
            | Self::Tail => (&[ANY], ANY),
            Self::Combine(_)
            | Self::Append
            | Self::Concat
            | Self::Apply
            | Self::Single
            | Self::Merge => (&[ANY, ANY], ANY),
            Self::Except => (&[ANY, ANY, ANY], ANY),
            Self::SubSeq => (&[ANY, Sort::Int, Sort::Int], ANY),
            Self::Interval => (&[Sort::Int, Sort::Int], ANY),
        }
    }

    /// The TLC fault cause owned by this operator when it fails at run time
    pub const fn fault_cause(self) -> FaultCause {
        match self {
            Self::Eq { .. }
            | Self::IsABag
            | Self::In
            | Self::SubsetEq
            | Self::IsEmptySet
            | Self::IsSet
            | Self::Combine(_)
            | Self::Interval
            | Self::Flatten
            | Self::Power
            | Self::SetSize
            | Self::First
            | Self::Domain
            | Self::TupleLen
            | Self::ProductArity(_)
            | Self::RecordKey
            | Self::Apply
            | Self::Except => FaultCause::EvalError,
            Self::IsInjective
            | Self::InNatSeq
            | Self::Card
            | Self::ModuleDomain
            | Self::Len
            | Self::Head
            | Self::Tail
            | Self::Append
            | Self::Concat
            | Self::SubSeq
            | Self::Single
            | Self::Merge => FaultCause::ModuleError,
        }
    }
}
