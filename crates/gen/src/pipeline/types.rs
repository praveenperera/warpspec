//! Shared typed contracts across the compiler pipeline passes (`analysis`, `schema`,
//! `core_ir`, `specialize`, and `lower`)
//!
//! These types depend only on `warpspec-abi`, `warpspec-sema`, `warpspec-value`, and
//! `warpspec-lir`. They never reference `warpspec-tlc-value` or any staging context

use std::collections::BTreeMap;
use std::fmt;
use std::num::NonZeroU64;

use warpspec_abi::wire::claim::{ArtifactId, Encoding, Request};
use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::budget::{BudgetExceeded, NODE_LIMIT};
use warpspec_lir::ir::LayoutId;
use warpspec_lir::meta::ChecksRefusal;
use warpspec_lir::{ProbeModule, VerifiedModule};
use warpspec_sema::hir::{ExprId, OpId, VarId};
use warpspec_sema::startup::{PackedModel, StartupIdentity};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::Tree;
use warpspec_value::canon::{AdmissionError, CanonValue};
use warpspec_value::error::ResourceStop;

use super::lower::LowerError;

pub use warpspec_sema::startup::{
    CompileRequest, CompileTarget, EffectGrant, ModelPurpose, ProbePlatform,
};

/// Knobs governing schema selection and integer widths. What the model is for and where it
/// runs is the compiler input's [`CompileRequest`], which no pass takes from anywhere else
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompileOptions {
    /// Explicit bit width for open-sided integers (`--int-bits`)
    pub int_bits: Option<u32>,
    /// Override sequence word capacity (`--seq-words`)
    pub seq_words: Option<u32>,
    /// Override sparse-set element capacity (`--set-cap`)
    pub set_cap: Option<u32>,
    /// Reserve an extra entry for a constrained sequence
    pub seq_cap_room: bool,
    /// Refuse a proven width beyond the requested room rather than enlarge it
    pub no_auto_widen: bool,
    /// Largest allowed generated model, in bytes
    pub max_code_bytes: Option<NonZeroU64>,
    /// Largest allowed number of core temporaries
    pub max_temps: Option<GenerationLimit>,
}

/// Whether a generation limit permits another engine to check the model
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenerationLimit {
    /// The compiler's own limit permits interpreter fallback
    Automatic(NonZeroU64),
    /// A caller's limit stops the check
    Requested(NonZeroU64),
}

impl GenerationLimit {
    pub(super) fn ceiling(self) -> NonZeroU64 {
        match self {
            Self::Automatic(n) | Self::Requested(n) => n,
        }
    }
}

/// A proved storage need beyond the room the caller permitted
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EncodingLimit {
    /// Bits needed for a state integer
    Integer { bits: u32, available: u32 },
    /// Entries needed for a state sequence
    Sequence { len: u32, available: u32 },
    /// Members needed by a kept set
    Set { len: u32, available: u32 },
}

impl fmt::Display for EncodingLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Integer { bits, available } => {
                write!(f, "needs {bits} integer bits, has {available}")
            }
            Self::Set { len, available } => write!(f, "needs {len} set members, has {available}"),
            Self::Sequence { len, available } => {
                write!(f, "needs {len} sequence entries, has {available}")
            }
        }
    }
}

/// The resource measured against a generation limit
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Budget {
    /// Size of the generated Rust model
    CodeBytes,
    /// Number of temporaries in the core program
    Temporaries,
}

/// Why the compiler did not produce a runnable model
///
/// Strictly distinct from `warpspec_value::TlcError`: a decline is never catchable as a TLA+
/// runtime error and never changes an answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclineReason {
    /// Expansion work exceeded the fixed compiler limit
    Expansion(BudgetExceeded),
    /// The generated artifact exceeds a generation limit
    Budget {
        what: Budget,
        size: u64,
        limit: GenerationLimit,
    },
    /// Init faults before producing any state for a compiled search
    InitialEvaluation,
    /// A mathematical integer exceeds the canonical representation
    IntegerWidth,
    /// A state check needs an arithmetic diagnostic absent from the invariant code
    StateArithmetic,
    /// A named slot exceeds its fixed width before the search starts
    Encoding { name: String, limit: EncodingLimit },
    /// Behavior depends on TLC Java class, insertion order, normalization history, or lazy
    /// caching (Class C)
    IdentitySensitive {
        op: Option<OpId>,
        expr: Option<ExprId>,
        why: String,
    },
    /// A reachable startup constant, memo, domain, or register did not admit as a canonical
    /// value
    StartupAdmission { slot: String, err: AdmissionError },
    /// An effectful operation (Class D) is disallowed on this target or unsupported by the
    /// compiled runtime
    UnsupportedEffect { op: Option<OpId>, why: String },
    /// A recursive operator cycle cannot be compiled cleanly within static or loop bounds
    UnboundedRecursion { scc: Vec<OpId>, why: String },
    /// The device cannot resolve a handle held by this state variable or temporary
    InternedHandle { variable: Option<(VarId, String)> },
    /// State or field encoding exceeds checked bit-width or word limits
    LayoutLimit { var: Option<VarId>, why: String },
    /// A limit of the engine, not of TLC, stopped evaluation at compile time, such as a value
    /// larger than the canonical store builds: the stop's own cause, never a TLC error
    ResourceLimit {
        expr: Option<ExprId>,
        stop: ResourceStop,
    },
    /// TLC may raise its `-maxSetSize` error building a set here: a vector it grows may pass
    /// `limit` (`max(10, -maxSetSize)`) with `entries`, or with a count nothing bounds
    UnboundedSet {
        expr: Option<ExprId>,
        entries: Option<u64>,
        limit: u64,
    },
    /// A valid TLA+ construct not yet lowered by the compiled pipeline
    UnsupportedFeature { why: String },
    /// A GPU's liveness pass cannot make the temporal checks of a module the CPU searches run
    DeviceLiveness(ChecksRefusal),
    /// A temporal PROPERTY under both a VIEW and a SYMMETRY, which no compiled search checks,
    /// so a verdict without it could differ from TLC's. The name is the PROPERTY as TLC
    /// reports it
    UncompiledTemporal { name: String },
}

impl DeclineReason {
    /// The source expression the decline is about, where it names one
    pub fn expr(&self) -> Option<ExprId> {
        match self {
            Self::IdentitySensitive { expr, .. }
            | Self::ResourceLimit { expr, .. }
            | Self::UnboundedSet { expr, .. } => *expr,
            Self::Expansion(_)
            | Self::Budget { .. }
            | Self::InitialEvaluation
            | Self::IntegerWidth
            | Self::StateArithmetic
            | Self::Encoding { .. }
            | Self::StartupAdmission { .. }
            | Self::UnsupportedEffect { .. }
            | Self::UnboundedRecursion { .. }
            | Self::InternedHandle { .. }
            | Self::LayoutLimit { .. }
            | Self::UnsupportedFeature { .. }
            | Self::DeviceLiveness(_)
            | Self::UncompiledTemporal { .. } => None,
        }
    }
}

impl From<BudgetExceeded> for DeclineReason {
    fn from(e: BudgetExceeded) -> Self {
        Self::Expansion(e)
    }
}

impl fmt::Display for DeclineReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Expansion(e) => write!(
                f,
                "expansion needs {} nodes, exceeding the limit of {NODE_LIMIT}",
                e.size
            ),
            Self::Budget { what, size, limit } => {
                let what = match what {
                    Budget::CodeBytes => "generated Rust bytes (--max-code-mb)",
                    Budget::Temporaries => "temporary count (--max-temps)",
                };
                write!(f, "{what}: {size} exceeds the limit of {}", limit.ceiling())
            }
            Self::InitialEvaluation => f.write_str("Init fails before the first state"),
            Self::StateArithmetic => {
                f.write_str("an arithmetic fault in a state check needs interpreter evidence")
            }
            Self::IntegerWidth => {
                f.write_str("integer outside the compiled signed 32-bit representation")
            }
            Self::Encoding { name, limit } => write!(f, "encoding overflow: {name} {limit}"),
            Self::IdentitySensitive { why, .. } => write!(f, "identity-sensitive: {why}"),
            Self::StartupAdmission { slot, err } => {
                write!(f, "startup {slot} is not canonical: {err}")
            }
            Self::UnsupportedEffect { why, .. } => write!(f, "unsupported effect: {why}"),
            Self::UnboundedRecursion { why, .. } => write!(f, "unbounded recursion: {why}"),
            Self::InternedHandle { variable } => match variable {
                Some((_, name)) => write!(
                    f,
                    "variable `{name}` holds handles into the interned-value arena"
                ),
                None => f.write_str("a temporary needs the CPU's interned-value arena"),
            },
            Self::LayoutLimit { why, .. } => write!(f, "layout limit: {why}"),
            Self::ResourceLimit { stop, .. } => write!(f, "resource limit: {stop}"),
            Self::UnboundedSet {
                entries: Some(n),
                limit,
                ..
            } => write!(
                f,
                "set size: building {n} entries may pass TLC's limit of {limit}"
            ),
            Self::UnboundedSet { limit, .. } => {
                write!(
                    f,
                    "set size: no bound proves a set build stays within TLC's limit of {limit}"
                )
            }
            Self::UnsupportedFeature { why } => write!(f, "unsupported feature: {why}"),
            Self::DeviceLiveness(refusal) => write!(f, "{refusal}"),
            Self::UncompiledTemporal { name } => write!(
                f,
                "the compiled search does not check the temporal property {name} under both a VIEW and a SYMMETRY"
            ),
        }
    }
}

impl std::error::Error for DeclineReason {}

/// Summary of Class D effects reachable from an expression or operator
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct EffectSummary {
    pub reads_registers: bool,
    pub writes_registers: bool,
    pub prints: bool,
    pub draws: bool,
    pub writes_files: bool,
    pub reads_seen_states: bool,
    pub unknown_call: bool,
}

impl EffectSummary {
    /// Whether any effect is present
    pub const fn any(self) -> bool {
        self.reads_registers
            || self.writes_registers
            || self.prints
            || self.draws
            || self.writes_files
            || self.reads_seen_states
            || self.unknown_call
    }

    /// Monotone join of two effect summaries
    pub const fn join(self, other: Self) -> Self {
        Self {
            reads_registers: self.reads_registers || other.reads_registers,
            writes_registers: self.writes_registers || other.writes_registers,
            prints: self.prints || other.prints,
            draws: self.draws || other.draws,
            writes_files: self.writes_files || other.writes_files,
            reads_seen_states: self.reads_seen_states || other.reads_seen_states,
            unknown_call: self.unknown_call || other.unknown_call,
        }
    }
}

/// Checked bit-width newtype preventing silent `u32` wrap or overflow in layout calculations
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Width(u32);

impl Width {
    /// Zero bits
    pub const ZERO: Self = Self(0);

    /// Construct a checked bit width
    pub const fn new(bits: u32) -> Self {
        Self(bits)
    }

    /// Raw bit count
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Checked addition of two bit widths
    pub fn try_add(self, rhs: Self, var: Option<VarId>) -> Result<Self, DeclineReason> {
        self.0
            .checked_add(rhs.0)
            .map(Self)
            .ok_or_else(|| DeclineReason::LayoutLimit {
                var,
                why: format!("bit width overflow adding {} and {}", self.0, rhs.0),
            })
    }

    /// Checked multiplication of a bit width by a count
    pub fn try_mul(self, count: u32, var: Option<VarId>) -> Result<Self, DeclineReason> {
        self.0
            .checked_mul(count)
            .map(Self)
            .ok_or_else(|| DeclineReason::LayoutLimit {
                var,
                why: format!("bit width overflow multiplying {} by {count}", self.0),
            })
    }

    /// Minimum bits required to encode `count` distinct values (`0` for `<= 1`)
    pub fn try_bits_for_count(count: u64, var: Option<VarId>) -> Result<Self, DeclineReason> {
        if count <= 1 {
            return Ok(Self::ZERO);
        }
        let bits = 64 - (count - 1).leading_zeros();
        if bits > 64 {
            return Err(DeclineReason::LayoutLimit {
                var,
                why: format!("value cardinality {count} exceeds 64-bit encoding"),
            });
        }
        Ok(Self(bits))
    }

    /// Number of 64-bit words needed to store this bit width
    pub const fn words_u64(self) -> u64 {
        (self.0 as u64).div_ceil(64)
    }
}

/// Mathematical value sort inferred by abstract interpretation (distinct from [`Bounds`] and
/// [`VarRepr`])
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// Uninhabited / not yet constrained
    Bottom,
    Bool,
    Int,
    Str,
    Model,
    Set(Box<Sort>),
    Seq(Box<Sort>),
    Tuple(Vec<Sort>),
    Record(BTreeMap<String, Sort>),
    /// Alternative record domains, indexed by their sorted field names
    Variants(Vec<BTreeMap<String, Sort>>),
    Function {
        dom: Box<Sort>,
        range: Box<Sort>,
    },
    /// Valid canonical value whose shape varies across states; uses interned arena fallback
    Dynamic,
}

/// Finite bounds or cardinalities inferred separately from [`Sort`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bounds {
    /// Unconstrained / bottom
    None,
    /// Integer interval with flags tracking whether either side was left open
    IntRange {
        min: i64,
        max: i64,
        open_low: bool,
        open_high: bool,
    },
    /// Closed finite enumeration of canonical values in TLC order
    FiniteDomain(Vec<CanonValue>),
    /// Sequence with bounded length and element bounds
    SeqLen { max_len: u32, elem: Box<Bounds> },
    /// Fixed-arity tuple bounds
    Tuple(Vec<Bounds>),
    /// Fixed-field record bounds
    Record(BTreeMap<String, Bounds>),
    /// Functions whose domains differ: every key one of them has, once each in TLC's order,
    /// and the bounds of the values at them. A function whose domain never changes is a
    /// [`Bounds::Tuple`] of its keys and range instead
    Map {
        universe: Vec<CanonValue>,
        range: Box<Bounds>,
    },
    /// Bounded-cardinality set bounds
    SetCap { max_len: u32, elem: Box<Bounds> },
    /// Unbounded or heterogeneous shape requiring interned handles
    Dynamic,
}

/// Concrete storage representation chosen once from `(Sort, Bounds, CompileOptions)`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VarRepr {
    Bool,
    Int {
        min: i64,
        max: i64,
        bits: Width,
    },
    Enum {
        values: Vec<CanonValue>,
        bits: Width,
    },
    BitSet {
        universe: Vec<CanonValue>,
        bits: Width,
    },
    SparseSet {
        cap: u32,
        elem: Box<VarRepr>,
    },
    Seq {
        max_len: u32,
        elem: Box<VarRepr>,
        word_bits: Width,
    },
    Tuple(Vec<VarRepr>),
    Record(Vec<(String, VarRepr)>),
    Function {
        keys: Vec<CanonValue>,
        range: Box<VarRepr>,
    },
    /// A function whose domain changes between states: one presence bit per key of `universe`,
    /// in TLC's order, then one slot per key, all zero bits where the key is absent, so equal
    /// functions pack to equal words. The empty function, a sequence and a record are such
    /// functions too
    Map {
        universe: Vec<CanonValue>,
        range: Box<VarRepr>,
    },
    /// Handle into the canonical `warpspec-intern` arena (CPU-only)
    Interned,
}

/// Packed layout of one state variable or view slot
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarLayout {
    pub var: VarId,
    pub name: String,
    pub sort: Sort,
    pub bounds: Bounds,
    pub repr: VarRepr,
    pub bit_offset: Width,
    pub bit_width: Width,
    pub(crate) placement: super::schema::Placement,
}

/// Complete fixed-word layout of a state (or `VIEW`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateSchema {
    pub vars: Vec<VarLayout>,
    pub state_words: u64,
    pub total_bits: Width,
    pub uses_intern: bool,
}

/// Immutable output of the monotone schema and layout pass
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutPlan {
    pub schema: StateSchema,
    pub view: Option<StateSchema>,
    /// Whether TLC reduces by the cfg's SYMMETRY, which one that moves no value leaves unset
    pub has_symmetry: bool,
    pub has_constraints: bool,
    pub has_action_constraints: bool,
    pub has_pruned_checks: bool,
    pub has_liveness: bool,
}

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
    /// True when TLC raises this fault inside action composition (`A \cdot B`)
    pub composed: bool,
}

/// What reaching a [`FaultSite`] means
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteCause {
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
    /// The fault a run reports for a stop here: a trap's is the engine's own limit, which no
    /// report takes for an error of the model
    pub fn fault(&self) -> FaultKind {
        match self.cause {
            SiteCause::Fault(fault) => fault,
            SiteCause::Trap { stage, .. } => FaultKind::new(FaultCause::EncodingLimit, stage),
        }
    }

    /// The typed reason when this site traps a compiled run without an answer
    pub fn trap_reason(&self) -> Option<TrapReason> {
        match self.cause {
            SiteCause::Fault(_) => None,
            SiteCause::Trap { reason, .. } => Some(reason),
        }
    }
}

/// Why a compiled model stops at a point rather than go on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TrapReason {
    /// A construct the compiler does not lower
    Unsupported,
    /// A result that depends on the order TLC lists a set in, which its Java form decides
    SetOrder,
    /// A set TLC may refuse to build under its `-maxSetSize`
    SetCharge,
    /// Values of kinds TLC compares only by their Java class
    MixedKinds,
    /// A value outside the values a stored set can hold
    OutsideUniverse,
    /// More entries than a register or a stored form holds
    Capacity,
    /// An integer interval wider than its register
    IntervalRoom,
    /// Recursion deeper than the compiled levels
    RecursionDepth,
}

impl TrapReason {
    /// Stable snake-case name for this trap reason
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::SetOrder => "set_order",
            Self::SetCharge => "set_charge",
            Self::MixedKinds => "mixed_kinds",
            Self::OutsideUniverse => "outside_universe",
            Self::Capacity => "capacity",
            Self::IntervalRoom => "interval_room",
            Self::RecursionDepth => "recursion_depth",
        }
    }

    /// The reason a path the compiler declines for `reason` stops a run that takes it, none
    /// for a decline that is about the whole check
    pub fn of(reason: &DeclineReason) -> Option<Self> {
        Some(match reason {
            DeclineReason::IdentitySensitive { .. } => Self::SetOrder,
            DeclineReason::UnboundedSet { .. } => Self::SetCharge,
            DeclineReason::UnsupportedFeature { .. } => Self::Unsupported,
            DeclineReason::ResourceLimit { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::IntegerWidth => Self::Capacity,
            DeclineReason::UnboundedRecursion { .. } => Self::RecursionDepth,
            DeclineReason::Expansion(_)
            | DeclineReason::Budget { .. }
            | DeclineReason::InitialEvaluation
            | DeclineReason::StateArithmetic
            | DeclineReason::Encoding { .. }
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnsupportedEffect { .. }
            | DeclineReason::InternedHandle { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. } => return None,
        })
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
    Neg,
    Card,
    Domain,
    Len,
    Head,
    Tail,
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
    Div,
    Mod,
    Pow,
    Range,
    In,
    SubsetEq,
    Append,
    Concat,
    Apply,
    Single,
    Merge,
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
    /// A scoped producer that evaluates its body only on live members
    Comprehension {
        kind: Collect,
        plan: super::core_ir::IterPlan,
        body: super::core_ir::Block,
    },
}

/// Maximum live entries of a temporary, independent of the member universe
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SetExpr {
    /// Bound on the distinct result count
    pub capacity: u32,
    /// The computation, before normalization
    pub source: SetSource,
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
    /// `value` in the sort of the temporary it is bound to, where one of the two holds values
    /// of varying shape: a run stops at `site` on a value the sort has none for
    Convert {
        value: CoreVal,
        site: FaultSiteId,
    },
    /// `op` on whole values of varying shape, which a run stops at `site` where it fails
    Arena {
        op: ArenaOp,
        args: Vec<CoreVal>,
        site: FaultSiteId,
    },
}

/// An operation the run's arena computes as TLC does on whole canonical values of any kinds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArenaOp {
    Eq,
    /// Membership of the first operand in the second
    In,
    SubsetEq,
    Combine(SetOp),
    Flatten,
    Power,
    Card,
    /// The first member of a set in TLC's order, which an empty one fails to give
    First,
    Domain,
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
            Self::Eq | Self::In | Self::SubsetEq => (&[ANY, ANY], Sort::Bool),
            Self::Card | Self::Len => (&[ANY], Sort::Int),
            Self::Flatten | Self::Power | Self::First | Self::Domain | Self::Head | Self::Tail => {
                (&[ANY], ANY)
            }
            Self::Combine(_)
            | Self::Append
            | Self::Concat
            | Self::Apply
            | Self::Single
            | Self::Merge => (&[ANY, ANY], ANY),
            Self::Except => (&[ANY, ANY, ANY], ANY),
            Self::SubSeq => (&[ANY, Sort::Int, Sort::Int], ANY),
        }
    }
}

/// Verified LIR artifact distinguishing verdict-ready models from probes at the type level
#[derive(Clone, Debug)]
pub enum CompiledArtifact {
    Verdict(VerifiedModule),
    Probe(ProbeModule),
}

/// What lowering gives for one check: its verified module, bound to the request it was
/// compiled for and the layout plan its states pack by. Only lowering makes one, so a
/// package never pairs a module with another check's request or layout
#[derive(Clone, Debug)]
pub struct CompiledPackage {
    startup: StartupIdentity,
    artifact_id: ArtifactId,
    artifact: CompiledArtifact,
    request: CompileRequest,
    plan: LayoutPlan,
    decoder: Layout,
    traps: Vec<Trap>,
    has_compose_ghost: bool,
    arena: Option<std::sync::Arc<RunArena>>,
}

struct RunArena(warpspec_intern::gm::Model);

impl std::fmt::Debug for RunArena {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("RunArena")
    }
}

warpspec_intern::arena_reader!(arena_val, Val, '_, str::to_owned);

impl CompiledPackage {
    /// The package of `artifact`, compiled for `request`, whose states pack by `plan`; an
    /// internal error for a module of another purpose than the request's, or one that calls
    /// the checker's runtime under a request that grants no effects, which the passes before
    /// lowering decline
    pub(crate) fn new(
        startup: StartupIdentity,
        artifact: CompiledArtifact,
        request: CompileRequest,
        plan: LayoutPlan,
        decoder: Layout,
        traps: Vec<Trap>,
        has_compose_ghost: bool,
    ) -> Result<Self, LowerError> {
        let (module, purpose) = match &artifact {
            CompiledArtifact::Verdict(m) => (m.module(), ModelPurpose::VerdictReady),
            CompiledArtifact::Probe(m) => (m.module(), ModelPurpose::Probe),
        };
        if purpose != request.purpose() {
            return Err(LowerError::Internal(format!(
                "a {purpose:?} module under a request for {:?}",
                request.purpose()
            )));
        }
        if module.meta.runtime && request.target().effects() == EffectGrant::Denied {
            return Err(LowerError::Internal(
                "the module calls the checker's runtime, and its request grants no effects".into(),
            ));
        }
        let layout_id = LayoutId::for_model(&decoder, module.intern.as_ref());
        if (decoder.uses_intern() && module.intern.is_none())
            || decoder.uses_intern() != plan.schema.uses_intern
            || !module.meta.optimized
            || module.meta.layout != Some(layout_id)
            || module.meta.words != decoder.words() as u64
            || module.meta.words != plan.schema.state_words
            || module.meta.tlc_action_ids.len() != decoder.slot_names().len()
        {
            return Err(LowerError::Internal(
                "inconsistent compiled state layout or artifact".into(),
            ));
        }
        let artifact = match artifact {
            CompiledArtifact::Verdict(m) => {
                CompiledArtifact::Verdict(m.with_startup(startup.id).map_err(LowerError::Internal)?)
            }
            CompiledArtifact::Probe(m) => {
                CompiledArtifact::Probe(m.with_startup(startup.id).map_err(LowerError::Internal)?)
            }
        };
        let (_, artifact_id) = match &artifact {
            CompiledArtifact::Verdict(m) => m.origin(),
            CompiledArtifact::Probe(m) => m.origin(),
        }
        .expect("bound module");
        Ok(CompiledPackage {
            startup,
            artifact_id,
            decoder,
            traps,
            has_compose_ghost,
            arena: None,
            artifact,
            request,
            plan,
        })
    }

    /// Whether the compiled model emits synthetic pruned ghosts for intermediate `\cdot` states
    pub fn has_compose_ghost(&self) -> bool {
        self.has_compose_ghost
    }

    /// Every point at which a run of the model stops without an answer because the compiler
    /// could not vouch for what follows, apart from the checks each store and register makes
    pub fn traps(&self) -> &[Trap] {
        &self.traps
    }

    /// Resolve a handle only against the installed arena of this run
    pub fn resolve_handle(&self, id: u32) -> Option<Val> {
        arena_val(self.arena.as_ref()?.0.get(), id).ok()
    }

    /// Bind this run's state words to the original seed and the exact arena extension
    pub fn install_arena(&mut self, bytes: Option<&[u8]>) -> Result<(), String> {
        match (self.lir().and_then(|m| m.intern.as_ref()), bytes) {
            (None, None) => Ok(()),
            (Some(seed), Some(bytes)) if self.arena.is_none() => {
                let model = warpspec_intern::gm::Model::new(
                    seed.order.clone(),
                    seed.seed.clone(),
                    seed.seed_strs.clone(),
                    Default::default(),
                );
                model.install(bytes).map_err(|e| e.to_string())?;
                self.arena = Some(std::sync::Arc::new(RunArena(model)));
                Ok(())
            }
            _ => Err("runner arena does not match the compiled model".into()),
        }
    }

    /// Canonical module name from startup
    pub fn name(&self) -> &str {
        &self.startup.name
    }

    /// Whether this execution selects the exact startup and state decoder
    pub fn matches_request(&self, request: &Request) -> bool {
        request.startup == self.startup.id
            && request.model.as_str() == self.name()
            && request.encoding == self.encoding()
    }

    /// Frozen startup that owns this package
    pub fn startup_id(&self) -> warpspec_abi::wire::claim::StartupId {
        self.startup.id
    }

    /// Wire identity of this package's decoder
    pub fn encoding(&self) -> Encoding {
        Encoding::Packed {
            artifact: self.artifact_id,
        }
    }

    /// The checked state decoder bound to the optimized module
    pub fn layout(&self) -> &Layout {
        &self.decoder
    }

    /// The verified module
    pub fn artifact(&self) -> &CompiledArtifact {
        &self.artifact
    }

    /// The request the module was compiled for
    pub fn request(&self) -> CompileRequest {
        self.request
    }

    /// The layout plan the module's states pack by
    pub fn plan(&self) -> &LayoutPlan {
        &self.plan
    }
}

impl PackedModel for CompiledPackage {
    fn startup(&self) -> &StartupIdentity {
        &self.startup
    }
    fn projection(&self) -> CompileRequest {
        self.request
    }
    fn artifact_id(&self) -> ArtifactId {
        self.artifact_id
    }
    fn matches_slots(&self, claim: &warpspec_abi::wire::claim::ExitClaim) -> bool {
        self.lir().is_some_and(|m| {
            m.shape()
                .is_some_and(|shape| claim.matches_slots(&m.meta.tlc_action_ids, shape.famw))
        })
    }
    fn words(&self) -> u64 {
        self.plan.schema.state_words
    }
    fn decode(&self, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String> {
        self.layout()
            .try_decode_with(state, Some(&|id| self.resolve_handle(id)))?
            .into_iter()
            .map(|(_, v)| canon(v, tree))
            .collect()
    }
}

/// A value of the compiled layout as a canonical value of the projection's `tree`
fn canon(v: Val, tree: &Tree) -> Result<CanonValue, String> {
    let ranked = |s: &str| {
        tree.names()
            .get(s)
            .ok_or_else(|| format!("unranked compiled name {s:?}"))
    };
    let err = |e: &dyn std::fmt::Display| e.to_string();
    match v {
        Val::Int(i) => Ok(tree.int(i.try_into().map_err(|e| err(&e))?)),
        Val::Bool(b) => Ok(tree.bool(b)),
        Val::Str(s) => tree.str(ranked(&s)?).map_err(|e| err(&e)),
        Val::Model(s) => tree.model(ranked(&s)?).map_err(|e| err(&e)),
        Val::Set(xs) => {
            let members = xs
                .into_iter()
                .map(|x| canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.set(members).map_err(|e| err(&e))
        }
        Val::Seq(xs) => {
            let elems = xs
                .into_iter()
                .map(|x| canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.seq(elems).map_err(|e| err(&e))
        }
        Val::Rec(fs) => {
            let fields = fs
                .into_iter()
                .map(|(k, x)| Ok((ranked(&k)?, canon(x, tree)?)))
                .collect::<Result<Vec<_>, String>>()?;
            tree.record(fields).map_err(|e| err(&e))
        }
        Val::Fun(kvs) => {
            let graph = kvs
                .into_iter()
                .map(|(k, x)| Ok((canon(k, tree)?, canon(x, tree)?)))
                .collect::<Result<Vec<_>, String>>()?;
            tree.function(graph).map_err(|e| err(&e))
        }
    }
}

#[cfg(test)]
mod tests {
    use warpspec_lir::verify;

    use super::{
        CompileRequest, CompileTarget, CompiledArtifact, CompiledPackage, DeclineReason,
        EffectGrant, EffectSummary, LayoutPlan, LowerError, ProbePlatform, StateSchema, Width,
    };
    use crate::fixtures::width;

    #[test]
    fn a_package_holds_effects_only_where_its_request_grants_them() {
        let plan = LayoutPlan {
            schema: StateSchema {
                vars: Vec::new(),
                state_words: 1,
                total_bits: Width::ZERO,
                uses_intern: false,
            },
            view: None,
            has_symmetry: false,
            has_constraints: false,
            has_action_constraints: false,
            has_pruned_checks: false,
            has_liveness: false,
        };
        let decoder = super::Layout::new(1, vec![], vec!["Step".into()], vec![]).unwrap();
        let mut m = width(1).into_module();
        m.meta.layout = Some(super::LayoutId::of(&decoder));
        let pure = verify(warpspec_lir::opt::optimize_lowered(&m)).unwrap();
        assert!(!pure.meta.runtime);
        let mut m = pure.clone().into_module();
        m.meta.runtime = true;
        let effects = verify(m).expect("verify");
        let package = |m: &warpspec_lir::VerifiedModule, target| {
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Verdict(m.clone()),
                CompileRequest::verdict(target),
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                false,
            )
        };
        for target in [
            CompileTarget::Cpu(EffectGrant::Denied),
            CompileTarget::Gpu,
            CompileTarget::Cpu(EffectGrant::Runtime),
        ] {
            assert!(package(&pure, target).is_ok(), "{target:?}");
        }
        for target in [CompileTarget::Cpu(EffectGrant::Denied), CompileTarget::Gpu] {
            match package(&effects, target) {
                Err(LowerError::Internal(why)) => assert_eq!(
                    why,
                    "the module calls the checker's runtime, and its request grants no effects"
                ),
                other => panic!("{target:?}: expected an internal error, got {other:?}"),
            }
        }
        let granted =
            package(&effects, CompileTarget::Cpu(EffectGrant::Runtime)).expect("a runtime grant");
        assert_eq!(
            granted.request().target(),
            CompileTarget::Cpu(EffectGrant::Runtime)
        );
        // a module is packaged only for a request of its own purpose
        let mismatched = [
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Verdict(pure.clone()),
                CompileRequest::probe(ProbePlatform::Cpu),
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                false,
            ),
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Probe(pure.clone().into()),
                CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)),
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                false,
            ),
        ];
        let whys: Vec<String> = mismatched
            .into_iter()
            .map(|p| match p {
                Err(LowerError::Internal(why)) => why,
                other => panic!("expected an internal error, got {other:?}"),
            })
            .collect();
        assert_eq!(
            whys,
            [
                "a VerdictReady module under a request for Probe",
                "a Probe module under a request for VerdictReady",
            ]
        );
    }

    #[test]
    fn checked_width_rejects_u32_overflow() {
        let w = Width::new(u32::MAX - 2);
        assert!(matches!(
            w.try_add(Width::new(4), None),
            Err(DeclineReason::LayoutLimit { .. })
        ));
        assert!(matches!(
            Width::new(1 << 20).try_mul(1 << 15, None),
            Err(DeclineReason::LayoutLimit { .. })
        ));
        assert_eq!(Width::try_bits_for_count(1, None).unwrap(), Width::ZERO);
        assert_eq!(Width::try_bits_for_count(2, None).unwrap(), Width::new(1));
        assert_eq!(Width::try_bits_for_count(5, None).unwrap(), Width::new(3));
        assert_eq!(Width::new(65).words_u64(), 2);
    }

    #[test]
    fn effect_summary_join_tracks_any_flag() {
        let none = EffectSummary::default();
        assert!(!none.any());
        let reg = EffectSummary {
            reads_registers: true,
            ..EffectSummary::default()
        };
        let joined = none.join(reg);
        assert!(joined.any());
        assert!(joined.reads_registers);
        assert!(!joined.prints);
    }

    #[test]
    fn fault_site_preserves_typed_trap_reason() {
        use super::{FaultSite, FaultSiteId, SiteCause, TrapReason};
        use warpspec_abi::{FaultCause, FaultKind, FaultStage};

        let trap = FaultSite {
            id: FaultSiteId(0),
            cause: SiteCause::Trap {
                reason: TrapReason::SetCharge,
                stage: FaultStage::Next,
            },
            label: "set larger than cap".into(),
            expr: None,
            composed: false,
        };
        assert!(trap.fault().is_encoding_limit());
        assert_eq!(trap.trap_reason(), Some(TrapReason::SetCharge));
        assert_eq!(TrapReason::SetCharge.as_str(), "set_charge");

        let fault = FaultSite {
            id: FaultSiteId(1),
            cause: SiteCause::Fault(FaultKind::new(FaultCause::EvalError, FaultStage::Next)),
            label: "eval error".into(),
            expr: None,
            composed: false,
        };
        assert!(!fault.fault().is_encoding_limit());
        assert_eq!(fault.trap_reason(), None);
    }
}
