//! Shared typed contracts across the compiler pipeline passes (`analysis`, `schema`,
//! `core_ir`, `specialize`, and `lower`)
//!
//! These types depend only on `warpspec-abi`, `warpspec-sema`, `warpspec-value`, and
//! `warpspec-lir`. They never reference `warpspec-tlc-value` or any staging context

use std::collections::BTreeMap;
use std::fmt;

use warpspec_abi::FaultKind;
use warpspec_lir::{ProbeModule, VerifiedModule};
use warpspec_sema::hir::{ExprId, OpId, VarId};
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{AdmissionError, CanonValue};
use warpspec_value::error::ResourceStop;

/// Whether a compiled module is built to report a final verdict or only to probe a layout
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ModelPurpose {
    /// Exploratory compilation that never reports a verdict
    Probe,
    /// Verdict-bearing model verified to retain every pruned check
    VerdictReady,
}

/// Knobs governing schema selection, integer widths, and target capabilities
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompileOptions {
    /// Explicit bit width for open-sided integers (`--int-bits`)
    pub int_bits: Option<u32>,
    /// Use TLC's full 32-bit integer range and check arithmetic overflows (`--tlc-ints`)
    pub tlc_ints: bool,
    /// Override sequence word capacity (`--seq-words`)
    pub seq_words: Option<u32>,
    /// Override sparse-set element capacity (`--set-cap`)
    pub set_cap: Option<u32>,
    /// Whether the output is verdict-bearing or a probe
    pub purpose: ModelPurpose,
    /// Whether Class D runtime effects (CPU prints, registers, draws) may be compiled
    pub allow_effects: bool,
    /// Whether the compilation must satisfy GPU constraints (fixed-width, zero host effects)
    pub gpu_target: bool,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            int_bits: None,
            tlc_ints: false,
            seq_words: None,
            set_cap: None,
            purpose: ModelPurpose::VerdictReady,
            allow_effects: true,
            gpu_target: false,
        }
    }
}

/// Why the compiler declines to compile a specification and hands it to `warpspec-interp`
///
/// Strictly distinct from `warpspec_value::TlcError`: a decline is never catchable as a TLA+
/// runtime error and never changes an answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclineReason {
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
    /// State or field encoding exceeds checked bit-width or word limits
    LayoutLimit { var: Option<VarId>, why: String },
    /// A limit of the engine, not of TLC, stopped evaluation at compile time, such as a value
    /// larger than the canonical store builds: the stop's own cause, never a TLC error
    ResourceLimit {
        expr: Option<ExprId>,
        stop: ResourceStop,
    },
    /// A valid TLA+ construct not yet lowered by the compiled pipeline
    UnsupportedFeature { why: String },
}

impl fmt::Display for DeclineReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IdentitySensitive { why, .. } => write!(f, "identity-sensitive: {why}"),
            Self::StartupAdmission { slot, err } => {
                write!(f, "startup {slot} is not canonical: {err}")
            }
            Self::UnsupportedEffect { why, .. } => write!(f, "unsupported effect: {why}"),
            Self::UnboundedRecursion { why, .. } => write!(f, "unbounded recursion: {why}"),
            Self::LayoutLimit { why, .. } => write!(f, "layout limit: {why}"),
            Self::ResourceLimit { stop, .. } => write!(f, "resource limit: {stop}"),
            Self::UnsupportedFeature { why } => write!(f, "unsupported feature: {why}"),
        }
    }
}

impl std::error::Error for DeclineReason {}

/// Semantic classification of an expression or operator (Class A/B/C/D)
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprClass {
    /// Class A: value-determined and total within its proved sorts
    ValuePure,
    /// Class B: value-determined with explicit ordered TLA+ runtime checks
    ValueFault,
    /// Class C: depends on TLC Java class, insertion order, normalization history, or lazy
    /// cache identity; never compiled
    IdentitySensitive,
    /// Class D: performs observable host or register effects; CPU-only under capability grant
    Effectful,
}

impl ExprClass {
    /// Monotone join of two expression classes
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::IdentitySensitive, _) | (_, Self::IdentitySensitive) => Self::IdentitySensitive,
            (Self::Effectful, _) | (_, Self::Effectful) => Self::Effectful,
            (Self::ValueFault, _) | (_, Self::ValueFault) => Self::ValueFault,
            (Self::ValuePure, Self::ValuePure) => Self::ValuePure,
        }
    }
}

/// How an operator's call-graph strongly connected component is handled
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecursionKind {
    /// Not part of any call cycle
    NonRecursive,
    /// Static call depth is bounded by known canonical arguments
    BoundedStatic,
    /// Matches a proven tail/accumulator loop or fold lowering shape
    LoopFoldable,
    /// Recursive function over a finite domain computed in dependency order
    FiniteDomain,
    /// Cycle cannot be lowered cleanly; must decline to `warpspec-interp`
    Unsupported,
}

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

/// Immutable output of static semantic analysis over `CompilerInput`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Analysis {
    /// Semantic class of each operator, indexed by `OpId`
    pub op_classes: Vec<ExprClass>,
    /// Reachable effects of each operator, indexed by `OpId`
    pub op_effects: Vec<EffectSummary>,
    /// Recursion classification of each operator, indexed by `OpId`
    pub op_recursion: Vec<RecursionKind>,
    /// Call-graph strongly connected components in reverse topological order
    pub sccs: Vec<Vec<OpId>>,
    /// Per-expression semantic classification for reachable expressions
    pub expr_classes: BTreeMap<ExprId, ExprClass>,
    /// Whether any reachable search expression performs Class D runtime effects
    pub uses_runtime_effects: bool,
    /// Whether the analyzed program has zero host effects and satisfies GPU admissibility
    pub gpu_eligible: bool,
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
#[derive(Clone, Debug, PartialEq, Eq)]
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
    pub has_symmetry: bool,
    pub has_constraints: bool,
    pub has_action_constraints: bool,
    pub has_pruned_checks: bool,
    pub has_liveness: bool,
}

/// Identifier of an ANF temporary in [`CoreModel`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TempId(pub u32);

/// Identifier of a named runtime fault site in [`CoreModel`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FaultSiteId(pub u32);

/// Identifier of an explicit TLC call-by-need thunk cell in [`CoreModel`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ThunkId(pub u32);

/// Residual or constant value manipulated by the specializer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreVal {
    Static(CanonValue),
    Dynamic(TempId, Sort),
}

/// Named fault site recorded in [`CoreModel`] so every check maps to an explicit TLC fault
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FaultSite {
    pub id: FaultSiteId,
    pub fault: FaultKind,
    pub label: String,
    pub expr: Option<ExprId>,
}

/// Pure unary operations in ANF `CoreExpr`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoreUnOp {
    Not,
    Neg,
    Card,
    Domain,
    Union,
    Subset,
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
    SetUnion,
    SetIntersect,
    SetDiff,
    Append,
    Concat,
    Apply,
    And,
    Or,
}

/// Side-effect-free ANF expression node over [`CoreVal`] operands
#[derive(Clone, Debug, PartialEq, Eq)]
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
    MakeSet(Vec<CoreVal>),
    MakeSeq(Vec<CoreVal>),
    MakeRecord(Vec<(String, CoreVal)>),
    Except {
        base: CoreVal,
        key: CoreVal,
        value: CoreVal,
    },
    InternOp {
        op: String,
        args: Vec<CoreVal>,
    },
}

/// Explicit ordered Class D runtime effect in [`CoreModel`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreEffect {
    Print {
        value: CoreVal,
        label: CoreVal,
    },
    PrintT {
        value: CoreVal,
    },
    ReadRegister {
        dst: TempId,
        key: StartupRegister,
        default: Option<CoreVal>,
    },
    WriteRegister {
        key: StartupRegister,
        value: CoreVal,
    },
    RandomElement {
        dst: TempId,
        set: CoreVal,
    },
}

/// Structured ANF statement with explicit evaluation, check, effect, and branching order
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreStmt {
    Let {
        dst: TempId,
        sort: Sort,
        expr: CoreExpr,
    },
    /// Ordered runtime check: when `cond` is false, stops with `site`
    Check { cond: CoreVal, site: FaultSiteId },
    /// Ordered Class D effect
    Effect(CoreEffect),
    /// Structured conditional branch
    If {
        cond: CoreVal,
        then_branch: Vec<CoreStmt>,
        else_branch: Vec<CoreStmt>,
    },
    /// Non-deterministic disjunction preserving exact TLC branch order (including in `Init`)
    Fork { branches: Vec<Vec<CoreStmt>> },
    /// Bounded iteration over a finite domain or sequence
    Loop {
        elem: TempId,
        elem_sort: Sort,
        domain: CoreVal,
        body: Vec<CoreStmt>,
    },
    /// Define a call-by-need thunk cell evaluated at most once when forced
    Thunk {
        id: ThunkId,
        sort: Sort,
        body: Vec<CoreStmt>,
        result: CoreVal,
    },
    /// Force a previously defined thunk cell into `dst`
    Force { dst: TempId, thunk: ThunkId },
    /// Assign a next-state variable
    AssignVar { var: VarId, value: CoreVal },
    /// Prune the current successor branch when `cond` is false (`CONSTRAINT`/`ACTION_CONSTRAINT`)
    Prune { cond: CoreVal },
    /// Emit the completed successor state (with optional multiplicity)
    Emit { copies: Option<CoreVal> },
}

/// One action slot in [`CoreModel`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreSlot {
    pub index: u32,
    pub name: String,
    pub guard: Vec<CoreStmt>,
    pub guard_val: CoreVal,
    pub body: Vec<CoreStmt>,
}

/// Complete ANF transition model produced by specialization and consumed by LIR lowering
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreModel {
    pub init: Vec<CoreStmt>,
    pub slots: Vec<CoreSlot>,
    pub invariants: Vec<(String, Vec<CoreStmt>, CoreVal)>,
    pub constraints: Vec<(Vec<CoreStmt>, CoreVal)>,
    pub action_constraints: Vec<(Vec<CoreStmt>, CoreVal)>,
    pub view: Option<(Vec<CoreStmt>, Vec<CoreVal>)>,
    pub fault_sites: Vec<FaultSite>,
    pub next_temp: u32,
}

/// Verified LIR artifact distinguishing verdict-ready models from probes at the type level
#[derive(Clone, Debug)]
pub enum CompiledArtifact {
    Verdict(VerifiedModule),
    Probe(ProbeModule),
}

#[cfg(test)]
mod tests {
    use super::{DeclineReason, EffectSummary, ExprClass, Width};

    #[test]
    fn expr_class_join_is_monotone_and_identity_absorbs() {
        assert_eq!(
            ExprClass::ValuePure.join(ExprClass::ValueFault),
            ExprClass::ValueFault
        );
        assert_eq!(
            ExprClass::ValueFault.join(ExprClass::Effectful),
            ExprClass::Effectful
        );
        assert_eq!(
            ExprClass::Effectful.join(ExprClass::IdentitySensitive),
            ExprClass::IdentitySensitive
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
}
