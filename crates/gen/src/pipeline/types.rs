//! Shared typed contracts across the compiler pipeline passes (`analysis`, `schema`,
//! `core_ir`, `specialize`, and `lower`)
//!
//! These types depend only on `warpspec-abi`, `warpspec-sema`, `warpspec-value`, and
//! `warpspec-lir`. They never reference `warpspec-tlc-value` or any staging context

use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::num::NonZeroU64;

use warpspec_abi::wire::claim::{ArtifactId, Encoding, Request};
use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::budget::{BudgetExceeded, NODE_LIMIT};
use warpspec_lir::ir::LayoutId;
use warpspec_lir::meta::ChecksRefusal;
use warpspec_lir::{ProbeModule, VerifiedModule};
use warpspec_sema::hir::{self, ExprId, OpId, VarId};
use warpspec_sema::startup::{
    ActionArgs, ActiveCheck, ActiveChecks, ActiveConstraint, CanonStartup, CapturedBinding,
    CapturedScope, CheckerOptions, CompilerView, DeferredBinding, PackedModel, Permutation,
    StartupAction, TemporalAtom, TemporalPlan, TemporalReplay, TemporalTest, UnderSymmetry,
};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::{AdmissionError, CanonValue};
use warpspec_value::canon::{MadeStrings, Tree};
use warpspec_value::error::ResourceStop;

pub use warpspec_sema::startup::{
    CompileRequest, CompileTarget, EffectGrant, ModelPurpose, ProbePlatform, StartupIdentity,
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

impl CompileOptions {
    /// A probe without a layout cannot enforce a user-selected capacity.
    pub fn locks_capacity(&self) -> bool {
        self.no_auto_widen
            && (self.int_bits.is_some() || self.seq_words.is_some() || self.set_cap.is_some())
    }
}

/// How the runner consumes one parent's emitted successors
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SuccessorSink {
    /// The runner needs the whole batch in memory before checking its first state
    #[default]
    Buffered,
    /// The search accepts individual states or bounded chunks during generation
    Streaming,
}

/// Code generation options paired with the runner's successor contract
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompilePlan {
    /// Schema and generation limits
    pub options: CompileOptions,
    /// Storage required before a successor reaches the search
    pub successor_sink: SuccessorSink,
}

impl From<CompileOptions> for CompilePlan {
    fn from(options: CompileOptions) -> Self {
        Self {
            options,
            successor_sink: SuccessorSink::Buffered,
        }
    }
}

impl CompilePlan {
    /// Budget ceilings decide whether generation succeeds and never change its output
    pub fn cache_projection(self) -> Self {
        Self {
            options: CompileOptions {
                max_code_bytes: None,
                max_temps: None,
                ..self.options
            },
            successor_sink: self.successor_sink,
        }
    }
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

/// Who chose the compiled layout's capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LimitSource {
    Requested,
    Default,
}

impl LimitSource {
    pub(super) fn of(capacity: Option<u32>) -> Self {
        match capacity {
            Some(_) => Self::Requested,
            None => Self::Default,
        }
    }
}

/// A proved storage need beyond the room the caller permitted
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EncodingLimit {
    /// Bits needed for a state integer
    Integer {
        bits: u32,
        available: u32,
        source: LimitSource,
    },
    /// Entries needed for a state sequence
    Sequence {
        len: u32,
        available: u32,
        source: LimitSource,
    },
    /// Members needed by a kept set
    Set {
        len: u32,
        available: u32,
        source: LimitSource,
    },
}

impl EncodingLimit {
    pub fn source(&self) -> LimitSource {
        match self {
            Self::Integer { source, .. }
            | Self::Sequence { source, .. }
            | Self::Set { source, .. } => *source,
        }
    }
}

impl fmt::Display for EncodingLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Integer {
                bits, available, ..
            } => {
                write!(f, "needs {bits} integer bits, has {available}")
            }
            Self::Set { len, available, .. } => {
                write!(f, "needs {len} set members, has {available}")
            }
            Self::Sequence { len, available, .. } => {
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

/// Why a pipeline pass gave no compiled model
#[derive(Debug)]
pub enum LowerError {
    /// A capability the compiled path lacks or a layout limit: another engine checks the model
    Declined(DeclineReason),
    /// A defect in the compiler: a plan that breaks the layout contract, a broken lowering
    /// invariant, or a module the LIR builder or verifier refuses
    Internal(String),
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Declined(d) => write!(f, "{d}"),
            Self::Internal(why) => write!(f, "internal compiler error: {why}"),
        }
    }
}

impl std::error::Error for LowerError {}

impl From<DeclineReason> for LowerError {
    fn from(d: DeclineReason) -> Self {
        LowerError::Declined(d)
    }
}

/// Most integers the sets of a model are held as bits over
pub(crate) const INT_SET: usize = 256;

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
    /// A string or an untyped model value in a closed domain
    Symbol,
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

impl LayoutPlan {
    /// Calls `f` with the member sort and universe of every set stored as bits in the state or
    /// view layout
    pub(crate) fn for_each_stored_bitset(&self, f: &mut impl FnMut(&Sort, &[CanonValue])) {
        for var in self
            .schema
            .vars
            .iter()
            .chain(self.view.iter().flat_map(|v| &v.vars))
        {
            stored_bits(&var.sort, &var.repr, f);
        }
    }

    /// Whether this layout stores a `VarRepr::BitSet` whose element sort equals `elem`
    pub(crate) fn has_bitset(&self, elem: &Sort) -> bool {
        let mut found = false;
        self.for_each_stored_bitset(&mut |e, _| {
            if e == elem {
                found = true;
            }
        });
        found
    }

    /// Whether this layout stores any set of integers as a `VarRepr::SparseSet`
    pub(crate) fn lists_integers(&self) -> bool {
        self.schema
            .vars
            .iter()
            .any(|var| lists_integers(&var.sort, &var.repr))
    }
}

/// Calls `f` with the member sort and universe of every set of sort `s` stored as `r` that
/// the layout holds as bits
fn stored_bits(s: &Sort, r: &VarRepr, f: &mut impl FnMut(&Sort, &[CanonValue])) {
    match (s, r) {
        (Sort::Set(e), VarRepr::BitSet { universe, .. }) => f(e, universe),
        (Sort::Set(e), VarRepr::SparseSet { elem, .. })
        | (Sort::Seq(e), VarRepr::Seq { elem, .. })
        | (
            Sort::Function { range: e, .. },
            VarRepr::Function { range: elem, .. } | VarRepr::Map { range: elem, .. },
        ) => stored_bits(e, elem, f),
        (Sort::Tuple(xs), VarRepr::Tuple(rs)) => {
            xs.iter().zip(rs).for_each(|(s, r)| stored_bits(s, r, f))
        }
        (Sort::Record(fs), VarRepr::Record(rs)) => {
            for (n, r) in rs {
                if let Some(s) = fs.get(n) {
                    stored_bits(s, r, f);
                }
            }
        }
        _ => {}
    }
}

/// Whether the layout stores a set of integers inside `s` as a list
fn lists_integers(s: &Sort, r: &VarRepr) -> bool {
    match (s, r) {
        (Sort::Set(e), VarRepr::SparseSet { elem, .. }) => {
            **e == Sort::Int || lists_integers(e, elem)
        }
        (Sort::Seq(e), VarRepr::Seq { elem, .. })
        | (
            Sort::Function { range: e, .. },
            VarRepr::Function { range: elem, .. } | VarRepr::Map { range: elem, .. },
        ) => lists_integers(e, elem),
        (Sort::Tuple(xs), VarRepr::Tuple(rs)) => {
            xs.iter().zip(rs).any(|(s, r)| lists_integers(s, r))
        }
        (Sort::Record(fs), VarRepr::Record(rs)) => {
            (rs.iter()).any(|(n, r)| fs.get(n).is_some_and(|s| lists_integers(s, r)))
        }
        _ => false,
    }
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

pub use warpspec_abi::TrapReason;

impl DeclineReason {
    /// The reason a path the compiler declines for `self` stops a run that takes it, none
    /// for a decline that is about the whole check
    pub fn trap_reason(&self) -> Option<TrapReason> {
        Some(match self {
            DeclineReason::IdentitySensitive { .. } => TrapReason::SetOrder,
            DeclineReason::UnboundedSet { .. } => TrapReason::SetCharge,
            DeclineReason::UnsupportedFeature { .. } => TrapReason::Unsupported,
            DeclineReason::ResourceLimit { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::IntegerWidth => TrapReason::Capacity,
            DeclineReason::UnboundedRecursion { .. } => TrapReason::RecursionDepth,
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
    Combine(SetOp),
    Flatten,
    Power,
    /// Core set-size check used to bound sets for `SUBSET`, `UNION`, `\cup`/`\cap`/`\`, set maps,
    /// set filters, and function constructors (raises TLC core `EvalError` on non-sets, never
    /// `FiniteSets`)
    SetSize,
    /// Exact canonical handle check `v == {}` (true only for the empty set, never faults)
    IsEmptySet,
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
            Self::Eq | Self::In | Self::SubsetEq | Self::IsEmptySet => (&[ANY, ANY], Sort::Bool),
            Self::IsABag | Self::InNatSeq | Self::ProductArity(_) | Self::RecordKey => {
                (&[ANY], Sort::Bool)
            }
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
        }
    }

    /// The TLC fault cause owned by this operator when it fails at run time
    pub const fn fault_cause(self) -> FaultCause {
        match self {
            Self::Eq
            | Self::IsABag
            | Self::In
            | Self::SubsetEq
            | Self::IsEmptySet
            | Self::Combine(_)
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
            Self::InNatSeq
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

/// Verified LIR artifact distinguishing verdict-ready models from probes at the type level
#[derive(Clone, Debug)]
pub enum CompiledArtifact {
    Verdict(VerifiedModule),
    Probe(ProbeModule),
}

/// The request and sink for which the module was lowered
#[derive(Clone, Copy, Debug)]
pub(crate) struct CompiledFor {
    pub(crate) made_strings: MadeStrings,
    pub(crate) request: CompileRequest,
    pub(crate) successor_sink: SuccessorSink,
}

/// What lowering gives for one check: its verified module, bound to the request it was
/// compiled for and the layout plan its states pack by. Only lowering makes one, so a
/// package never pairs a module with another check's request or layout
#[derive(Clone, Debug)]
pub struct CompiledPackage {
    startup: StartupIdentity,
    artifact_id: ArtifactId,
    artifact: CompiledArtifact,
    target: CompiledFor,
    plan: LayoutPlan,
    decoder: Layout,
    traps: Vec<Trap>,
    temps: usize,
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
        target: CompiledFor,
        plan: LayoutPlan,
        decoder: Layout,
        traps: Vec<Trap>,
        temps: usize,
    ) -> Result<Self, LowerError> {
        let request = target.request;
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
            temps,
            arena: None,
            artifact,
            target,
            plan,
        })
    }

    /// Every point at which a run of the model stops without an answer because the compiler
    /// could not vouch for what follows, apart from the checks each store and register makes
    pub fn traps(&self) -> &[Trap] {
        &self.traps
    }

    /// The part of the name evidence persisted with the compiled model.
    pub fn compiled_strings(&self) -> MadeStrings {
        self.target.made_strings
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
        self.target.request
    }

    /// The successor contract the generated code requires
    pub fn successor_sink(&self) -> SuccessorSink {
        self.target.successor_sink
    }

    /// The layout plan the module's states pack by
    pub fn plan(&self) -> &LayoutPlan {
        &self.plan
    }

    /// Number of Core IR temporaries compiled for this model, checked against `--max-temps`
    pub fn temps(&self) -> usize {
        self.temps
    }
}

impl PackedModel for CompiledPackage {
    fn made_strings(&self) -> MadeStrings {
        self.compiled_strings().join(
            self.arena
                .as_ref()
                .map_or(MadeStrings::None, |a| a.0.get().made_strings()),
        )
    }

    fn startup(&self) -> &StartupIdentity {
        &self.startup
    }
    fn projection(&self) -> CompileRequest {
        self.target.request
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

/// Only the scheduler's worker count can vary between runs of the same code.
/// Expansion policy stays part of the key. Any worker count the model observed
/// is already in the startup values and registers serialized separately
fn cache_config(config: &CheckerOptions) -> CheckerOptions {
    CheckerOptions {
        workers: 1,
        ..config.clone()
    }
}

/// Feeds every field of `input` that `pipeline::compile` observes into `sink` in a
/// deterministic byte stream independent of process-global `ExprId` and `TableId` counters,
/// so cache keys remain stable across runs while invalidating whenever any startup value,
/// action, check, temporal plan, permutation, or effect changes
pub fn feed_compiler_input(
    input: &warpspec_sema::startup::CompilerInput<'_>,
    plan: CompilePlan,
    sink: &mut impl FnMut(&[u8]),
) {
    let CompilerView {
        jvm,
        identity,
        program: _,
        plan: _,
        names,
        made_models,
        startup,
        config,
        output: _,
        checks,
        actions,
        let_groups,
        permutations,
        under_symmetry,
        temporal,
        request,
    } = &**input;

    let mut key = InputEncoder { sink, let_groups };
    key.bytes(identity.name.as_bytes());
    key.tag(u8::from(jvm.cdot_disabled().is_some()));
    key.startup(startup, names, made_models);
    key.options(config, *request, plan);
    key.checks(checks);
    key.list(actions, InputEncoder::action);
    key.symmetry(permutations, *under_symmetry);
    key.temporal(temporal.as_ref());
}

struct InputEncoder<'a, F> {
    sink: &'a mut F,
    let_groups: &'a HashMap<ExprId, &'a hir::LetGroup>,
}

impl<F: FnMut(&[u8])> InputEncoder<'_, F> {
    fn startup(&mut self, startup: &CanonStartup, names: &[String], made_models: &[String]) {
        let CanonStartup {
            tree,
            cfg,
            memos,
            rec_doms,
            registers,
            had_effects,
        } = startup;
        self.tag(u8::from(*had_effects));
        self.names(tree, names);
        self.names(tree, made_models);
        self.num(cfg.len() as u64);
        for entry in cfg {
            self.canon_result(entry);
        }
        self.num(memos.len() as u64);
        for entry in memos {
            match entry {
                None => self.tag(0),
                Some(r) => {
                    self.tag(1);
                    self.canon_result(r);
                }
            }
        }
        self.num(rec_doms.len() as u64);
        for entry in rec_doms {
            match entry {
                None => self.tag(0),
                Some(xs) => {
                    self.tag(1);
                    self.list(xs, Self::canon_result);
                }
            }
        }
        self.num(registers.len() as u64);
        for (reg, val) in registers.iter() {
            self.bytes(format!("{reg:?}").as_bytes());
            self.canon_result(val);
        }
    }

    fn names(&mut self, tree: &Tree, names: &[String]) {
        self.num(names.len() as u64);
        for name in names {
            self.bytes(name.as_bytes());
            if let Some(ranked) = tree.names().get(name) {
                self.tag(1);
                self.canon_name(&ranked);
            } else {
                self.tag(0);
            }
        }
    }

    fn options(&mut self, config: &CheckerOptions, request: CompileRequest, plan: CompilePlan) {
        self.bytes(format!("{:?}", cache_config(config)).as_bytes());
        self.bytes(format!("{request:?}").as_bytes());
        self.bytes(format!("{:?}", plan.cache_projection()).as_bytes());
    }

    fn checks(&mut self, checks: &ActiveChecks<'_>) {
        let ActiveChecks {
            invariants,
            init,
            action,
            temporal: temporal_checks,
            constraints,
            action_constraints,
        } = checks;
        for list in [invariants, init, action, temporal_checks] {
            self.list(list, Self::active_check);
        }
        for list in [constraints, action_constraints] {
            self.list(list, Self::active_constraint);
        }
    }

    fn action(&mut self, action: &StartupAction<'_>) {
        let StartupAction {
            name,
            args,
            split,
            expr: act_expr,
            scope: act_scope,
        } = action;
        self.bytes(name.as_bytes());
        match args {
            ActionArgs::None => self.tag(0),
            ActionArgs::Values(vs) => {
                self.tag(1);
                self.list(vs, Self::canon_result);
            }
            ActionArgs::Operator(op) => {
                self.tag(2);
                self.bytes(op.as_bytes());
            }
        }
        self.num(*split);
        self.expr(act_expr);
        self.scope(act_scope);
    }

    fn symmetry(&mut self, permutations: &[Permutation], under_symmetry: Option<&UnderSymmetry>) {
        self.num(permutations.len() as u64);
        for perm in permutations {
            self.num(perm.moves.len() as u64);
            for (a, b) in &perm.moves {
                self.canon_value(a);
                self.canon_value(b);
            }
        }

        match under_symmetry {
            None => self.tag(0),
            Some(us) => {
                self.tag(1);
                self.bytes(format!("{us:?}").as_bytes());
            }
        }
    }

    fn temporal(&mut self, temporal: Option<&TemporalPlan<'_>>) {
        let Some(TemporalPlan {
            state,
            step,
            schedule,
            replay,
        }) = temporal
        else {
            return self.tag(0);
        };
        self.tag(1);
        self.list(state, Self::temporal_atom);
        self.list(step, Self::temporal_atom);
        self.bytes(format!("{schedule:?}").as_bytes());
        let Some(TemporalReplay {
            state,
            step,
            formulas,
        }) = replay
        else {
            return self.tag(0);
        };
        self.tag(1);
        self.list(state, Self::temporal_atom);
        self.list(step, Self::temporal_atom);
        self.bytes(format!("{formulas:?}").as_bytes());
    }

    fn list<T>(&mut self, entries: &[T], emit: impl Fn(&mut Self, &T)) {
        self.num(entries.len() as u64);
        for entry in entries {
            emit(self, entry);
        }
    }

    fn bytes(&mut self, b: &[u8]) {
        (self.sink)(&(b.len() as u64).to_le_bytes());
        (self.sink)(b);
    }

    fn tag(&mut self, t: u8) {
        (self.sink)(&[t]);
    }

    fn num(&mut self, n: u64) {
        (self.sink)(&n.to_le_bytes());
    }

    fn opt_str(&mut self, s: Option<&str>) {
        match s {
            None => self.tag(0),
            Some(s) => {
                self.tag(1);
                self.bytes(s.as_bytes());
            }
        }
    }

    fn canon_name(&mut self, name: &warpspec_value::canon::Name) {
        self.num(u64::from(name.rank()));
        self.bytes(name.as_str().as_bytes());
        match name.model_type() {
            None => self.tag(0),
            Some(c) => {
                self.tag(1);
                self.num(u64::from(c as u32));
            }
        }
    }

    fn canon_value(&mut self, v: &CanonValue) {
        use warpspec_value::canon::Node;
        match v.node() {
            Node::Bool(b) => {
                self.tag(1);
                self.tag(u8::from(b));
            }
            Node::Int(i) => {
                self.tag(2);
                (self.sink)(&i.to_le_bytes());
            }
            Node::Str(name) => {
                self.tag(3);
                self.canon_name(name);
            }
            Node::Model(name) => {
                self.tag(4);
                self.canon_name(name);
            }
            Node::Set(xs) => {
                self.tag(5);
                self.list(xs, Self::canon_value);
            }
            Node::Seq(xs) => {
                self.tag(6);
                self.list(xs, Self::canon_value);
            }
            Node::Rec(fs) => {
                self.tag(7);
                self.num(fs.len() as u64);
                for (k, x) in fs {
                    self.canon_name(k);
                    self.canon_value(x);
                }
            }
            Node::Fun(kv) => {
                self.tag(8);
                self.num(kv.len() as u64);
                for (k, x) in kv {
                    self.canon_value(k);
                    self.canon_value(x);
                }
            }
        }
    }

    fn canon_result(&mut self, r: &Result<CanonValue, AdmissionError>) {
        match r {
            Ok(v) => {
                self.tag(1);
                self.canon_value(v);
            }
            Err(e) => {
                self.tag(0);
                self.bytes(e.to_string().as_bytes());
            }
        }
    }

    fn bind(&mut self, b: &hir::Bind) {
        self.num(u64::from(b.n));
        self.tag(u8::from(b.tuple));
        self.tag(u8::from(b.shares_set));
        self.expr(&b.set);
    }

    fn let_group(&mut self, group: &hir::LetGroup) {
        self.num(group.defs.len() as u64);
        for d in &group.defs {
            self.bytes(d.name.as_bytes());
            self.tag(u8::from(d.literal_body));
            self.num(d.params.len() as u64);
            for &p in &d.params {
                self.num(u64::from(p));
            }
            self.expr(&d.body);
            self.tag(u8::from(d.memo));
            self.tag(u8::from(d.uses_cfg_replace));
            self.tag(u8::from(d.recursive));
            self.bytes(format!("{:?}", d.instance).as_bytes());
        }
    }

    fn scope(&mut self, sc: &CapturedScope) {
        self.num(sc.frames.len() as u64);
        for frame in &sc.frames {
            self.num(frame.len() as u64);
            for slot in frame {
                match slot {
                    CapturedBinding::Value(r) => {
                        self.tag(1);
                        self.canon_result(r);
                    }
                    CapturedBinding::Deferred(DeferredBinding::Argument) => self.tag(2),
                    CapturedBinding::Deferred(DeferredBinding::Operator) => self.tag(3),
                    CapturedBinding::Deferred(DeferredBinding::Definition(id)) => {
                        self.tag(4);
                        match self.let_groups.get(id).copied() {
                            None => self.tag(0),
                            Some(group) => {
                                self.tag(1);
                                self.let_group(group);
                            }
                        }
                    }
                }
            }
        }
    }

    fn active_check(&mut self, c: &ActiveCheck<'_>) {
        self.bytes(c.source.property.as_bytes());
        self.bytes(c.source.name.as_bytes());
        self.expr(c.expr);
        self.scope(&c.scope);
    }

    fn active_constraint(&mut self, c: &ActiveConstraint<'_>) {
        self.opt_str(c.name);
        self.expr(c.expr);
    }

    fn temporal_atom(&mut self, a: &TemporalAtom<'_>) {
        self.bytes(a.label.as_bytes());
        match a.test {
            TemporalTest::Pred(e) => {
                self.tag(1);
                self.expr(e);
            }
            TemporalTest::Enabled { act, sub } => {
                self.tag(2);
                self.expr(act);
                self.expr(sub);
            }
            TemporalTest::Angle { act, sub, enabled } => {
                self.tag(3);
                self.expr(act);
                self.expr(sub);
                match enabled {
                    None => self.tag(0),
                    Some(i) => {
                        self.tag(1);
                        self.num(i as u64);
                    }
                }
            }
            TemporalTest::Square { act, sub } => {
                self.tag(4);
                self.expr(act);
                self.expr(sub);
            }
            TemporalTest::Implied { act, sub } => {
                self.tag(5);
                self.expr(act);
                self.expr(sub);
            }
            TemporalTest::Bare(act) => {
                self.tag(6);
                self.expr(act);
            }
        }
        self.scope(&a.scope);
    }

    fn literal(&mut self, lit: &hir::Literal) {
        use hir::Literal;
        match lit {
            Literal::Int(i) => {
                self.tag(1);
                (self.sink)(&i.to_le_bytes());
            }
            Literal::Str(n) => {
                self.tag(2);
                self.num(n.index() as u64);
            }
            Literal::Bool(b) => {
                self.tag(3);
                self.tag(u8::from(*b));
            }
        }
    }

    fn path_element(&mut self, el: &hir::PathEl) {
        use hir::PathEl;
        match el {
            PathEl::Idx(xs) => {
                self.tag(1);
                self.list(xs, Self::expr);
            }
            PathEl::Field(n) => {
                self.tag(2);
                self.num(n.index() as u64);
            }
        }
    }

    fn record_fields(&mut self, fields: &[(hir::Name, hir::Expr)]) {
        self.list(fields, |key, (n, v)| {
            key.num(n.index() as u64);
            key.expr(v);
        });
    }

    fn operands<const N: usize>(&mut self, tag: u8, operands: [&hir::Expr; N]) {
        self.tag(tag);
        for operand in operands {
            self.expr(operand);
        }
    }

    fn expr(&mut self, e: &hir::Expr) {
        self.tag(u8::from(e.named_as_variable));
        self.tag(u8::from(e.let_private));
        match e.reference() {
            None => self.tag(0),
            Some(r) => {
                self.tag(1);
                self.tag(match r.entry {
                    hir::Entry::Direct => 0,
                    hir::Entry::Substituted => 1,
                });
                self.num(u64::from(r.synthetic_args));
            }
        }
        match &e.level_body {
            None => self.tag(0),
            Some(lb) => {
                self.tag(1);
                self.expr(lb);
            }
        }

        self.kind(&e.kind);
    }

    fn kind(&mut self, kind: &hir::ExprKind) {
        use hir::ExprKind;
        match kind {
            ExprKind::Lit(lit) => {
                self.tag(1);
                self.literal(lit);
            }
            ExprKind::Const(c) => {
                self.tag(2);
                self.num(c.index() as u64);
            }
            ExprKind::EvalError(msg) => {
                self.tag(3);
                self.bytes(msg.as_bytes());
            }
            ExprKind::Unsupported(msg) => {
                self.tag(4);
                self.bytes(msg.as_bytes());
            }
            ExprKind::Local(slot) => {
                self.tag(5);
                self.num(u64::from(slot.depth));
                self.num(u64::from(slot.idx));
            }
            ExprKind::Label(inner) => self.operands(6, [inner]),
            ExprKind::Var(v) => {
                self.tag(7);
                self.num(v.index() as u64);
            }
            ExprKind::Primed(v) => {
                self.tag(8);
                self.num(v.index() as u64);
            }
            ExprKind::Prime(inner) => self.operands(9, [inner]),
            ExprKind::Fresh(f) => {
                self.tag(10);
                self.num(u64::from(f.slot));
                self.expr(&f.sub);
            }
            ExprKind::Call(op, args) => {
                self.tag(11);
                self.num(op.index() as u64);
                self.list(args, Self::expr);
            }
            ExprKind::CallLocal(slot, args) => {
                self.tag(12);
                self.num(u64::from(slot.depth));
                self.num(u64::from(slot.idx));
                self.list(args, Self::expr);
            }
            ExprKind::Lambda(lam) => {
                self.tag(13);
                self.num(u64::from(lam.params));
                self.tag(u8::from(lam.literal_body));
                self.expr(&lam.body);
            }
            ExprKind::OpRef(op) => {
                self.tag(14);
                self.num(op.index() as u64);
            }
            ExprKind::Builtin(b, args) => {
                self.tag(15);
                self.bytes(format!("{b:?}").as_bytes());
                self.list(args, Self::expr);
            }
            ExprKind::And(xs) => {
                self.tag(16);
                self.list(xs, Self::expr);
            }
            ExprKind::Or(xs) => {
                self.tag(17);
                self.list(xs, Self::expr);
            }
            ExprKind::Not(x) => self.operands(18, [x]),
            ExprKind::Implies(a, b) => self.operands(19, [a, b]),
            ExprKind::Equiv(a, b) => self.operands(20, [a, b]),
            ExprKind::Eq(a, b) => self.operands(21, [a, b]),
            ExprKind::Neq(a, b) => self.operands(22, [a, b]),
            ExprKind::In(a, b) => self.operands(23, [a, b]),
            ExprKind::NotIn(a, b) => self.operands(24, [a, b]),
            ExprKind::If(c, t, f) => self.operands(25, [c, t, f]),
            ExprKind::Case(arms, other) => {
                self.tag(26);
                self.num(arms.len() as u64);
                for (g, b) in arms {
                    self.expr(g);
                    self.expr(b);
                }
                match other {
                    None => self.tag(0),
                    Some(o) => {
                        self.tag(1);
                        self.expr(o);
                    }
                }
            }
            ExprKind::Let(group, body) => {
                self.tag(27);
                self.let_group(group);
                self.expr(body);
            }
            ExprKind::Quant(all, binds, body) => {
                self.tag(28);
                self.tag(u8::from(*all));
                self.list(binds, Self::bind);
                self.expr(body);
            }
            ExprKind::Choose(b, body) => {
                self.tag(29);
                self.bind(b);
                self.expr(body);
            }
            ExprKind::SetEnum(xs) => {
                self.tag(30);
                self.list(xs, Self::expr);
            }
            ExprKind::SetFilter(b, body) => {
                self.tag(31);
                self.bind(b);
                self.expr(body);
            }
            ExprKind::SetMap(body, binds) => {
                self.tag(32);
                self.expr(body);
                self.list(binds, Self::bind);
            }
            ExprKind::FuncCons(binds, body) => {
                self.tag(33);
                self.list(binds, Self::bind);
                self.expr(body);
            }
            ExprKind::FuncSet(a, b) => self.operands(34, [a, b]),
            ExprKind::Record(fs) => {
                self.tag(35);
                self.record_fields(fs);
            }
            ExprKind::RecordSet(fs) => {
                self.tag(36);
                self.record_fields(fs);
            }
            ExprKind::Except(base, specs) => {
                self.tag(37);
                self.expr(base);
                self.num(specs.len() as u64);
                for (path, v) in specs {
                    self.list(path, Self::path_element);
                    self.expr(v);
                }
            }
            ExprKind::App(f, args) => {
                self.tag(38);
                self.expr(f);
                self.list(args, Self::expr);
            }
            ExprKind::Field(base, n) => {
                self.tag(39);
                self.expr(base);
                self.num(n.index() as u64);
            }
            ExprKind::Tuple(xs) => {
                self.tag(40);
                self.list(xs, Self::expr);
            }
            ExprKind::Product(xs) => {
                self.tag(41);
                self.list(xs, Self::expr);
            }
            ExprKind::Unchanged(x) => self.operands(42, [x]),
            ExprKind::SquareAct(a, v) => self.operands(43, [a, v]),
            ExprKind::AngleAct(a, v) => self.operands(44, [a, v]),
            ExprKind::Compose(a, b) => self.operands(45, [a, b]),
            ExprKind::Enabled(x) => self.operands(46, [x]),
            ExprKind::Temporal(t, xs) => {
                self.tag(47);
                self.bytes(format!("{t:?}").as_bytes());
                self.list(xs, Self::expr);
            }
        }
    }
}

/// A value of the compiled layout as a canonical value of the projection's `tree`
pub fn canon(v: Val, tree: &Tree) -> Result<CanonValue, String> {
    let ranked = |s: &str| {
        tree.names()
            .get(s)
            .ok_or_else(|| format!("unranked compiled name {s:?}"))
    };
    let err = |e: &dyn std::fmt::Display| e.to_string();
    match v {
        Val::Int(i) => Ok(tree.int(i.try_into().map_err(|e| err(&e))?)),
        Val::Bool(b) => Ok(tree.bool(b)),
        Val::Str(s) => tree.str(tree.names().name(&s)).map_err(|e| err(&e)),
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
                .map(|(k, x)| Ok((tree.names().name(&k), canon(x, tree)?)))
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
                super::CompiledFor {
                    made_strings: warpspec_value::canon::MadeStrings::None,
                    request: CompileRequest::verdict(target),
                    successor_sink: super::SuccessorSink::Buffered,
                },
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                0,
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
                super::CompiledFor {
                    made_strings: warpspec_value::canon::MadeStrings::None,
                    request: CompileRequest::probe(ProbePlatform::Cpu),
                    successor_sink: super::SuccessorSink::Buffered,
                },
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                0,
            ),
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Probe(pure.clone().into()),
                super::CompiledFor {
                    made_strings: warpspec_value::canon::MadeStrings::None,
                    request: CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)),
                    successor_sink: super::SuccessorSink::Buffered,
                },
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                0,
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
}
