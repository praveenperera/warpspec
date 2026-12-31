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
use warpspec_sema::startup::{CheckerOptions, PackedModel};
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
    use warpspec_sema::startup::{
        ActionArgs, ActiveCheck, ActiveChecks, ActiveConstraint, CanonStartup, CapturedBinding,
        CapturedScope, CompilerView, DeferredBinding, StartupAction, TemporalAtom, TemporalPlan,
        TemporalReplay, TemporalTest,
    };

    fn bytes(sink: &mut impl FnMut(&[u8]), b: &[u8]) {
        sink(&(b.len() as u64).to_le_bytes());
        sink(b);
    }

    fn tag(sink: &mut impl FnMut(&[u8]), t: u8) {
        sink(&[t]);
    }

    fn num(sink: &mut impl FnMut(&[u8]), n: u64) {
        sink(&n.to_le_bytes());
    }

    fn opt_str(sink: &mut impl FnMut(&[u8]), s: Option<&str>) {
        match s {
            None => tag(sink, 0),
            Some(s) => {
                tag(sink, 1);
                bytes(sink, s.as_bytes());
            }
        }
    }

    fn canon_name(sink: &mut impl FnMut(&[u8]), name: &warpspec_value::canon::Name) {
        num(sink, u64::from(name.rank()));
        bytes(sink, name.as_str().as_bytes());
        match name.model_type() {
            None => tag(sink, 0),
            Some(c) => {
                tag(sink, 1);
                num(sink, u64::from(c as u32));
            }
        }
    }

    fn canon_value(sink: &mut impl FnMut(&[u8]), v: &CanonValue) {
        use warpspec_value::canon::Node;
        match v.node() {
            Node::Bool(b) => {
                tag(sink, 1);
                tag(sink, u8::from(b));
            }
            Node::Int(i) => {
                tag(sink, 2);
                sink(&i.to_le_bytes());
            }
            Node::Str(name) => {
                tag(sink, 3);
                canon_name(sink, name);
            }
            Node::Model(name) => {
                tag(sink, 4);
                canon_name(sink, name);
            }
            Node::Set(xs) => {
                tag(sink, 5);
                num(sink, xs.len() as u64);
                for x in xs {
                    canon_value(sink, x);
                }
            }
            Node::Seq(xs) => {
                tag(sink, 6);
                num(sink, xs.len() as u64);
                for x in xs {
                    canon_value(sink, x);
                }
            }
            Node::Rec(fs) => {
                tag(sink, 7);
                num(sink, fs.len() as u64);
                for (k, x) in fs {
                    canon_name(sink, k);
                    canon_value(sink, x);
                }
            }
            Node::Fun(kv) => {
                tag(sink, 8);
                num(sink, kv.len() as u64);
                for (k, x) in kv {
                    canon_value(sink, k);
                    canon_value(sink, x);
                }
            }
        }
    }

    fn canon_result(sink: &mut impl FnMut(&[u8]), r: &Result<CanonValue, AdmissionError>) {
        match r {
            Ok(v) => {
                tag(sink, 1);
                canon_value(sink, v);
            }
            Err(e) => {
                tag(sink, 0);
                bytes(sink, e.to_string().as_bytes());
            }
        }
    }

    fn bind(sink: &mut impl FnMut(&[u8]), b: &warpspec_sema::hir::Bind) {
        num(sink, u64::from(b.n));
        tag(sink, u8::from(b.tuple));
        tag(sink, u8::from(b.shares_set));
        expr(sink, &b.set);
    }

    fn let_group(sink: &mut impl FnMut(&[u8]), group: &warpspec_sema::hir::LetGroup) {
        num(sink, group.defs.len() as u64);
        for d in &group.defs {
            bytes(sink, d.name.as_bytes());
            tag(sink, u8::from(d.literal_body));
            num(sink, d.params.len() as u64);
            for &p in &d.params {
                num(sink, u64::from(p));
            }
            expr(sink, &d.body);
            tag(sink, u8::from(d.memo));
            tag(sink, u8::from(d.uses_cfg_replace));
            tag(sink, u8::from(d.recursive));
            bytes(sink, format!("{:?}", d.instance).as_bytes());
        }
    }

    fn expr(sink: &mut impl FnMut(&[u8]), e: &warpspec_sema::hir::Expr) {
        use warpspec_sema::hir::{ExprKind, Literal, PathEl};
        tag(sink, u8::from(e.named_as_variable));
        tag(sink, u8::from(e.let_private));
        match e.reference() {
            None => tag(sink, 0),
            Some(r) => {
                tag(sink, 1);
                tag(
                    sink,
                    match r.entry {
                        warpspec_sema::hir::Entry::Direct => 0,
                        warpspec_sema::hir::Entry::Substituted => 1,
                    },
                );
                num(sink, u64::from(r.synthetic_args));
            }
        }
        match &e.level_body {
            None => tag(sink, 0),
            Some(lb) => {
                tag(sink, 1);
                expr(sink, lb);
            }
        }
        match &e.kind {
            ExprKind::Lit(lit) => {
                tag(sink, 1);
                match lit {
                    Literal::Int(i) => {
                        tag(sink, 1);
                        sink(&i.to_le_bytes());
                    }
                    Literal::Str(n) => {
                        tag(sink, 2);
                        num(sink, n.index() as u64);
                    }
                    Literal::Bool(b) => {
                        tag(sink, 3);
                        tag(sink, u8::from(*b));
                    }
                }
            }
            ExprKind::Const(c) => {
                tag(sink, 2);
                num(sink, c.index() as u64);
            }
            ExprKind::EvalError(msg) => {
                tag(sink, 3);
                bytes(sink, msg.as_bytes());
            }
            ExprKind::Unsupported(msg) => {
                tag(sink, 4);
                bytes(sink, msg.as_bytes());
            }
            ExprKind::Local(slot) => {
                tag(sink, 5);
                num(sink, u64::from(slot.depth));
                num(sink, u64::from(slot.idx));
            }
            ExprKind::Label(inner) => {
                tag(sink, 6);
                expr(sink, inner);
            }
            ExprKind::Var(v) => {
                tag(sink, 7);
                num(sink, v.index() as u64);
            }
            ExprKind::Primed(v) => {
                tag(sink, 8);
                num(sink, v.index() as u64);
            }
            ExprKind::Prime(inner) => {
                tag(sink, 9);
                expr(sink, inner);
            }
            ExprKind::Fresh(f) => {
                tag(sink, 10);
                num(sink, u64::from(f.slot));
                expr(sink, &f.sub);
            }
            ExprKind::Call(op, args) => {
                tag(sink, 11);
                num(sink, op.index() as u64);
                num(sink, args.len() as u64);
                for a in args {
                    expr(sink, a);
                }
            }
            ExprKind::CallLocal(slot, args) => {
                tag(sink, 12);
                num(sink, u64::from(slot.depth));
                num(sink, u64::from(slot.idx));
                num(sink, args.len() as u64);
                for a in args {
                    expr(sink, a);
                }
            }
            ExprKind::Lambda(lam) => {
                tag(sink, 13);
                num(sink, u64::from(lam.params));
                tag(sink, u8::from(lam.literal_body));
                expr(sink, &lam.body);
            }
            ExprKind::OpRef(op) => {
                tag(sink, 14);
                num(sink, op.index() as u64);
            }
            ExprKind::Builtin(b, args) => {
                tag(sink, 15);
                bytes(sink, format!("{b:?}").as_bytes());
                num(sink, args.len() as u64);
                for a in args {
                    expr(sink, a);
                }
            }
            ExprKind::And(xs) => {
                tag(sink, 16);
                num(sink, xs.len() as u64);
                for x in xs {
                    expr(sink, x);
                }
            }
            ExprKind::Or(xs) => {
                tag(sink, 17);
                num(sink, xs.len() as u64);
                for x in xs {
                    expr(sink, x);
                }
            }
            ExprKind::Not(x) => {
                tag(sink, 18);
                expr(sink, x);
            }
            ExprKind::Implies(a, b) => {
                tag(sink, 19);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::Equiv(a, b) => {
                tag(sink, 20);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::Eq(a, b) => {
                tag(sink, 21);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::Neq(a, b) => {
                tag(sink, 22);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::In(a, b) => {
                tag(sink, 23);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::NotIn(a, b) => {
                tag(sink, 24);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::If(c, t, f) => {
                tag(sink, 25);
                expr(sink, c);
                expr(sink, t);
                expr(sink, f);
            }
            ExprKind::Case(arms, other) => {
                tag(sink, 26);
                num(sink, arms.len() as u64);
                for (g, b) in arms {
                    expr(sink, g);
                    expr(sink, b);
                }
                match other {
                    None => tag(sink, 0),
                    Some(o) => {
                        tag(sink, 1);
                        expr(sink, o);
                    }
                }
            }
            ExprKind::Let(group, body) => {
                tag(sink, 27);
                let_group(sink, group);
                expr(sink, body);
            }
            ExprKind::Quant(all, binds, body) => {
                tag(sink, 28);
                tag(sink, u8::from(*all));
                num(sink, binds.len() as u64);
                for b in binds {
                    bind(sink, b);
                }
                expr(sink, body);
            }
            ExprKind::Choose(b, body) => {
                tag(sink, 29);
                bind(sink, b);
                expr(sink, body);
            }
            ExprKind::SetEnum(xs) => {
                tag(sink, 30);
                num(sink, xs.len() as u64);
                for x in xs {
                    expr(sink, x);
                }
            }
            ExprKind::SetFilter(b, body) => {
                tag(sink, 31);
                bind(sink, b);
                expr(sink, body);
            }
            ExprKind::SetMap(body, binds) => {
                tag(sink, 32);
                expr(sink, body);
                num(sink, binds.len() as u64);
                for b in binds {
                    bind(sink, b);
                }
            }
            ExprKind::FuncCons(binds, body) => {
                tag(sink, 33);
                num(sink, binds.len() as u64);
                for b in binds {
                    bind(sink, b);
                }
                expr(sink, body);
            }
            ExprKind::FuncSet(a, b) => {
                tag(sink, 34);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::Record(fs) => {
                tag(sink, 35);
                num(sink, fs.len() as u64);
                for (n, v) in fs {
                    num(sink, n.index() as u64);
                    expr(sink, v);
                }
            }
            ExprKind::RecordSet(fs) => {
                tag(sink, 36);
                num(sink, fs.len() as u64);
                for (n, v) in fs {
                    num(sink, n.index() as u64);
                    expr(sink, v);
                }
            }
            ExprKind::Except(base, specs) => {
                tag(sink, 37);
                expr(sink, base);
                num(sink, specs.len() as u64);
                for (path, v) in specs {
                    num(sink, path.len() as u64);
                    for el in path {
                        match el {
                            PathEl::Idx(xs) => {
                                tag(sink, 1);
                                num(sink, xs.len() as u64);
                                for x in xs {
                                    expr(sink, x);
                                }
                            }
                            PathEl::Field(n) => {
                                tag(sink, 2);
                                num(sink, n.index() as u64);
                            }
                        }
                    }
                    expr(sink, v);
                }
            }
            ExprKind::App(f, args) => {
                tag(sink, 38);
                expr(sink, f);
                num(sink, args.len() as u64);
                for a in args {
                    expr(sink, a);
                }
            }
            ExprKind::Field(base, n) => {
                tag(sink, 39);
                expr(sink, base);
                num(sink, n.index() as u64);
            }
            ExprKind::Tuple(xs) => {
                tag(sink, 40);
                num(sink, xs.len() as u64);
                for x in xs {
                    expr(sink, x);
                }
            }
            ExprKind::Product(xs) => {
                tag(sink, 41);
                num(sink, xs.len() as u64);
                for x in xs {
                    expr(sink, x);
                }
            }
            ExprKind::Unchanged(x) => {
                tag(sink, 42);
                expr(sink, x);
            }
            ExprKind::SquareAct(a, v) => {
                tag(sink, 43);
                expr(sink, a);
                expr(sink, v);
            }
            ExprKind::AngleAct(a, v) => {
                tag(sink, 44);
                expr(sink, a);
                expr(sink, v);
            }
            ExprKind::Compose(a, b) => {
                tag(sink, 45);
                expr(sink, a);
                expr(sink, b);
            }
            ExprKind::Enabled(x) => {
                tag(sink, 46);
                expr(sink, x);
            }
            ExprKind::Temporal(t, xs) => {
                tag(sink, 47);
                bytes(sink, format!("{t:?}").as_bytes());
                num(sink, xs.len() as u64);
                for x in xs {
                    expr(sink, x);
                }
            }
        }
    }

    fn scope(
        sink: &mut impl FnMut(&[u8]),
        sc: &CapturedScope,
        let_groups: &std::collections::HashMap<ExprId, &warpspec_sema::hir::LetGroup>,
    ) {
        num(sink, sc.frames.len() as u64);
        for frame in &sc.frames {
            num(sink, frame.len() as u64);
            for slot in frame {
                match slot {
                    CapturedBinding::Value(r) => {
                        tag(sink, 1);
                        canon_result(sink, r);
                    }
                    CapturedBinding::Deferred(DeferredBinding::Argument) => tag(sink, 2),
                    CapturedBinding::Deferred(DeferredBinding::Operator) => tag(sink, 3),
                    CapturedBinding::Deferred(DeferredBinding::Definition(id)) => {
                        tag(sink, 4);
                        match let_groups.get(id) {
                            None => tag(sink, 0),
                            Some(group) => {
                                tag(sink, 1);
                                let_group(sink, group);
                            }
                        }
                    }
                }
            }
        }
    }

    fn active_check(
        sink: &mut impl FnMut(&[u8]),
        c: &ActiveCheck<'_>,
        let_groups: &std::collections::HashMap<ExprId, &warpspec_sema::hir::LetGroup>,
    ) {
        bytes(sink, c.source.property.as_bytes());
        bytes(sink, c.source.name.as_bytes());
        expr(sink, c.expr);
        scope(sink, &c.scope, let_groups);
    }

    fn active_constraint(sink: &mut impl FnMut(&[u8]), c: &ActiveConstraint<'_>) {
        opt_str(sink, c.name);
        expr(sink, c.expr);
    }

    fn temporal_atom(
        sink: &mut impl FnMut(&[u8]),
        a: &TemporalAtom<'_>,
        let_groups: &std::collections::HashMap<ExprId, &warpspec_sema::hir::LetGroup>,
    ) {
        bytes(sink, a.label.as_bytes());
        match a.test {
            TemporalTest::Pred(e) => {
                tag(sink, 1);
                expr(sink, e);
            }
            TemporalTest::Enabled { act, sub } => {
                tag(sink, 2);
                expr(sink, act);
                expr(sink, sub);
            }
            TemporalTest::Angle { act, sub, enabled } => {
                tag(sink, 3);
                expr(sink, act);
                expr(sink, sub);
                match enabled {
                    None => tag(sink, 0),
                    Some(i) => {
                        tag(sink, 1);
                        num(sink, i as u64);
                    }
                }
            }
            TemporalTest::Square { act, sub } => {
                tag(sink, 4);
                expr(sink, act);
                expr(sink, sub);
            }
            TemporalTest::Implied { act, sub } => {
                tag(sink, 5);
                expr(sink, act);
                expr(sink, sub);
            }
            TemporalTest::Bare(act) => {
                tag(sink, 6);
                expr(sink, act);
            }
        }
        scope(sink, &a.scope, let_groups);
    }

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

    bytes(sink, identity.name.as_bytes());
    sink(&[u8::from(jvm.cdot_disabled().is_some())]);
    let CanonStartup {
        tree,
        cfg,
        memos,
        rec_doms,
        registers,
        had_effects,
    } = startup;
    tag(sink, u8::from(*had_effects));
    num(sink, names.len() as u64);
    for name in *names {
        bytes(sink, name.as_bytes());
        if let Some(ranked) = tree.names().get(name) {
            tag(sink, 1);
            canon_name(sink, &ranked);
        } else {
            tag(sink, 0);
        }
    }
    num(sink, made_models.len() as u64);
    for name in *made_models {
        bytes(sink, name.as_bytes());
        if let Some(ranked) = tree.names().get(name) {
            tag(sink, 1);
            canon_name(sink, &ranked);
        } else {
            tag(sink, 0);
        }
    }
    num(sink, cfg.len() as u64);
    for entry in cfg {
        canon_result(sink, entry);
    }
    num(sink, memos.len() as u64);
    for entry in memos {
        match entry {
            None => tag(sink, 0),
            Some(r) => {
                tag(sink, 1);
                canon_result(sink, r);
            }
        }
    }
    num(sink, rec_doms.len() as u64);
    for entry in rec_doms {
        match entry {
            None => tag(sink, 0),
            Some(xs) => {
                tag(sink, 1);
                num(sink, xs.len() as u64);
                for r in xs {
                    canon_result(sink, r);
                }
            }
        }
    }
    num(sink, registers.len() as u64);
    for (reg, val) in registers.iter() {
        bytes(sink, format!("{reg:?}").as_bytes());
        canon_result(sink, val);
    }
    bytes(sink, format!("{:?}", cache_config(config)).as_bytes());
    bytes(sink, format!("{request:?}").as_bytes());
    bytes(sink, format!("{:?}", plan.cache_projection()).as_bytes());

    let ActiveChecks {
        invariants,
        init,
        action,
        temporal: temporal_checks,
        constraints,
        action_constraints,
    } = checks;
    for list in [invariants, init, action, temporal_checks] {
        num(sink, list.len() as u64);
        for c in list {
            active_check(sink, c, let_groups);
        }
    }
    for list in [constraints, action_constraints] {
        num(sink, list.len() as u64);
        for c in list {
            active_constraint(sink, c);
        }
    }

    num(sink, actions.len() as u64);
    for StartupAction {
        name,
        args,
        split,
        expr: act_expr,
        scope: act_scope,
    } in actions
    {
        bytes(sink, name.as_bytes());
        match args {
            ActionArgs::None => tag(sink, 0),
            ActionArgs::Values(vs) => {
                tag(sink, 1);
                num(sink, vs.len() as u64);
                for v in vs {
                    canon_result(sink, v);
                }
            }
            ActionArgs::Operator(op) => {
                tag(sink, 2);
                bytes(sink, op.as_bytes());
            }
        }
        num(sink, *split);
        expr(sink, act_expr);
        scope(sink, act_scope, let_groups);
    }

    num(sink, permutations.len() as u64);
    for perm in permutations {
        num(sink, perm.moves.len() as u64);
        for (a, b) in &perm.moves {
            canon_value(sink, a);
            canon_value(sink, b);
        }
    }

    match under_symmetry {
        None => tag(sink, 0),
        Some(us) => {
            tag(sink, 1);
            bytes(sink, format!("{us:?}").as_bytes());
        }
    }

    match temporal {
        None => tag(sink, 0),
        Some(TemporalPlan {
            state,
            step,
            schedule,
            replay,
        }) => {
            tag(sink, 1);
            num(sink, state.len() as u64);
            for a in state {
                temporal_atom(sink, a, let_groups);
            }
            num(sink, step.len() as u64);
            for a in step {
                temporal_atom(sink, a, let_groups);
            }
            bytes(sink, format!("{schedule:?}").as_bytes());
            match replay {
                None => tag(sink, 0),
                Some(TemporalReplay {
                    state: r_state,
                    step: r_step,
                    formulas,
                }) => {
                    tag(sink, 1);
                    num(sink, r_state.len() as u64);
                    for a in r_state {
                        temporal_atom(sink, a, let_groups);
                    }
                    num(sink, r_step.len() as u64);
                    for a in r_step {
                        temporal_atom(sink, a, let_groups);
                    }
                    bytes(sink, format!("{formulas:?}").as_bytes());
                }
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
