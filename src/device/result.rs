//! The single owner that settles a GPU run
//!
//! A level-synchronous search knows which level stopped, not which failure TLC's serial
//! search meets first, and its counts at a stop reach partway into that level. So a stop at a
//! check is resolved only through the ordered trace walk (`warpspec_trace::reconstruct_ordered`),
//! whose checked prefix becomes the claim's history and whose counts become its totals. A
//! drained search claims its own closing totals, with the distinct roots the ordered Init
//! stream gives. A full buffer is a stop with no answer. Anything the device, its metadata or
//! its trace cannot establish is a typed [`DeviceStop`], never a guessed field

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::num::NonZeroU64;
use std::ops::DerefMut;
use std::time::{Duration, Instant};

use serde_json::Value;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{ClosingTotals, InitPrefix, WorkerStop};
use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::{
    Acceptance, Admission as ClaimAdmission, BfsExit, Candidate as ClaimCandidate, Check,
    ClaimError, Edge as ClaimEdge, Emission, EngineStop, ExitClaim, Expansion, ExpansionExit,
    ExpansionFault, Fault, History, InitExit, InitFault, InitTail, InitialCheck, Lasso, LassoExit,
    Node, PartialState, Predicate, Progress, SearchExit, Stop as ClaimStop, SuccessorCheck,
    TemporalStatus, TrapStage, Visit,
};
use warpspec_abi::{
    DecodedPrunedCode, InvFailureKind, NO_SITE, RaisedKind, SiteRef, TRUNCATED_SITE, TrapReason,
    classify_site,
};
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use warpspec_gpu::live::{ProductWalk, Verdict as LiveVerdict};
use warpspec_gpu::trace::OrderedRecordError;
use warpspec_gpu::{Inconsistency, LiveError, SearchEnd, SearchError, Searched, Seeds, Totals};
use warpspec_lir::admission::Refusal;
use warpspec_lir::meta::{ChecksRefusal, ERR_INIT_VIEW, InitCutoff, InvFailure, ModelMeta, Stop};
use warpspec_trace::search::Error as TraceError;
use warpspec_trace::{
    Admission, BeforeInsertion, Candidate, Edge, Expand, Initial, OrderedEnd, OrderedPath,
    reconstruct_graph, reconstruct_ordered,
};

use super::sim::{WalkDecline, WalkMismatch};
use super::{DeviceRequest, Metadata, Mismatch, cpu_blocker};

/// What a device run claims: the canonical claim the supervisor verifies, with the partial
/// counts of a search a buffer stopped, which only a diagnostic reads
#[derive(Debug)]
pub struct DeviceExit {
    // capacity can stop allocation before the search returns a device name
    pub(crate) device: Option<String>,
    /// The search's own report of its buffers and levels, null for walks
    pub(crate) search: Value,
    claim: ExitClaim,
    progress: Option<LevelProgress>,
    /// How long the run built or loaded its kernels before the search
    build: Duration,
}

impl DeviceExit {
    /// The claim of settled walks, which have no search progress
    pub(super) fn of_walks(device: String, claim: ExitClaim) -> Self {
        Self {
            device: Some(device),
            search: Value::Null,
            claim,
            progress: None,
            build: Duration::ZERO,
        }
    }

    /// The same exit of a run that took `build` to build or load its kernels
    pub(super) fn built_in(self, build: Duration) -> Self {
        Self { build, ..self }
    }

    /// The canonical claim
    pub fn claim(&self) -> &ExitClaim {
        &self.claim
    }

    /// The counts a level-synchronous search had when a buffer stopped it, never TLC's totals
    pub fn progress(&self) -> Option<&LevelProgress> {
        self.progress.as_ref()
    }

    /// How long the run built or loaded its kernels before the search
    pub fn build(&self) -> Duration {
        self.build
    }

    /// The claim, for the supervisor
    pub fn into_claim(self) -> ExitClaim {
        self.claim
    }
}

/// Counts a level-synchronous search took partway into the level it stopped in: a
/// diagnostic, which no claim and no total reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelProgress(Totals);

impl LevelProgress {
    /// The counts, for a diagnostic only
    pub fn diagnostic(&self) -> &Totals {
        &self.0
    }
}

/// Why a device run gives no claim
#[derive(Debug)]
pub enum DeviceStop {
    /// The GPU lowering cannot represent the verified module
    Lowering(Box<warpspec_lir::Blocker>),
    /// An option asks for a search this GPU or model does not have, or sizes a buffer past what
    /// the GPU holds
    Options(Box<warpspec_lir::Blocker>),
    /// No driver or device to run on
    Device(String),
    /// The compiler refused the kernels, or the driver would not load them
    Load(String),
    /// The compiler has no target for the GPU's arch
    Arch(String),
    /// NVRTC was to compile the kernels and none could be had
    Nvrtc(Box<warpspec_lir::Blocker>),
    /// The buffers the options ask for do not fit the device
    Memory(String),
    /// The state graph the PROPERTIES are checked over does not fit the device
    GraphMemory(String),
    /// The driver failed mid-run
    Driver(String),
    /// The model's metadata cannot support a verdict
    Metadata(Metadata),
    /// The supervisor's request does not describe the model the device runs
    Request(Mismatch),
    /// The cfg's VIEW fails on an initial state, which the GPU cannot report
    InitView,
    /// The device or its trace lacks or contradicts the evidence a claim needs
    Evidence(Evidence),
    /// A walk ended on evidence the GPU's kernels cannot give
    Walk(WalkDecline),
    /// A model with PROPERTIES met a failure whose place in TLC's order the liveness pass
    /// keeps no record of
    Liveness(String),
    /// The device met a failure it cannot put in TLC's order, which the CPU can
    Unsettled(Unsettled),
    /// Claim admission rejected the evidence
    Claim(ClaimError),
}

/// A failure the device met and cannot name as TLC would
#[derive(Debug)]
pub struct Unsettled {
    pub sighting: Sighting,
    /// What the device lacks to settle it
    pub why: Box<warpspec_lir::Blocker>,
}

/// What a failure the device met says of the model
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sighting {
    /// It is the model's, so a CPU search that passes contradicts the device
    Certain,
    /// TLC may never meet it, as where a walk's draws pass it by, or it is a value past the
    /// compiled encoding
    Possible,
}

impl Sighting {
    /// What the error bits and the code of a search that failed say
    fn of_search(meta: &ModelMeta, stop: Stop) -> Self {
        if stop.err & !(ERR_INVARIANT | ERR_DEADLOCK | ERR_INIT_VIEW) != 0 {
            return Self::Possible;
        }
        let checked = stop.err & ERR_INVARIANT == 0
            || matches!(
                meta.inv_failure(stop.inv),
                Some(InvFailure::Violated(_) | InvFailure::EvalError(_))
            );
        if checked {
            Self::Certain
        } else {
            Self::Possible
        }
    }
}

/// Preserves a typed [`OrderedRecordError`] through `warpspec_trace::Expand::Error` so
/// `settle` distinguishes unsupported GPU record formats from malformed or contradictory data
pub trait TraceExpandError: fmt::Display {
    /// Returns the typed ordered-record error when this failure came from decoding
    /// `OrderedRecords`, or `None` for any other tracer failure
    fn ordered_record(&self) -> Option<OrderedRecordError> {
        None
    }

    /// Returns why the device had no memory for the walk's buffers, or `None` for any other
    /// tracer failure
    fn memory(&self) -> Option<String> {
        None
    }
}

impl TraceExpandError for SearchError {
    fn ordered_record(&self) -> Option<OrderedRecordError> {
        match self {
            Self::OrderedRecord(err) => Some(*err),
            Self::Device(_)
            | Self::Load(_)
            | Self::Capacity(_)
            | Self::CapacityLimit { .. }
            | Self::Stopped(_)
            | Self::Init(_)
            | Self::Inconsistent(_) => None,
        }
    }

    fn memory(&self) -> Option<String> {
        match self {
            Self::Capacity(m) | Self::CapacityLimit { message: m, .. } => Some(m.clone()),
            Self::Device(_)
            | Self::Load(_)
            | Self::Stopped(_)
            | Self::Init(_)
            | Self::Inconsistent(_)
            | Self::OrderedRecord(_) => None,
        }
    }
}

impl TraceExpandError for color_eyre::Report {
    fn ordered_record(&self) -> Option<OrderedRecordError> {
        self.downcast_ref::<OrderedRecordError>().copied()
    }

    fn memory(&self) -> Option<String> {
        self.downcast_ref::<SearchError>()
            .and_then(SearchError::memory)
    }
}

impl TraceExpandError for OrderedRecordError {
    fn ordered_record(&self) -> Option<OrderedRecordError> {
        Some(*self)
    }
}

impl TraceExpandError for String {}

impl TraceExpandError for &str {}

impl DeviceStop {
    /// This stop of the work that follows a failure the device met: what the device lacks leaves
    /// the failure to the CPU, and broken evidence stays what it is
    pub(super) fn after_failure(self, sighting: Sighting) -> Self {
        // a value past the compiled encoding is no failure of the model
        if let Self::Walk(WalkDecline::Encoding | WalkDecline::Trap(_)) = self {
            return self;
        }
        match self.decline_blocker() {
            Some(why) => Self::Unsettled(Unsettled {
                sighting,
                why: Box::new(why),
            }),
            None => self,
        }
    }

    /// Only semantic limits are refusals, even when automatic mode can retry on the CPU
    pub fn claim(&self, request: &DeviceRequest<'_>) -> Result<ExitClaim, ClaimError> {
        let text = self
            .to_string()
            .try_into()
            .map_err(|_| ClaimError::Evidence)?;
        let reason = match self {
            Self::Device(_)
            | Self::Load(_)
            | Self::Arch(_)
            | Self::Nvrtc(_)
            | Self::Memory(_)
            | Self::GraphMemory(_)
            | Self::Driver(_)
            | Self::Evidence(Evidence::TraceLimit(_)) => ClaimStop::Internal { message: text },
            _ => match self.decline_blocker() {
                Some(_) => ClaimStop::Refusal {
                    reason: text,
                    trap: None,
                    stage: None,
                },
                None => ClaimStop::Internal { message: text },
            },
        };
        ExitClaim::new(
            request.claim().clone(),
            SearchExit::Stopped(EngineStop {
                reason,
                progress: Progress::Unavailable,
            }),
        )
    }

    /// Separates pre-execution, capacity, and known GPU evidence-format declines (which
    /// automatic mode may retry on the CPU because GPU runs have no effects) from mid-run
    /// driver failures, metadata corruption, request mismatches, or contradictory evidence
    /// (which must stop in both forced and automatic modes)
    pub fn decline_blocker(&self) -> Option<warpspec_lir::Blocker> {
        use warpspec_lir::gpu::{Kind, SubjectKind};
        match self {
            Self::Lowering(b) | Self::Options(b) | Self::Nvrtc(b) => Some((**b).clone()),
            Self::Unsettled(unsettled) => Some((*unsettled.why).clone()),
            Self::Device(m) | Self::Arch(m) => Some(cpu_blocker(Kind::Device, m)),
            Self::Load(m) => Some(cpu_blocker(Kind::KernelCompile, m)),
            Self::Memory(m) => Some(cpu_blocker(Kind::Capacity, m)),
            Self::GraphMemory(m) => Some(warpspec_lir::Blocker::new(
                Kind::Capacity,
                m.clone(),
                format!(
                    "shrink the state graph with smaller CONSTANTS or a tighter CONSTRAINT in the \
                     .cfg, {SKIP_LIVENESS}, or run with --cpu"
                ),
            )),
            Self::Evidence(e @ Evidence::TraceLimit(_)) => Some(
                warpspec_lir::Blocker::new(
                    Kind::Capacity,
                    e.to_string(),
                    "raise --trace-limit, which bounds the states the trace search keeps, or \
                     run with --cpu",
                )
                .about(SubjectKind::Flag, "--trace-limit"),
            ),
            Self::Metadata(Metadata::Checks(checks)) => Some(checks.blocker("GPU")),
            Self::InitView => Some(cpu_blocker(Kind::UnsupportedConstruct, self)),
            // known outcomes the GPU's evidence format does not carry: the GPU model has no
            // effects, so automatic mode can fall back to the CPU safely
            Self::Evidence(
                e @ (Evidence::InitView
                | Evidence::UnraisedInvariant(_)
                | Evidence::PrunedProperty(_)),
            ) => Some(cpu_blocker(Kind::UnsupportedConstruct, e)),
            Self::Evidence(e @ Evidence::OrderedRecord(err)) if err.is_unsupported() => {
                Some(cpu_blocker(Kind::UnsupportedConstruct, e))
            }
            // walks have no effects, so the CPU can walk the same behaviors again
            Self::Walk(why) => Some(cpu_blocker(Kind::UnsupportedConstruct, why)),
            // the pass reads and writes only the device, so the CPU can check the model again
            Self::Liveness(why) => Some(cpu_blocker(Kind::Liveness, why)),
            Self::Driver(_)
            | Self::Claim(_)
            | Self::Evidence(
                Evidence::DisplayOnly
                | Evidence::Ordered(_)
                | Evidence::OrderedRecord(_)
                | Evidence::Trapped
                | Evidence::Unreached(_)
                | Evidence::Broken(_)
                | Evidence::Trace(_)
                | Evidence::Device(_)
                | Evidence::Disagree(_)
                | Evidence::UnknownInvariant(_)
                | Evidence::Code(_)
                | Evidence::UnnamedConstraint(_)
                | Evidence::UnnamedActionConstraint(_)
                | Evidence::Index
                | Evidence::Site(_)
                | Evidence::Lasso(_)
                | Evidence::UnknownRaised,
            )
            | Self::Metadata(
                Metadata::Init(_) | Metadata::UnnamedInvariant(_) | Metadata::NoSlots,
            )
            | Self::Request(
                Mismatch::Search(_)
                | Mismatch::Words { .. }
                | Mismatch::Deadlock { .. }
                | Mismatch::Liveness
                | Mismatch::Backend { .. }
                | Mismatch::Package
                | Mismatch::Model
                | Mismatch::Unbound,
            ) => None,
        }
    }

    pub(super) fn of_search(error: SearchError) -> Self {
        match error {
            SearchError::Device(m) => Self::Device(m),
            SearchError::Load(m) => Self::Load(m),
            SearchError::Capacity(m) => Self::Memory(m),
            SearchError::Stopped(m) => Self::Driver(m),
            SearchError::Init(e) => Self::Metadata(Metadata::Init(e)),
            SearchError::Inconsistent(i) => Self::Evidence(Evidence::Device(i)),
            SearchError::OrderedRecord(e) => Self::Evidence(Evidence::OrderedRecord(e)),
            // a typed capacity stop is a claim, which `settle` makes before this
            SearchError::CapacityLimit { message, .. } => Self::Driver(message),
        }
    }
}

impl From<Refusal> for DeviceStop {
    fn from(refusal: Refusal) -> Self {
        match refusal {
            Refusal::Checks(checks) => Self::Metadata(checks.into()),
            Refusal::Kernels(_) => Self::Load(refusal.to_string()),
            Refusal::Limit(_) | Refusal::View(_) | Refusal::NoInitialState => {
                Self::Lowering(Box::new(refusal.blocker("GPU")))
            }
        }
    }
}

impl fmt::Display for DeviceStop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device(m)
            | Self::Load(m)
            | Self::Arch(m)
            | Self::Memory(m)
            | Self::GraphMemory(m)
            | Self::Driver(m) => f.write_str(m),
            Self::Lowering(b) | Self::Options(b) | Self::Nvrtc(b) => write!(f, "{b}"),
            Self::Metadata(m) => write!(f, "{m}"),
            Self::Request(m) => write!(f, "{m}"),
            Self::InitView => {
                f.write_str("the cfg's VIEW fails on an initial state, which the GPU cannot report")
            }
            Self::Evidence(e) => write!(f, "{e}"),
            Self::Walk(w) => write!(f, "{w}"),
            Self::Liveness(why) => f.write_str(why),
            Self::Unsettled(unsettled) => write!(f, "{}", unsettled.why),
            Self::Claim(e) => write!(f, "{e}"),
        }
    }
}

/// How a check whose PROPERTIES keep it off the GPU gets its safety checked there
pub const SKIP_LIVENESS: &str = "rerun with --skip-liveness to check safety on the GPU, leaving \
                                 the liveness PROPERTIES unchecked";

/// Evidence a claim needs that the device or its trace lacks or contradicts
#[derive(Debug, PartialEq, Eq)]
pub enum Evidence {
    /// The tracer can show a path but has no ordered builds to settle a run with
    DisplayOnly,
    /// The ordered walk refused the backend's occurrence evidence
    Ordered(&'static str),
    /// Decoding the device's ordered records failed with a typed reason
    OrderedRecord(OrderedRecordError),
    /// The ordered walk reached a state whose fingerprint or invariants trapped, before any
    /// failure TLC reports
    Trapped,
    /// The ordered walk needed more states than it may keep, so which failure TLC meets
    /// first is unknown, though the device's evidence is sound
    TraceLimit(u64),
    /// The ordered walk explored every reachable state without meeting the stop
    Unreached(u64),
    /// No action takes a path state to the next
    Broken(usize),
    /// The backend failed during the ordered walk
    Trace(String),
    /// The device's own words contradict each other
    Device(Inconsistency),
    /// The device and the ordered walk disagree
    Disagree(Disagreement),
    /// The device stopped where the cfg's VIEW fails on an initial state, whose fault the
    /// ordered walk does not carry
    InitView,
    /// An invariant evaluation raised, with no record of the raised kind or site
    UnraisedInvariant(usize),
    /// A `PROPERTY` conjunct failed on a pruned state, which no named check describes here
    PrunedProperty(usize),
    /// An invariant code names no invariant of the model
    UnknownInvariant(usize),
    /// A failure code decodes to no check
    Code(u32),
    /// A `CONSTRAINT` failure names no configured constraint
    UnnamedConstraint(u32),
    /// An `ACTION_CONSTRAINT` failure names no configured action constraint
    UnnamedActionConstraint(u32),
    /// A check index past the claim's range
    Index,
    /// An overflow site no encoding stop can name
    Site(u64),
    /// The liveness pass's cycle is not one of the ordered search, for the reason given
    Lasso(&'static str),
    /// A failure whose raised kind is unknown
    UnknownRaised,
}

impl fmt::Display for Evidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DisplayOnly => f.write_str("the tracer has no ordered evidence to settle a run"),
            Self::Ordered(m) => write!(f, "the ordered trace refused the device's evidence: {m}"),
            Self::OrderedRecord(e) => write!(f, "{e}"),
            Self::Trapped => f.write_str(
                "the ordered walk reached a state whose fingerprint or invariants trapped",
            ),
            Self::TraceLimit(n) => {
                write!(
                    f,
                    "finding the failure TLC reports takes more than the {n} states a GPU trace search keeps"
                )
            }
            Self::Unreached(n) => write!(
                f,
                "the trace search explored {n} states without reaching the failure the run reported"
            ),
            Self::Broken(i) => write!(
                f,
                "no action of Next takes trace state {} to the state after it",
                i + 1
            ),
            Self::Trace(m) => f.write_str(m),
            Self::Device(i) => write!(f, "checker error: {i}"),
            Self::Disagree(d) => write!(f, "checker error: {d}"),
            Self::InitView => f.write_str(
                "the GPU stopped where the cfg's VIEW fails on an initial state, which it cannot show",
            ),
            Self::UnraisedInvariant(i) => write!(
                f,
                "evaluating invariant {} raised an error the GPU does not record",
                i + 1
            ),
            Self::PrunedProperty(i) => write!(
                f,
                "property {} failed on a pruned state, which the GPU cannot report",
                i + 1
            ),
            Self::UnknownInvariant(i) => write!(f, "no invariant {}", i + 1),
            Self::Code(c) => write!(f, "invalid failure code {c:#x}"),
            Self::UnnamedConstraint(i) => write!(f, "no CONSTRAINT {}", i + 1),
            Self::UnnamedActionConstraint(i) => write!(f, "no ACTION_CONSTRAINT {}", i + 1),
            Self::Index => f.write_str("a check index past the claim's range"),
            Self::Site(s) => write!(f, "overflow site {s:#x} names no encoding stop"),
            Self::Lasso(why) => write!(f, "checker error: the GPU's temporal counterexample {why}"),
            Self::UnknownRaised => f.write_str("an evaluation error of unknown kind"),
        }
    }
}

/// Where the device's search and the ordered walk disagree
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disagreement {
    /// One stopped while checking Init and the other after it, or with different Init cutoff counts
    Place {
        device: Option<InitCutoff>,
        ordered: Option<InitCutoff>,
    },
    /// The ordered walk's first failure is of a kind the device did not report
    Kind { reported: u64, ordered: u64 },
    /// The ordered walk's counts are not the ones its own history gives
    Counts {
        claimed: ClosingTotals,
        ordered: WorkerStop,
    },
    /// The device's seeded Init states are not the ordered Init stream's
    Seeded { device: u64, ordered: u64 },
    /// Init's ordered stream has another length than Init generated
    InitLength { generated: u64, ordered: u64 },
    /// A search that drained has an initial state the ordered stream fails
    InitFailed { ordinal: u64 },
    /// A state before the end of the ordered walk failed
    EarlyFailure,
    /// The device's walks and the steps rebuilt from its records differ
    Walk(WalkMismatch),
}

impl fmt::Display for Disagreement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Place { device, ordered } => write!(
                f,
                "the GPU stopped at {} and its ordered trace at {}",
                place(*device),
                place(*ordered)
            ),
            Self::Kind { reported, ordered } => write!(
                f,
                "the GPU reported error bits {reported:#x} and its ordered trace a failure of {ordered:#x}"
            ),
            Self::Counts { claimed, ordered } => write!(
                f,
                "the ordered trace counted {ordered:?} and its history {claimed:?}"
            ),
            Self::Seeded { device, ordered } => write!(
                f,
                "the GPU seeded {device} initial states and its ordered Init {ordered}"
            ),
            Self::InitLength { generated, ordered } => write!(
                f,
                "Init generated {generated} states and its ordered stream has {ordered}"
            ),
            Self::InitFailed { ordinal } => write!(
                f,
                "the GPU search drained, yet initial state {ordinal} fails a check"
            ),
            Self::Walk(w) => write!(f, "the GPU's walk {w}"),
            Self::EarlyFailure => f.write_str("the ordered trace kept a failure before its end"),
        }
    }
}

fn place(at: Option<InitCutoff>) -> String {
    match at {
        Some(cut) => format!(
            "Init's {} generated / {} distinct states",
            cut.generated, cut.distinct
        ),
        None => "a successor".to_owned(),
    }
}

impl From<Evidence> for DeviceStop {
    fn from(e: Evidence) -> Self {
        Self::Evidence(e)
    }
}

impl From<Disagreement> for DeviceStop {
    fn from(d: Disagreement) -> Self {
        Self::Evidence(Evidence::Disagree(d))
    }
}

/// The size of the state graph a drained search found, which the liveness pass records
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphSize {
    /// Distinct states
    pub states: u64,
    /// Steps Next generated that the constraints kept
    pub edges: u64,
}

/// How the liveness pass over a drained search ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PassEnd {
    /// Every PROPERTY holds
    Holds,
    /// This check fails on a fair accepting cycle
    Cycle { check: usize, walk: ProductWalk },
    /// A PROPERTY fails or raises on a state or step, in a place among TLC's checks the pass
    /// keeps no record of
    Unordered(String),
    /// The recording met a failure the search it repeats did not
    Contradicted,
}

impl From<LiveVerdict> for PassEnd {
    fn from(verdict: LiveVerdict) -> Self {
        match verdict {
            LiveVerdict::Holds => Self::Holds,
            LiveVerdict::Temporal { check, walk, .. } => Self::Cycle { check, walk },
            LiveVerdict::AtomError(e) => Self::atom_error(&e.atom),
            LiveVerdict::InitialViolated { property, .. } => Self::initial(&property),
            LiveVerdict::Unordered(why) => Self::unordered(&why),
            LiveVerdict::Stopped(_) => Self::Contradicted,
        }
    }
}

impl PassEnd {
    pub(super) fn atom_error(atom: &str) -> Self {
        Self::Unordered(format!(
            "evaluating the liveness atom {atom} raised an error, whose kind and place the GPU liveness pass does not record"
        ))
    }

    pub(super) fn unordered(why: &str) -> Self {
        Self::Unordered(format!(
            "the GPU liveness pass cannot tell which failure TLC reports first: {why}"
        ))
    }

    pub(super) fn initial(property: &str) -> Self {
        Self::Unordered(format!(
            "property {property} fails on an initial state, which the GPU liveness pass does not claim"
        ))
    }
}

/// How a liveness pass that gave no verdict settles
pub fn live_stop(error: LiveError) -> DeviceStop {
    match error {
        LiveError::Device(m) => DeviceStop::Device(m),
        LiveError::Load(m) => DeviceStop::Load(m),
        LiveError::TooLarge(m) => DeviceStop::GraphMemory(m),
        e @ LiveError::TableFull { .. } => DeviceStop::GraphMemory(e.to_string()),
        LiveError::Failed(m) => DeviceStop::Driver(m),
    }
}

/// Settles a run on its admitted request: the device's search result, and the tracer that
/// shows or walks its trace, which is called only when the claim needs it. The one owner of
/// how a device's report becomes a claim. A model with PROPERTIES settles only with its
/// liveness pass, through [`settle_with`]
pub fn settle<X: Expand>(
    request: &DeviceRequest<'_>,
    search: Result<Searched, SearchError>,
    tracer: &mut X,
) -> Result<DeviceExit, DeviceStop>
where
    X::Error: TraceExpandError,
{
    settle_with(
        request,
        search,
        || Ok(tracer),
        |_| Err(DeviceStop::Request(Mismatch::Liveness)),
    )
}

/// `settle`, opening the tracer only for an end the ordered walk settles, after every check
/// that needs none: a run whose kernels have no tracer compiled yet calls `open` at most
/// once, and its failure settles as the search's own would. `pass` checks the PROPERTIES of a
/// model that has them over the graph of a drained search
pub fn settle_with<T, O>(
    request: &DeviceRequest<'_>,
    search: Result<Searched, SearchError>,
    open: O,
    pass: impl FnOnce(GraphSize) -> Result<PassEnd, DeviceStop>,
) -> Result<DeviceExit, DeviceStop>
where
    T: DerefMut,
    T::Target: Expand + Sized,
    <T::Target as Expand>::Error: TraceExpandError,
    O: FnOnce() -> Result<T, SearchError>,
{
    let open = || open().map_err(DeviceStop::of_search);
    let outcome = match search {
        Ok(outcome) => outcome,
        Err(SearchError::CapacityLimit { kind, .. }) => {
            return stopped(request, ClaimStop::Capacity { limit: kind }, None, None);
        }
        Err(e) => return Err(DeviceStop::of_search(e)),
    };
    let mut searched = Duration::try_from_secs_f64(outcome.seconds).unwrap_or_default();
    // equal keys are one seeded state wherever the search keeps one state of each
    let one_per_key =
        outcome.seeds == Seeds::Distinct || request.meta().needs_ordered_representatives();
    let end = outcome
        .ended
        .read(request.meta())
        .map_err(DeviceStop::of_search)?;
    let mut exit = match end {
        SearchEnd::EmptyInit => {
            let totals = InitPrefix {
                emitted: 0,
                inserted: 0,
            }
            .close()
            .ok_or(Evidence::Device(Inconsistency::EmptyStop))?;
            finished(request, totals, 0)
        }
        SearchEnd::Finished { totals, seeded } => {
            // reject contradictory device counts before an unavailable Init stream can hide them
            let meta = request.meta();
            let kept = meta.init_states() as u64;
            if seeded > kept || (!one_per_key && seeded != kept) {
                return Err(Disagreement::Seeded {
                    device: seeded,
                    ordered: kept,
                }
                .into());
            }
            let Some(next_gen) = totals.generated.checked_sub(meta.init_generated) else {
                return Err(DeviceStop::Claim(ClaimError::Evidence));
            };
            if !totals.finished()
                || (kept == 0) != (totals.distinct == 0)
                || (seeded == 0 && next_gen != 0)
                || totals.distinct > seeded.saturating_add(next_gen)
            {
                return Err(DeviceStop::Claim(ClaimError::Evidence));
            }
            let pass = if meta.live() {
                let inside = outcome.drained().map_or(0, |t| t.gen_in);
                let checking = Instant::now();
                let end = pass(GraphSize {
                    states: totals.distinct,
                    edges: inside.saturating_sub(kept),
                })?;
                searched += checking.elapsed();
                end
            } else {
                PassEnd::Holds
            };
            match pass {
                PassEnd::Holds => {
                    let roots =
                        ordered_roots(&mut *open()?, (totals.initial, seeded), one_per_key)?;
                    finished(request, totals, roots)
                }
                PassEnd::Cycle { check, walk } => open()
                    .and_then(|mut tracer| lasso(request, totals, check, &walk, &mut *tracer))
                    .map_err(|stop| stop.after_failure(Sighting::Certain)),
                PassEnd::Unordered(why) => {
                    return Err(DeviceStop::Liveness(why).after_failure(Sighting::Possible));
                }
                PassEnd::Contradicted => {
                    return Err(Evidence::Lasso("met a check the drained search passed").into());
                }
            }
        }
        SearchEnd::Capacity {
            kind,
            failed,
            partial,
        } => {
            let first = match (failed, request.meta().live()) {
                (false, _) => None,
                (true, true) => return Err(unordered_beside_properties(Sighting::Possible)),
                (true, false) => open()
                    .and_then(|mut tracer| beside_capacity(request, &mut *tracer))
                    .map_err(|stop| stop.after_failure(Sighting::Possible))?,
            };
            match first {
                Some(path) => ordered(request, None, &path)
                    .map_err(|stop| stop.after_failure(Sighting::Possible)),
                None => stopped(
                    request,
                    ClaimStop::Capacity { limit: kind },
                    None,
                    partial.map(LevelProgress),
                ),
            }
        }
        SearchEnd::Failed { stop, partial } => {
            let meta = request.meta();
            if partial.is_some_and(|p| !reachable(meta, stop, &p, one_per_key)) {
                return Err(DeviceStop::Claim(ClaimError::Evidence));
            }
            let sighting = Sighting::of_search(meta, stop);
            if meta.live() {
                return Err(unordered_beside_properties(sighting));
            }
            let first = || {
                if stop.err & ERR_INIT_VIEW != 0 {
                    return Err(Evidence::InitView.into());
                }
                let mut tracer = open()?;
                if tracer.action_ids().is_empty() {
                    return Err(Evidence::DisplayOnly.into());
                }
                let path = reconstruct_ordered(&mut *tracer, request.trace_limit().get())
                    .map_err(trace_error)?;
                ordered(request, Some(stop), &path)
            };
            first().map_err(|stop| stop.after_failure(sighting))
        }
    }?;
    exit.device = Some(outcome.device);
    exit.claim = exit.claim.with_elapsed(searched);
    exit.search = outcome.extra;
    Ok(exit)
}

/// Whether a search of `meta` can have counted `p` when `stop` ended it, where `one_per_key`
/// says equal initial states count once
fn reachable(meta: &ModelMeta, stop: Stop, p: &Totals, one_per_key: bool) -> bool {
    let kept = meta.init_states() as u64;
    let Some(next_gen) = p.gen_all.checked_sub(meta.init_generated) else {
        return false;
    };
    // an ordered seed stop can insert the failing state before updating p.init
    let init_cap = if one_per_key && p.init == 0 && p.depth == 0 {
        kept
    } else {
        p.init
    };
    let seeds = if one_per_key {
        p.init <= kept
    } else {
        p.init == kept
    };
    seeds
        && (p.init != 0 || (next_gen == 0 && p.depth == 0))
        && (kept != 0 || (p.distinct == 0 && next_gen == 0))
        && p.distinct <= init_cap.saturating_add(next_gen)
        && stop.init.is_none_or(|cut| {
            cut.generated <= meta.init_generated
                && cut.distinct <= cut.generated
                && cut.distinct <= init_cap
                && cut.distinct <= p.distinct
        })
}

/// A check that failed in the search of a model with PROPERTIES, one of which may fail before it.
/// TLC's liveness step after the failure decides how TLC reports it
fn unordered_beside_properties(sighting: Sighting) -> DeviceStop {
    DeviceStop::Liveness(
        "a check failed in the search, which the GPU liveness pass does not order among the PROPERTIES' own".into(),
    )
    .after_failure(sighting)
}

/// The ordered walk to the first failure of a search that also filled a buffer. None leaves the
/// full buffer to stop the run: the failure the device flagged is on a state TLC never checks
fn beside_capacity<X: Expand>(
    request: &DeviceRequest<'_>,
    tracer: &mut X,
) -> Result<Option<OrderedPath>, DeviceStop>
where
    X::Error: TraceExpandError,
{
    if tracer.action_ids().is_empty() {
        return Ok(None);
    }
    match reconstruct_ordered(tracer, request.trace_limit().get()).map_err(trace_error) {
        Ok(path) => Ok(Some(path)),
        Err(DeviceStop::Evidence(Evidence::Unreached(_))) => Ok(None),
        Err(stop) => Err(stop),
    }
}

fn trace_error<E: TraceExpandError>(e: TraceError<E>) -> DeviceStop {
    DeviceStop::Evidence(match e {
        TraceError::Evidence(m) => Evidence::Ordered(m),
        TraceError::Limit(n) => Evidence::TraceLimit(n),
        TraceError::Unreached(n) => Evidence::Unreached(n),
        TraceError::Broken(i) => Evidence::Broken(i),
        TraceError::Expand(e) => return expand_stop(&e),
    })
}

/// How a tracer that failed to expand settles: a buffer the device had no memory for stops
/// the run as the search's own would, a typed record error is that record's evidence, and
/// anything else is damaged trace evidence
pub(super) fn expand_stop<E: TraceExpandError>(e: &E) -> DeviceStop {
    if let Some(m) = e.memory() {
        return DeviceStop::Memory(m);
    }
    DeviceStop::Evidence(match e.ordered_record() {
        Some(err) => Evidence::OrderedRecord(err),
        None => Evidence::Trace(e.to_string()),
    })
}

fn finished(
    request: &DeviceRequest<'_>,
    totals: WorkerStop,
    roots: u64,
) -> Result<DeviceExit, DeviceStop> {
    let claim = ExitClaim::new(
        request.claim().clone(),
        SearchExit::Bfs(BfsExit::Finished { totals, roots }),
    )
    .map_err(DeviceStop::Claim)?;
    Ok(DeviceExit {
        device: None,
        search: Value::Null,
        claim,
        progress: None,
        build: Duration::ZERO,
    })
}

fn stopped(
    request: &DeviceRequest<'_>,
    reason: ClaimStop,
    progress: Option<Progress>,
    partial: Option<LevelProgress>,
) -> Result<DeviceExit, DeviceStop> {
    let claim = ExitClaim::new(
        request.claim().clone(),
        SearchExit::Stopped(EngineStop {
            reason,
            progress: progress.unwrap_or(Progress::Unavailable),
        }),
    )
    .map_err(DeviceStop::Claim)?;
    Ok(DeviceExit {
        device: None,
        search: Value::Null,
        claim,
        progress: partial,
        build: Duration::ZERO,
    })
}

/// The distinct roots of a drained search, as the ordered Init stream keys them, which must
/// hold every state Init generated, fail none, and seed what the device seeded, where
/// `one_per_key` says equal states seed once
fn ordered_roots<X: Expand>(
    tracer: &mut X,
    (generated, seeded): (u64, u64),
    one_per_key: bool,
) -> Result<u64, DeviceStop>
where
    X::Error: TraceExpandError,
{
    if tracer.action_ids().is_empty() {
        return Err(Evidence::DisplayOnly.into());
    }
    let stream = tracer
        .ordered_init()
        .map_err(|e| expand_stop(&e))?
        .ok_or(Evidence::DisplayOnly)?;
    if stream.len() as u64 != generated {
        return Err(Disagreement::InitLength {
            generated,
            ordered: stream.len() as u64,
        }
        .into());
    }
    let mut keys = HashSet::new();
    let mut kept = 0u64;
    for (ordinal, c) in stream.iter().enumerate() {
        let failed = Disagreement::InitFailed {
            ordinal: ordinal as u64,
        };
        match c {
            Candidate::Kept { key, code, .. } => {
                kept += 1;
                if keys.insert(*key) && *code != 0 {
                    return Err(failed.into());
                }
            }
            Candidate::Pruned { code: 0, .. } => {}
            Candidate::Intermediate
            | Candidate::Pruned { .. }
            | Candidate::BeforeInsertion { .. }
            | Candidate::Fault { .. }
            | Candidate::Overflow { .. }
            | Candidate::Incomplete(_)
            | Candidate::Trapped(_) => return Err(failed.into()),
        }
    }
    let roots = keys.len() as u64;
    let ordered = if one_per_key { roots } else { kept };
    if ordered != seeded {
        return Err(Disagreement::Seeded {
            device: seeded,
            ordered,
        }
        .into());
    }
    Ok(roots)
}

/// The claim of a fair accepting cycle, over the whole search in TLC's order
fn lasso<X: Expand>(
    request: &DeviceRequest<'_>,
    totals: WorkerStop,
    check: usize,
    walk: &ProductWalk,
    tracer: &mut X,
) -> Result<DeviceExit, DeviceStop>
where
    X::Error: TraceExpandError,
{
    if tracer.action_ids().is_empty() {
        return Err(Evidence::DisplayOnly.into());
    }
    // admission refuses such a model already, and a cycle of the finished graph is never the
    // finite behavior TLC reports, so no request that got past it may settle as one either
    if request
        .meta()
        .live_meta()
        .is_some_and(|live| live.has_safety_temporal())
    {
        return Err(DeviceStop::Metadata(Metadata::Checks(
            ChecksRefusal::SafetyTemporal,
        )));
    }
    let graph = reconstruct_graph(tracer, request.trace_limit().get())
        .map_err(trace_error)?
        .ok_or(Disagreement::EarlyFailure)?;
    let ordered = graph
        .counts
        .ok_or(Evidence::Lasso("leaves an empty graph"))?;
    if ordered != totals {
        return Err(Disagreement::Counts {
            claimed: ClosingTotals::Bfs(totals),
            ordered,
        }
        .into());
    }
    let property = request
        .meta()
        .live_meta()
        .and_then(|live| live.checks.get(check))
        .and_then(|c| NonEmpty::try_from(c.property.clone()).ok())
        .ok_or(Evidence::Lasso("names no temporal check"))?;
    let lasso = product_lasso(
        Check {
            index: u32::try_from(check).map_err(|_| Evidence::Index)?,
            name: property,
        },
        walk,
        &graph.roots,
        &graph.rows,
    )
    .map_err(Evidence::Lasso)?;
    let roots = passed_roots(&graph.roots)?;
    let rows = passed_rows(&graph.rows)?;
    let claim = ExitClaim::new(
        request.claim().clone(),
        SearchExit::Bfs(BfsExit::Lasso(LassoExit {
            history: History { roots, rows },
            lasso,
            status: TemporalStatus::Complete,
        })),
    )
    .map_err(DeviceStop::Claim)?;
    Ok(DeviceExit {
        device: None,
        search: Value::Null,
        claim,
        progress: None,
        build: Duration::ZERO,
    })
}

/// The walk with the build of Next that makes each step, or why the search holds no such
/// walk. A step from a state to itself is claimed as stuttering, which every behavior may do
/// whether or not Next makes it
fn product_lasso(
    property: Check,
    walk: &ProductWalk,
    roots: &[Initial],
    rows: &[Vec<Edge>],
) -> Result<Lasso, &'static str> {
    fn found(c: &Candidate<Admission>) -> Option<&[u64]> {
        match c {
            Candidate::Kept {
                state,
                key: Admission::New,
                ..
            } => Some(state),
            _ => None,
        }
    }
    // discoveries number the new initial states, then each row's new successors
    let discovered: HashMap<&[u64], usize> = roots
        .iter()
        .map(|r| &r.result)
        .chain(rows.iter().flatten().map(|e| &e.result))
        .filter_map(found)
        .enumerate()
        .map(|(id, state)| (state, id))
        .collect();
    let (first, _) = walk.nodes.first().ok_or("has no state")?;
    if walk.close >= walk.nodes.len() {
        return Err("has no cycle");
    }
    let initial = roots
        .iter()
        .find(|r| found(&r.result) == Some(first))
        .ok_or("starts at no initial state")?
        .ordinal;
    let nodes = walk
        .nodes
        .iter()
        .enumerate()
        .map(|(i, (state, tableau))| {
            let (to, _) = walk.nodes.get(i + 1).unwrap_or(&walk.nodes[walk.close]);
            let edge = if to == state {
                ClaimEdge::Stutter {}
            } else {
                let row = discovered
                    .get(state.as_slice())
                    .and_then(|&id| rows.get(id))
                    .ok_or("passes a state the search never expanded")?;
                let build = row
                    .iter()
                    .find(|e| matches!(&e.result, Candidate::Kept { state, .. } if state == to))
                    .ok_or("takes a step Next does not make")?;
                ClaimEdge::Real {
                    occurrence: build.claim_occurrence(),
                }
            };
            Ok(Node {
                state: state.clone(),
                tableau: *tableau,
                edge,
            })
        })
        .collect::<Result<_, &'static str>>()?;
    let witnesses: Vec<u64> = walk.witnesses.iter().map(|&i| i as u64).collect();
    Ok(Lasso {
        property,
        initial,
        nodes,
        close_to: walk.close as u64,
        views: None,
        acceptance: if witnesses.is_empty() {
            Acceptance::Unconditional {}
        } else {
            Acceptance::Sets { witnesses }
        },
    })
}

fn passed_roots(roots: &[Initial]) -> Result<Vec<ClaimCandidate>, DeviceStop> {
    roots.iter().map(|r| passed(&r.result)).collect()
}

/// Complete rows, every one of whose builds passed
fn passed_rows(rows: &[Vec<Edge>]) -> Result<Vec<Expansion>, DeviceStop> {
    rows.iter()
        .enumerate()
        .map(|(parent, row)| {
            Ok(Expansion {
                intermediates: row
                    .iter()
                    .filter(|e| matches!(e.result, Candidate::Intermediate))
                    .count() as u64,
                parent: parent as u64,
                visit: Visit::Dequeue,
                emissions: row
                    .iter()
                    .filter(|e| !matches!(e.result, Candidate::Intermediate))
                    .map(|e| Ok(emission(e, passed(&e.result)?)))
                    .collect::<Result<_, DeviceStop>>()?,
            })
        })
        .collect()
}

/// What the first serial failure is: a check the claim names, or a value outside the encoding
pub(super) enum Failure<T> {
    Check {
        check: T,
        bits: u64,
    },
    Encoding {
        site: u64,
        reason: Option<TrapReason>,
        stage: Option<TrapStage>,
        bits: u64,
    },
}

/// What a failed build tells about its stage. The trace record keeps a build's site and
/// reason, so only the fork, which no constraint can raise, names one
fn build_stage(site: u64) -> Option<TrapStage> {
    match classify_site(site) {
        SiteRef::Fork => Some(TrapStage::Next),
        SiteRef::EvalError
        | SiteRef::Table(_)
        | SiteRef::Generated
        | SiteRef::Composed
        | SiteRef::Incomplete
        | SiteRef::Truncated
        | SiteRef::None => None,
    }
}

/// An invariant failure from its code, kept or pruned
pub(super) fn invariant(
    request: &DeviceRequest<'_>,
    code: u32,
    fate: Fate,
) -> Result<Failure<(warpspec_abi::wire::claim::Check, Fate, Predicate)>, DeviceStop> {
    let flags = request.meta().check_flags();
    let decoded = match fate {
        Fate::Pruned => match flags.decode_pruned(code) {
            Some(DecodedPrunedCode::Invariant(d)) => d,
            Some(DecodedPrunedCode::Truncated) => {
                return Ok(Failure::Encoding {
                    site: TRUNCATED_SITE,
                    reason: None,
                    stage: Some(TrapStage::Next),
                    bits: ERR_ENCODING,
                });
            }
            Some(DecodedPrunedCode::Property { index, .. }) => {
                return Err(Evidence::PrunedProperty(index).into());
            }
            None => return Err(Evidence::Code(code).into()),
        },
        Fate::Kept | Fate::Seen => flags.decode_inv(code).ok_or(Evidence::Code(code))?,
    };
    match decoded.kind {
        InvFailureKind::Violated => Ok(Failure::Check {
            check: (
                request.invariant(decoded.index)?,
                fate,
                Predicate::Violated {},
            ),
            bits: ERR_INVARIANT,
        }),
        InvFailureKind::EvalError => Err(Evidence::UnraisedInvariant(decoded.index).into()),
        InvFailureKind::Overflow => Ok(Failure::Encoding {
            site: NO_SITE,
            reason: decoded.trap,
            stage: Some(TrapStage::Invariant),
            bits: ERR_INVARIANT,
        }),
    }
}

pub(super) fn fault(site: u64, raised: RaisedKind) -> Result<Fault, DeviceStop> {
    match raised {
        RaisedKind::Unknown => Err(Evidence::UnknownRaised.into()),
        RaisedKind::Assert | RaisedKind::Core | RaisedKind::Module | RaisedKind::Undefined => {
            Ok(Fault { site, raised })
        }
    }
}

/// A checked state that passed, as the claim admits it
fn passed(c: &Candidate<Admission>) -> Result<ClaimCandidate, DeviceStop> {
    let (state, admission) = match c {
        Candidate::Kept {
            state,
            key: Admission::New,
            code: 0,
        } => (state, ClaimAdmission::New),
        Candidate::Kept {
            state,
            key: Admission::Seen(discovery),
            ..
        } => (
            state,
            ClaimAdmission::Seen {
                discovery: *discovery,
            },
        ),
        Candidate::Pruned { state, code: 0 } => (state, ClaimAdmission::Pruned),
        Candidate::Intermediate
        | Candidate::Kept { .. }
        | Candidate::Pruned { .. }
        | Candidate::BeforeInsertion { .. }
        | Candidate::Fault { .. }
        | Candidate::Overflow { .. }
        | Candidate::Incomplete(_)
        | Candidate::Trapped(_) => return Err(Disagreement::EarlyFailure.into()),
    };
    Ok(ClaimCandidate {
        state: state.clone(),
        admission,
    })
}

fn candidate(state: &[u64], admission: ClaimAdmission) -> ClaimCandidate {
    ClaimCandidate {
        state: state.to_vec(),
        admission,
    }
}

/// Resolves a failed check through the ordered walk `path`, which must agree with `stop`. None
/// is a device that also filled a buffer, whose own stop tells no more than that a check failed
fn ordered(
    request: &DeviceRequest<'_>,
    stop: Option<Stop>,
    path: &OrderedPath,
) -> Result<DeviceExit, DeviceStop> {
    let ordered_at = matches!(path.end, OrderedEnd::Init).then_some(InitCutoff {
        generated: path.roots().len() as u64,
        distinct: path.counts.distinct,
    });
    if let Some(stop) = stop
        && ordered_at != stop.init
    {
        return Err(Disagreement::Place {
            device: stop.init,
            ordered: ordered_at,
        }
        .into());
    }
    let (outcome, bits) = match path.end {
        OrderedEnd::Init => init_failure(request, path)?,
        OrderedEnd::Successor | OrderedEnd::Deadlock => expansion_failure(request, path)?,
    };
    if let Some(stop) = stop
        && stop.err & bits == 0
    {
        return Err(Disagreement::Kind {
            reported: stop.err,
            ordered: bits,
        }
        .into());
    }
    let exit = match outcome {
        Settled::Answer(exit) => *exit,
        Settled::Encoding {
            site,
            reason,
            stage,
        } => {
            let site = NonZeroU64::new(site)
                .filter(|s| {
                    matches!(
                        classify_site(s.get()),
                        SiteRef::Table(_) | SiteRef::Fork | SiteRef::Truncated | SiteRef::None
                    )
                })
                .ok_or(Evidence::Site(site))?;
            let progress = match path.end {
                OrderedEnd::Init => Progress::InitPrefix(InitPrefix {
                    emitted: path.counts.initial,
                    inserted: path.counts.distinct,
                }),
                OrderedEnd::Successor | OrderedEnd::Deadlock if path.counts.reachable() => {
                    Progress::WorkerStop(path.counts)
                }
                OrderedEnd::Successor | OrderedEnd::Deadlock => Progress::Unavailable,
            };
            return stopped(
                request,
                ClaimStop::from_trap_at(site, reason, stage),
                Some(progress),
                None,
            );
        }
    };
    let claim = ExitClaim::new(request.claim().clone(), SearchExit::Bfs(exit))
        .map_err(DeviceStop::Claim)?;
    let claimed = claim.unverified_totals();
    if claimed != ClosingTotals::Bfs(path.counts) {
        return Err(Disagreement::Counts {
            claimed,
            ordered: path.counts,
        }
        .into());
    }
    Ok(DeviceExit {
        device: None,
        search: Value::Null,
        claim,
        progress: None,
        build: Duration::ZERO,
    })
}

enum Settled {
    Answer(Box<BfsExit>),
    Encoding {
        site: u64,
        reason: Option<TrapReason>,
        stage: Option<TrapStage>,
    },
}

fn settled<T>(
    failure: Failure<T>,
    answer: impl FnOnce(T) -> BfsExit,
) -> Result<(Settled, u64), DeviceStop> {
    Ok(match failure {
        Failure::Check { check, bits } => (Settled::Answer(Box::new(answer(check))), bits),
        Failure::Encoding {
            site,
            reason,
            stage,
            bits,
        } => (
            Settled::Encoding {
                site,
                reason,
                stage,
            },
            bits,
        ),
    })
}

fn init_failure(
    request: &DeviceRequest<'_>,
    path: &OrderedPath,
) -> Result<(Settled, u64), DeviceStop> {
    let (last, before) = path
        .roots()
        .split_last()
        .ok_or(Evidence::Ordered("an Init failure with no initial state"))?;
    let mut checked = before
        .iter()
        .map(|r| passed(&r.result))
        .collect::<Result<Vec<_>, _>>()?;
    let failure = match &last.result {
        Candidate::Kept {
            state,
            key: Admission::New,
            code,
        } if *code != 0 => {
            checked.push(candidate(state, ClaimAdmission::New));
            invariant(request, *code, Fate::Kept)?.map(InitFault::Check, initial_invariant)
        }
        Candidate::Pruned { state, code } if *code != 0 => {
            checked.push(candidate(state, ClaimAdmission::Pruned));
            invariant(request, *code, Fate::Pruned)?.map(InitFault::Check, initial_invariant)
        }
        Candidate::BeforeInsertion {
            check,
            state,
            site,
            raised,
        } => {
            checked.push(candidate(state, ClaimAdmission::BeforeInsertion));
            let fault = fault(*site, *raised)?;
            let check = match check {
                BeforeInsertion::Constraint(i) => InitialCheck::Constraint {
                    which: request.constraint(*i)?,
                    fault,
                },
                BeforeInsertion::View => InitialCheck::View { fault },
                BeforeInsertion::ActionConstraint(_) => {
                    return Err(Evidence::Ordered("action constraint in Init").into());
                }
            };
            Failure::Check {
                check: InitFault::Check(check),
                bits: ERR_ENCODING | ERR_INVARIANT,
            }
        }
        Candidate::Fault { site, raised, .. } => Failure::Check {
            check: InitFault::Generation(fault(*site, *raised)?),
            bits: ERR_ENCODING | ERR_INVARIANT,
        },
        Candidate::Overflow { site, reason, .. } => Failure::Encoding {
            site: *site,
            reason: *reason,
            stage: build_stage(*site),
            bits: ERR_ENCODING,
        },
        Candidate::Incomplete(words) => Failure::Check {
            check: InitFault::Incomplete(PartialState {
                words: words.clone(),
            }),
            bits: ERR_ENCODING,
        },
        Candidate::Trapped(_) => return Err(Evidence::Trapped.into()),
        Candidate::Intermediate | Candidate::Kept { .. } | Candidate::Pruned { .. } => {
            return Err(Evidence::Ordered("Init ended at a state that passed").into());
        }
    };
    settled(failure, |failure| {
        BfsExit::InitFailure(InitExit {
            failure,
            checked,
            tail: InitTail::Immediate,
        })
    })
}

fn initial_invariant(
    (which, fate, predicate): (warpspec_abi::wire::claim::Check, Fate, Predicate),
) -> InitialCheck {
    InitialCheck::Invariant {
        which,
        fate,
        predicate,
    }
}

fn successor_invariant(
    (which, fate, predicate): (warpspec_abi::wire::claim::Check, Fate, Predicate),
) -> SuccessorCheck {
    SuccessorCheck::Invariant {
        which,
        fate,
        predicate,
    }
}

impl<T> Failure<T> {
    fn map<U, V>(self, wrap: impl FnOnce(V) -> U, f: impl FnOnce(T) -> V) -> Failure<U> {
        match self {
            Self::Check { check, bits } => Failure::Check {
                check: wrap(f(check)),
                bits,
            },
            Self::Encoding {
                site,
                reason,
                stage,
                bits,
            } => Failure::Encoding {
                site,
                reason,
                stage,
                bits,
            },
        }
    }
}

fn emission(e: &Edge, candidate: ClaimCandidate) -> Emission {
    Emission {
        occurrence: e.claim_occurrence(),
        candidate,
    }
}

fn expansion_failure(
    request: &DeviceRequest<'_>,
    path: &OrderedPath,
) -> Result<(Settled, u64), DeviceStop> {
    let roots = passed_roots(path.roots())?;
    let (last, before) = path
        .rows()
        .split_last()
        .ok_or(Evidence::Ordered("a successor failure with no expansion"))?;
    let mut rows = passed_rows(before)?;
    let parent = before.len() as u64;
    let failure = match path.end {
        OrderedEnd::Deadlock => {
            if !last.is_empty() {
                return Err(Evidence::Ordered("a deadlock with successors").into());
            }
            rows.push(Expansion {
                intermediates: 0,
                parent,
                visit: Visit::Dequeue,
                emissions: Vec::new(),
            });
            Failure::Check {
                check: ExpansionFault::Deadlock,
                bits: ERR_DEADLOCK,
            }
        }
        OrderedEnd::Init => {
            return Err(Evidence::Ordered("an Init failure read as an expansion").into());
        }
        OrderedEnd::Successor => {
            let (failing, prefix) = last
                .split_last()
                .ok_or(Evidence::Ordered("a successor failure with no build"))?;
            let mut emissions = prefix
                .iter()
                .filter(|e| !matches!(e.result, Candidate::Intermediate))
                .map(|e| Ok(emission(e, passed(&e.result)?)))
                .collect::<Result<Vec<_>, DeviceStop>>()?;
            let failure = successor(request, failing, &mut emissions)?;
            rows.push(Expansion {
                intermediates: prefix
                    .iter()
                    .filter(|e| matches!(e.result, Candidate::Intermediate))
                    .count() as u64,
                parent,
                visit: Visit::Dequeue,
                emissions,
            });
            failure
        }
    };
    settled(failure, |failure| {
        BfsExit::ExpansionFailure(ExpansionExit {
            history: History { roots, rows },
            failure,
            step: None,
        })
    })
}

/// The failing last build of the last row, appended to `emissions` when the claim lists it
fn successor(
    request: &DeviceRequest<'_>,
    e: &Edge,
    emissions: &mut Vec<Emission>,
) -> Result<Failure<ExpansionFault>, DeviceStop> {
    Ok(match &e.result {
        Candidate::Kept {
            state,
            key: Admission::New,
            code,
        } if *code != 0 => {
            emissions.push(emission(e, candidate(state, ClaimAdmission::New)));
            invariant(request, *code, Fate::Kept)?.map(ExpansionFault::Check, successor_invariant)
        }
        Candidate::Pruned { state, code } if *code != 0 => {
            emissions.push(emission(e, candidate(state, ClaimAdmission::Pruned)));
            invariant(request, *code, Fate::Pruned)?.map(ExpansionFault::Check, successor_invariant)
        }
        Candidate::BeforeInsertion {
            check,
            state,
            site,
            raised,
        } => {
            emissions.push(emission(
                e,
                candidate(state, ClaimAdmission::BeforeInsertion),
            ));
            let fault = fault(*site, *raised)?;
            let check = match check {
                BeforeInsertion::Constraint(i) => SuccessorCheck::Constraint {
                    which: request.constraint(*i)?,
                    fault,
                },
                BeforeInsertion::ActionConstraint(i) => SuccessorCheck::ActionConstraint {
                    which: request.action_constraint(*i)?,
                    fault,
                },
                BeforeInsertion::View => SuccessorCheck::View { fault },
            };
            Failure::Check {
                check: ExpansionFault::Check(check),
                bits: ERR_ENCODING | ERR_INVARIANT,
            }
        }
        Candidate::Fault { site, raised, .. } => Failure::Check {
            check: ExpansionFault::Next {
                occurrence: e.claim_occurrence(),
                fault: fault(*site, *raised)?,
            },
            bits: ERR_ENCODING | ERR_INVARIANT,
        },
        Candidate::Overflow { site, reason, .. } => Failure::Encoding {
            site: *site,
            reason: *reason,
            stage: build_stage(*site),
            bits: ERR_ENCODING,
        },
        Candidate::Incomplete(words) => Failure::Check {
            check: ExpansionFault::SuccessorUnassigned {
                occurrence: e.claim_occurrence(),
                state: PartialState {
                    words: words.clone(),
                },
            },
            bits: ERR_ENCODING,
        },
        Candidate::Trapped(_) => return Err(Evidence::Trapped.into()),
        Candidate::Intermediate | Candidate::Kept { .. } | Candidate::Pruned { .. } => {
            return Err(Evidence::Ordered("the walk ended at a successor that passed").into());
        }
    })
}
