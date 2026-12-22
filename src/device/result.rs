//! The single owner that settles a GPU run
//!
//! A level-synchronous search knows which level stopped, not which failure TLC's serial
//! search meets first, and its counts at a stop reach partway into that level. So a stop at a
//! check is resolved only through the ordered trace walk (`warpspec_trace::reconstruct_ordered`),
//! whose checked prefix becomes the claim's history and whose counts become its totals. A
//! drained search claims its own closing totals, with the distinct roots the ordered Init
//! stream gives. A full buffer is a stop with no answer. Anything the device, its metadata or
//! its trace cannot establish is a typed [`DeviceStop`], never a guessed field

use std::collections::HashSet;
use std::fmt;
use std::num::NonZeroU64;
use std::ops::DerefMut;

use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{ClosingTotals, InitPrefix, WorkerStop};
use warpspec_abi::wire::claim::{
    Admission as ClaimAdmission, BfsExit, Candidate as ClaimCandidate, ClaimError, Emission,
    EngineStop, ExitClaim, Expansion, ExpansionExit, ExpansionFault, Fault, History, InitExit,
    InitFault, InitTail, InitialCheck, PartialState, Predicate, Progress, SearchExit,
    Stop as ClaimStop, SuccessorCheck, Visit,
};
use warpspec_abi::{
    DecodedPrunedCode, InvFailureKind, NO_SITE, RaisedKind, SiteRef, TRUNCATED_SITE, classify_site,
};
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use warpspec_gpu::bfs::{PlainEnd, PlainOutcome};
use warpspec_gpu::trace::OrderedRecordError;
use warpspec_gpu::{Inconsistency, SearchError, Totals};
use warpspec_lir::meta::{ERR_INIT_VIEW, InitCutoff, Stop};
use warpspec_trace::search::Error as TraceError;
use warpspec_trace::{
    Admission, BeforeInsertion, Candidate, Edge, Expand, OrderedEnd, OrderedPath,
    reconstruct_ordered,
};

use super::sim::{WalkDecline, WalkMismatch};
use super::{DeviceRequest, Metadata, Mismatch, cpu_blocker};

/// What a device run claims: the canonical claim the supervisor verifies, with the partial
/// counts of a search a buffer stopped, which only a diagnostic reads
#[derive(Debug)]
pub struct DeviceExit {
    // capacity can stop allocation before the search returns a device name
    pub(crate) device: Option<String>,
    claim: ExitClaim,
    progress: Option<LevelProgress>,
}

impl DeviceExit {
    /// The claim of settled walks, which have no search progress
    pub(super) fn of_walks(device: String, claim: ExitClaim) -> Self {
        Self {
            device: Some(device),
            claim,
            progress: None,
        }
    }

    /// The canonical claim
    pub fn claim(&self) -> &ExitClaim {
        &self.claim
    }

    /// The counts a level-synchronous search had when a buffer stopped it, never TLC's totals
    pub fn progress(&self) -> Option<&LevelProgress> {
        self.progress.as_ref()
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
    /// No driver or device to run on
    Device(String),
    /// The driver would not load the kernels
    Load(String),
    /// The buffers the options ask for do not fit the device
    Memory(String),
    /// The driver failed mid-run
    Driver(String),
    /// The model's metadata cannot support a verdict
    Metadata(Metadata),
    /// The supervisor's request does not describe the model the device runs
    Request(Mismatch),
    /// The device or its trace lacks or contradicts the evidence a claim needs
    Evidence(Evidence),
    /// A walk ended on evidence the GPU's kernels cannot give
    Walk(WalkDecline),
    /// Claim admission rejected the evidence
    Claim(ClaimError),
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
            | Self::Checks(_)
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
            | Self::Checks(_)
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
    /// Only semantic limits are refusals, even when automatic mode can retry on the CPU
    pub fn claim(&self, request: &DeviceRequest<'_>) -> Result<ExitClaim, ClaimError> {
        let text = self
            .to_string()
            .try_into()
            .map_err(|_| ClaimError::Evidence)?;
        let reason = match self {
            Self::Device(_)
            | Self::Load(_)
            | Self::Memory(_)
            | Self::Driver(_)
            | Self::Evidence(Evidence::TraceLimit(_)) => ClaimStop::Internal { message: text },
            _ => match self.decline_blocker() {
                Some(_) => ClaimStop::Refusal { reason: text },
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
        use warpspec_lir::gpu::Kind;
        match self {
            Self::Lowering(b) => Some((**b).clone()),
            Self::Device(m) => Some(cpu_blocker(Kind::Device, m)),
            Self::Load(m) => Some(cpu_blocker(Kind::KernelCompile, m)),
            Self::Memory(m) => Some(cpu_blocker(Kind::Capacity, m)),
            Self::Evidence(e @ Evidence::TraceLimit(_)) => Some(cpu_blocker(Kind::Capacity, e)),
            Self::Request(Mismatch::Liveness) => {
                Some(cpu_blocker(Kind::Liveness, Mismatch::Liveness))
            }
            Self::Metadata(Metadata::Checks(checks)) => Some(checks.blocker("GPU")),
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
            Self::Driver(_)
            | Self::Claim(_)
            | Self::Evidence(
                Evidence::DisplayOnly
                | Evidence::Ordered(_)
                | Evidence::OrderedRecord(_)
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
                | Evidence::UnknownRaised,
            )
            | Self::Metadata(
                Metadata::Init(_) | Metadata::UnnamedInvariant(_) | Metadata::NoSlots,
            )
            | Self::Request(
                Mismatch::Search(_)
                | Mismatch::Words { .. }
                | Mismatch::Deadlock { .. }
                | Mismatch::Storage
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
            SearchError::Checks(r) => Self::Metadata(r.into()),
            SearchError::Inconsistent(i) => Self::Evidence(Evidence::Device(i)),
            SearchError::OrderedRecord(e) => Self::Evidence(Evidence::OrderedRecord(e)),
            // a typed capacity stop is a claim, which `settle` makes before this
            SearchError::CapacityLimit { message, .. } => Self::Driver(message),
        }
    }
}

impl fmt::Display for DeviceStop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device(m) | Self::Load(m) | Self::Memory(m) | Self::Driver(m) => f.write_str(m),
            Self::Lowering(b) => write!(f, "{b}"),
            Self::Metadata(m) => write!(f, "{m}"),
            Self::Request(m) => write!(f, "{m}"),
            Self::Evidence(e) => write!(f, "{e}"),
            Self::Walk(w) => write!(f, "{w}"),
            Self::Claim(e) => write!(f, "{e}"),
        }
    }
}

/// Evidence a claim needs that the device or its trace lacks or contradicts
#[derive(Debug, PartialEq, Eq)]
pub enum Evidence {
    /// The tracer can show a path but has no ordered builds to settle a run with
    DisplayOnly,
    /// The ordered walk refused the backend's occurrence evidence
    Ordered(&'static str),
    /// Decoding the device's ordered records failed with a typed reason
    OrderedRecord(OrderedRecordError),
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
    /// A failure whose raised kind is unknown
    UnknownRaised,
}

impl fmt::Display for Evidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DisplayOnly => f.write_str("the tracer has no ordered evidence to settle a run"),
            Self::Ordered(m) => write!(f, "the ordered trace refused the device's evidence: {m}"),
            Self::OrderedRecord(e) => write!(f, "{e}"),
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

/// Settles a run on its admitted request: the device's search result, and the tracer that
/// shows or walks its trace, which is called only when the claim needs it. The one owner of
/// how a device's report becomes a claim
pub fn settle<X: Expand>(
    request: &DeviceRequest<'_>,
    search: Result<PlainOutcome, SearchError>,
    tracer: &mut X,
) -> Result<DeviceExit, DeviceStop>
where
    X::Error: TraceExpandError,
{
    settle_with(request, search, || Ok(tracer))
}

/// `settle`, opening the tracer only for an end the ordered walk settles, after every check
/// that needs none: a run whose kernels have no tracer compiled yet calls `open` at most
/// once, and its failure settles as the search's own would
pub fn settle_with<T, O>(
    request: &DeviceRequest<'_>,
    search: Result<PlainOutcome, SearchError>,
    open: O,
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
    let mut exit = match outcome.end(request.meta()).map_err(DeviceStop::of_search)? {
        PlainEnd::EmptyInit => {
            let totals = InitPrefix {
                emitted: 0,
                inserted: 0,
            }
            .close()
            .ok_or(Evidence::Device(Inconsistency::EmptyStop))?;
            finished(request, totals, 0)
        }
        PlainEnd::Finished { totals, seeded } => {
            // reject contradictory device counts before an unavailable Init stream can hide them
            let meta = request.meta();
            let kept = meta.init_states() as u64;
            if seeded > kept || (!meta.symmetry && seeded != kept) {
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
            let roots = ordered_roots(request, &mut *open()?, totals.initial, seeded)?;
            finished(request, totals, roots)
        }
        PlainEnd::Capacity { kind, partial } => stopped(
            request,
            ClaimStop::Capacity { limit: kind },
            None,
            Some(LevelProgress(partial)),
        ),
        PlainEnd::Failed { stop, partial } => {
            let meta = request.meta();
            let kept = meta.init_states() as u64;
            let Some(next_gen) = partial.gen_all.checked_sub(meta.init_generated) else {
                return Err(DeviceStop::Claim(ClaimError::Evidence));
            };
            // a symmetric seed stop can insert the failing state before updating partial.init
            let init_cap = if meta.symmetry && partial.init == 0 && partial.depth == 0 {
                kept
            } else {
                partial.init
            };
            if partial.init > kept
                || (!meta.symmetry && partial.init != kept)
                || (partial.init == 0 && (next_gen != 0 || partial.depth != 0))
                || (kept == 0 && (partial.distinct != 0 || next_gen != 0))
                || partial.distinct > init_cap.saturating_add(next_gen)
                || stop.init.is_some_and(|cut| {
                    cut.generated > meta.init_generated
                        || cut.distinct > cut.generated
                        || cut.distinct > init_cap
                        || cut.distinct > partial.distinct
                })
            {
                return Err(DeviceStop::Claim(ClaimError::Evidence));
            }
            if stop.err & ERR_INIT_VIEW != 0 {
                return Err(Evidence::InitView.into());
            }
            let mut tracer = open()?;
            if tracer.action_ids().is_empty() {
                return Err(Evidence::DisplayOnly.into());
            }
            let path = reconstruct_ordered(&mut *tracer, request.trace_limit().get())
                .map_err(trace_error)?;
            ordered(request, stop, &path)
        }
    }?;
    exit.device = Some(outcome.device);
    Ok(exit)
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
        claim,
        progress: None,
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
        claim,
        progress: partial,
    })
}

/// The distinct roots of a drained search, as the ordered Init stream keys them, which must
/// hold every state Init generated, fail none, and seed what the device seeded
fn ordered_roots<X: Expand>(
    request: &DeviceRequest<'_>,
    tracer: &mut X,
    generated: u64,
    seeded: u64,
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
            Candidate::Pruned { .. }
            | Candidate::BeforeInsertion { .. }
            | Candidate::Fault { .. }
            | Candidate::Overflow { .. }
            | Candidate::Incomplete(_) => return Err(failed.into()),
        }
    }
    let roots = keys.len() as u64;
    let ordered = if request.meta().symmetry { roots } else { kept };
    if ordered != seeded {
        return Err(Disagreement::Seeded {
            device: seeded,
            ordered,
        }
        .into());
    }
    Ok(roots)
}

/// What the first serial failure is: a check the claim names, or a value outside the encoding
pub(super) enum Failure<T> {
    Check { check: T, bits: u64 },
    Encoding { site: u64, bits: u64 },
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
        Candidate::Kept { .. }
        | Candidate::Pruned { .. }
        | Candidate::BeforeInsertion { .. }
        | Candidate::Fault { .. }
        | Candidate::Overflow { .. }
        | Candidate::Incomplete(_) => return Err(Disagreement::EarlyFailure.into()),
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

/// Resolves a stop at a check through the ordered walk `path`
fn ordered(
    request: &DeviceRequest<'_>,
    stop: Stop,
    path: &OrderedPath,
) -> Result<DeviceExit, DeviceStop> {
    let ordered_at = matches!(path.end, OrderedEnd::Init).then_some(InitCutoff {
        generated: path.roots().len() as u64,
        distinct: path.counts.distinct,
    });
    if ordered_at != stop.init {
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
    if stop.err & bits == 0 {
        return Err(Disagreement::Kind {
            reported: stop.err,
            ordered: bits,
        }
        .into());
    }
    let exit = match outcome {
        Settled::Answer(exit) => exit,
        Settled::Encoding(site) => {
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
            return stopped(request, ClaimStop::Encoding { site }, Some(progress), None);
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
        claim,
        progress: None,
    })
}

enum Settled {
    Answer(BfsExit),
    Encoding(u64),
}

fn settled<T>(
    failure: Failure<T>,
    answer: impl FnOnce(T) -> BfsExit,
) -> Result<(Settled, u64), DeviceStop> {
    Ok(match failure {
        Failure::Check { check, bits } => (Settled::Answer(answer(check)), bits),
        Failure::Encoding { site, bits } => (Settled::Encoding(site), bits),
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
        Candidate::Overflow { site, .. } => Failure::Encoding {
            site: *site,
            bits: ERR_ENCODING,
        },
        Candidate::Incomplete(words) => Failure::Check {
            check: InitFault::Incomplete(PartialState {
                words: words.clone(),
            }),
            bits: ERR_ENCODING,
        },
        Candidate::Kept { .. } | Candidate::Pruned { .. } => {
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
            Self::Encoding { site, bits } => Failure::Encoding { site, bits },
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
    let roots = path
        .roots()
        .iter()
        .map(|r| passed(&r.result))
        .collect::<Result<Vec<_>, _>>()?;
    let (last, before) = path
        .rows()
        .split_last()
        .ok_or(Evidence::Ordered("a successor failure with no expansion"))?;
    let mut rows = Vec::with_capacity(path.rows().len());
    for (parent, row) in before.iter().enumerate() {
        rows.push(Expansion {
            parent: parent as u64,
            visit: Visit::Dequeue,
            emissions: row
                .iter()
                .map(|e| Ok(emission(e, passed(&e.result)?)))
                .collect::<Result<_, DeviceStop>>()?,
        });
    }
    let parent = before.len() as u64;
    let failure = match path.end {
        OrderedEnd::Deadlock => {
            if !last.is_empty() {
                return Err(Evidence::Ordered("a deadlock with successors").into());
            }
            rows.push(Expansion {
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
                .map(|e| Ok(emission(e, passed(&e.result)?)))
                .collect::<Result<Vec<_>, DeviceStop>>()?;
            let failure = successor(request, failing, &mut emissions)?;
            rows.push(Expansion {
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
        Candidate::Overflow { site, .. } => Failure::Encoding {
            site: *site,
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
        Candidate::Kept { .. } | Candidate::Pruned { .. } => {
            return Err(Evidence::Ordered("the walk ended at a successor that passed").into());
        }
    })
}
