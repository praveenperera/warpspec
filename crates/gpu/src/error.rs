//! Shared error and capacity-limit types for GPU orchestration.

use std::fmt;

pub use warpspec_abi::CapacityKind;
use warpspec_lir::meta::{ChecksRefusal, InitError};

use crate::trace::OrderedRecordError;

/// Typed runtime capacity stop raised by GPU orchestration (frontier/candidate overflow or
/// compact set exhaustion), carrying both the [`CapacityKind`] and human display message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapacityLimit {
    pub kind: CapacityKind,
    pub message: String,
}

impl CapacityLimit {
    pub fn new(kind: CapacityKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
}

impl fmt::Display for CapacityLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for CapacityLimit {}

/// Why a GPU search, simulation, or trace could not run to a verdict.
#[derive(Debug)]
pub enum SearchError {
    /// No driver or device to run on.
    Device(String),
    /// The driver would not load the kernels, as for a binary of another architecture.
    Load(String),
    /// The buffers the options ask for do not fit the GPU.
    Capacity(String),
    /// A runtime buffer limit (frontier/candidate overflow or compact set full) stopped the
    /// search with a typed [`CapacityKind`].
    CapacityLimit { kind: CapacityKind, message: String },
    /// The search stopped with a message, or the driver failed mid-search.
    Stopped(String),
    /// The model's initial-state evidence is malformed or incomplete.
    Init(InitError),
    /// The model's metadata cannot support a verdict search.
    Checks(ChecksRefusal),
    /// The device's own words contradict each other, so they settle nothing.
    Inconsistent(Inconsistency),
    /// Decoding the device's ordered trace records failed with a typed reason.
    OrderedRecord(OrderedRecordError),
}

impl SearchError {
    /// The typed reason a report carries, or its text
    pub fn of_report(e: eyre::Report) -> Self {
        let e = match e.downcast::<Self>() {
            Ok(typed) => return typed,
            Err(e) => e,
        };
        let e = match e.downcast::<Limit>() {
            Ok(limit) => return limit.into(),
            Err(e) => e,
        };
        let e = match e.downcast::<CapacityLimit>() {
            Ok(CapacityLimit { kind, message }) => return Self::CapacityLimit { kind, message },
            Err(e) => e,
        };
        let e = match e.downcast::<InitError>() {
            Ok(init) => return Self::Init(init),
            Err(e) => e,
        };
        let e = match e.downcast::<OrderedRecordError>() {
            Ok(record) => return Self::OrderedRecord(record),
            Err(e) => e,
        };
        match e.downcast::<ChecksRefusal>() {
            Ok(refusal) => Self::Checks(refusal),
            Err(e) => Self::Stopped(format!("{e:#}")),
        }
    }
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device(m)
            | Self::Load(m)
            | Self::Capacity(m)
            | Self::CapacityLimit { message: m, .. }
            | Self::Stopped(m) => f.write_str(m),
            Self::Init(e) => write!(f, "{e}"),
            Self::Checks(r) => write!(f, "{r}"),
            Self::Inconsistent(i) => write!(f, "checker error: {i}"),
            Self::OrderedRecord(e) => write!(f, "{e}"),
        }
    }
}

/// A plain search's control and stats words that no finished or stopped search can leave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inconsistency {
    /// A stop with none of the bits a kernel sets.
    EmptyStop,
    /// Error bits no plain search kernel sets.
    UnknownBits(u64),
    /// Init generated no state, yet the search counted states.
    EmptyInitCounted { generated: u64, distinct: u64 },
}

impl fmt::Display for Inconsistency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyStop => f.write_str("the search stopped with no error bit"),
            Self::UnknownBits(bits) => {
                write!(f, "the search stopped with unknown error bits {bits:#x}")
            }
            Self::EmptyInitCounted {
                generated,
                distinct,
            } => write!(
                f,
                "Init generated no state, yet the search counted {generated} generated and {distinct} distinct"
            ),
        }
    }
}

impl std::error::Error for SearchError {}

/// Why a GPU liveness pass did not run to a verdict.
#[derive(Debug)]
pub enum LiveError {
    /// No driver or device to run on.
    Device(String),
    /// The driver would not load the kernels.
    Load(String),
    /// The recording and the products do not fit the GPU; the caller can check on the CPU.
    TooLarge(String),
    /// The recording's visited set of `slots` slots filled, although it was sized from the
    /// safety search.
    TableFull { slots: u64 },
    /// The driver failed mid-run, or the pass broke one of its own invariants (a count other
    /// than the safety search's, a lasso the graph does not hold): a `checker error:` message.
    Failed(String),
}

impl fmt::Display for LiveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device(m) | Self::Load(m) | Self::TooLarge(m) | Self::Failed(m) => f.write_str(m),
            Self::TableFull { slots } => write!(
                f,
                "the liveness recording's visited set of {slots} slots filled"
            ),
        }
    }
}

impl std::error::Error for LiveError {}

/// The buffer a span's expansion overflowed during a compact or spill search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Full {
    /// The level table, which removes duplicates within a level (`--slots`).
    LevelTable,
    /// The candidate buffer, which holds a span's level-new successors (`--frontier`).
    Candidates,
}

/// A limit of the compact search's buffers, not of the spec, that stopped it. Displayed in the
/// runner's `checker error:` wording so callers rank it like the CPU and CUDA drivers'
/// capacity errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// One state's successors overflow this buffer, so no span is short enough.
    Span(Full),
    /// Without `--spill`, `lost` new states found no entry in the compact set at `depth`,
    /// which held `held` of the `cap` keys its `buckets` buckets of `per` entries hold.
    SetFull {
        depth: u64,
        lost: u64,
        held: u64,
        cap: u64,
        buckets: u64,
        per: u32,
    },
}

impl Limit {
    /// Typed capacity kind for this compact/spill buffer limit.
    pub const fn capacity_kind(self) -> CapacityKind {
        match self {
            Limit::Span(Full::LevelTable) => CapacityKind::TableFull,
            Limit::Span(Full::Candidates) => CapacityKind::FrontierFull,
            Limit::SetFull { .. } => CapacityKind::CompactSetFull,
        }
    }
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Limit::Span(Full::LevelTable) => f.write_str("checker error: table full"),
            Limit::Span(Full::Candidates) => f.write_str("checker error: frontier full"),
            Limit::SetFull {
                depth,
                lost,
                held,
                cap,
                buckets,
                per,
            } => write!(
                f,
                "checker error: compact set full at depth {depth}: {lost} states found no entry with {held} of {cap} held (load {:.4}, {buckets} buckets of {per})",
                held as f64 / cap as f64
            ),
        }
    }
}

impl std::error::Error for Limit {}

impl From<Limit> for SearchError {
    fn from(limit: Limit) -> Self {
        let message = limit.to_string();
        Self::CapacityLimit {
            kind: limit.capacity_kind(),
            message: match message.strip_prefix("checker error: ") {
                Some(bare) => bare.to_owned(),
                None => message,
            },
        }
    }
}

impl From<OrderedRecordError> for SearchError {
    fn from(error: OrderedRecordError) -> Self {
        Self::OrderedRecord(error)
    }
}
