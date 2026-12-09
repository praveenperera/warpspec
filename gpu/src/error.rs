//! Shared error and capacity-limit types for GPU orchestration.

use std::fmt;

/// Why a GPU search, simulation, or trace could not run to a verdict.
#[derive(Debug)]
pub enum SearchError {
    /// No driver or device to run on.
    Device(String),
    /// The driver would not load the kernels, as for a binary of another architecture.
    Load(String),
    /// The buffers the options ask for do not fit the GPU.
    Capacity(String),
    /// The search stopped with a message in the runner's words, such as
    /// `frontier overflow: ...`, or the driver failed mid-search.
    Stopped(String),
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Device(m) | Self::Load(m) | Self::Capacity(m) | Self::Stopped(m) => {
                f.write_str(m)
            }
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

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Limit::Span(_) => f.write_str("checker error: table full"),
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
