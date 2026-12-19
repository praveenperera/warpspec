//! Shared platform-independent GPU host orchestration for `warpspec-cuda` and
//! `warpspec-metal`.
//!
//! Both backends share one plain BFS level loop ([`bfs`]), one compact/spill orchestration
//! ([`compact`], [`spill`]), one liveness graph-recording and SCC/lasso engine ([`live`]),
//! one random-walk simulation driver ([`sim`]), one two-pass counterexample tracer
//! ([`trace`]), and the rule for when a plain search keeps a dense bitmap ([`dense`]). Backend-specific kernel compilation, memory layout, and driver APIs stay
//! thin adapters behind the traits here, with generic monomorphization on the hot path so
//! dispatch adds no extra copies or synchronization barriers.

pub mod abi;
pub mod bfs;
pub mod compact;
pub mod dense;
pub mod error;
pub mod live;
pub mod sim;
pub mod spill;
pub mod symmetry;
pub mod trace;

#[cfg(test)]
mod mock;

use std::collections::HashMap;
use std::fmt;

use warpspec_lir::meta::{InitError, ModelMeta, Pruned, PrunedCodes, Stop};

pub use error::{CapacityKind, CapacityLimit, Full, Limit, LiveError, SearchError};

/// Minimal core abstraction over a GPU device and its u64-word buffers.
///
/// Both `warpspec-cuda`'s driver device and `warpspec-metal`'s runtime device (as well as
/// in-memory mock devices in tests) expose this surface.
pub trait GpuDevice {
    type Buffer;
    type Error;

    /// Marketing name of the GPU device, for reports and diagnostics.
    fn name(&self) -> String;

    /// Total or recommended working-set device memory in bytes.
    fn memory_bytes(&self) -> u64;

    /// Allocates a device buffer holding `words` u64 words.
    fn alloc(&self, words: u64) -> Result<Self::Buffer, Self::Error>;

    /// Allocates a device buffer holding `words` u64 words, returning `Ok(None)` when the
    /// device lacks memory for it.
    fn try_alloc(&self, words: u64) -> Result<Option<Self::Buffer>, Self::Error>;

    /// Zeroes every word of `buf`.
    fn zero(&self, buf: &mut Self::Buffer) -> Result<(), Self::Error>;

    /// Copies `data` into `buf` starting at word offset `offset_words`.
    fn upload(
        &self,
        buf: &mut Self::Buffer,
        offset_words: u64,
        data: &[u64],
    ) -> Result<(), Self::Error>;

    /// Copies words from `buf` starting at `offset_words` into `out`.
    fn download(
        &self,
        buf: &Self::Buffer,
        offset_words: u64,
        out: &mut [u64],
    ) -> Result<(), Self::Error>;

    /// Copies the first `words` words from `src` to `dst` on the device.
    fn copy(
        &self,
        dst: &mut Self::Buffer,
        src: &Self::Buffer,
        words: u64,
    ) -> Result<(), Self::Error>;

    /// Waits for all queued work on this device to complete.
    fn synchronize(&self) -> Result<(), Self::Error>;
}

/// A live progress hook: `(depth, generated, distinct, queue)`.
pub type Progress = fn(u64, u64, u64, u64);

/// What a finished breadth-first search counted, as TLC counts it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    pub init: u64,
    /// Every successor Next generated, plus Init's states (TLC's "states generated").
    pub gen_all: u64,
    /// Successors that satisfied the CONSTRAINT.
    pub gen_in: u64,
    pub distinct: u64,
    pub depth: u64,
    pub widest: u64,
}

impl Totals {
    /// Converts GPU counters and the model's initial multiplicity to a runner record
    pub fn wire(&self, init_generated: u64, seconds: f64) -> warpspec_abi::wire::RunnerTotals {
        let elapsed = seconds.max(1e-9);
        warpspec_abi::wire::RunnerTotals {
            init: self.init,
            init_generated,
            distinct: self.distinct,
            generated_all: self.gen_all,
            generated_in_model: Some(self.gen_in),
            depth: self.depth,
            widest_level: Some(self.widest),
            seconds,
            distinct_per_s: Some(self.distinct as f64 / elapsed),
            generated_per_s: Some(self.gen_all as f64 / elapsed),
            queue: None,
            dfid: None,
        }
    }
}

impl From<InitError> for SearchError {
    fn from(error: InitError) -> Self {
        Self::Load(error.to_string())
    }
}

/// Why a model's metadata cannot support a verdict search, simulation, trace, or liveness pass
#[derive(Debug, PartialEq, Eq)]
pub enum ChecksRefusal {
    /// The initial-state evidence in the metadata is malformed or incomplete
    Init(InitError),
    /// The kernels skip checks TLC makes on states pruned by `CONSTRAINT` or `ACTION_CONSTRAINT`
    SkippedPruned,
    /// Lowering omitted an `INVARIANT` or `PROPERTY` TLC checks
    DroppedChecks,
}

impl fmt::Display for ChecksRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Init(error) => write!(f, "{error}"),
            Self::SkippedPruned => f.write_str(
                "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec",
            ),
            Self::DroppedChecks => f.write_str(
                "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it",
            ),
        }
    }
}

impl std::error::Error for ChecksRefusal {}

impl From<ChecksRefusal> for SearchError {
    fn from(error: ChecksRefusal) -> Self {
        Self::Load(error.to_string())
    }
}

/// Validates that `meta` kept every check TLC makes and returns any pruned-state check codes.
/// Every GPU search, compiler agreement check, simulation, tracer, and liveness pass calls
/// this (directly or via [`checks_pruned`]) before running or emitting kernels
pub fn check_model_checks(meta: &ModelMeta) -> Result<Option<&PrunedCodes>, ChecksRefusal> {
    meta.init_evidence().map_err(ChecksRefusal::Init)?;
    let pruned = match &meta.pruned {
        Pruned::None => None,
        Pruned::Skipped => return Err(ChecksRefusal::SkippedPruned),
        Pruned::Checked(codes) => Some(codes),
    };
    if meta.dropped_checks {
        return Err(ChecksRefusal::DroppedChecks);
    }
    Ok(pruned)
}

/// Refuses models lowered without a check TLC makes: those on CONSTRAINT- or
/// ACTION_CONSTRAINT-pruned states, or an INVARIANT or PROPERTY a probe's lowering left out.
/// Every search, simulation and liveness pass reports what its checks find, so each calls it
/// before it runs a kernel
pub fn checks_pruned(meta: &ModelMeta) -> Result<(), SearchError> {
    check_model_checks(meta)?;
    Ok(())
}

/// What Init's pruned states fail, which no kernel sees: TLC checks them with Init's kept
/// states, so a failure stops the search after level 0 as a kept initial state's would.
pub fn init_pruned_stop(meta: &ModelMeta) -> Result<Stop, InitError> {
    Ok(meta.init_evidence()?.pruned_stop())
}

/// The seed level's error bits and stats[4] key for what Init's pruned states fail.
pub fn init_pruned_stats(meta: &ModelMeta) -> Result<[u64; 2], InitError> {
    let s = init_pruned_stop(meta)?;
    Ok(if s.err != 0 {
        [s.err, u64::from(abi::inv_key(s.inv))]
    } else {
        [0, 0]
    })
}

/// Resolves a seed-level stop to the first failing initial state in Init's order (`init_at`),
/// keeping any non-spec capacity bits intact.
pub fn resolve_init_stop<E: From<InitError>>(
    meta: &ModelMeta,
    stop: Stop,
    eval_init: impl FnOnce(&[u64]) -> Result<(Vec<u64>, Vec<u32>), E>,
) -> Result<Stop, E> {
    if stop.err & (abi::ERR_INVARIANT | abi::ERR_ENCODING) == 0 {
        return Ok(stop);
    }
    let (fps, codes) = eval_init(&meta.init)?;
    if let Some(first) = meta.first_init_failure(&codes, &fps)? {
        let other = stop.err & !(abi::ERR_INVARIANT | abi::ERR_ENCODING);
        return Ok(Stop {
            err: other | first.stop.err,
            inv: first.stop.inv,
            init: first.stop.init,
        });
    }
    Ok(stop)
}

/// SplitMix64's output mixing function, shared with GPU simulation kernels (`ws_mix`).
pub fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Distinct initial states in Init's order, and for each kept initial state its deduplicated
/// id in `0..distinct.len()`.
pub fn distinct_init(meta: &ModelMeta) -> (Vec<&[u64]>, Vec<usize>) {
    let w = meta.words.max(1);
    let mut seen: HashMap<&[u64], usize> = HashMap::new();
    let mut distinct = Vec::new();
    let mut ids = Vec::with_capacity(meta.init_states());
    for s in meta.init.chunks(w) {
        let id = *seen.entry(s).or_insert_with(|| {
            let id = distinct.len();
            distinct.push(s);
            id
        });
        ids.push(id);
    }
    (distinct, ids)
}
