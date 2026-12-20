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

use warpspec_lir::gpu::{IntegerLimit, check_safety_limits};
pub use warpspec_lir::meta::{ChecksRefusal, check_model_checks};
use warpspec_lir::meta::{InitError, ModelMeta, Stop};

pub use error::{CapacityKind, CapacityLimit, Full, Inconsistency, Limit, LiveError, SearchError};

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
        Self::Init(error)
    }
}

impl From<ChecksRefusal> for SearchError {
    fn from(error: ChecksRefusal) -> Self {
        Self::Checks(error)
    }
}

/// Refuses models lowered without a check TLC makes: those on CONSTRAINT- or
/// ACTION_CONSTRAINT-pruned states, or an INVARIANT or PROPERTY a probe's lowering left out.
/// Every search, simulation and liveness pass reports what its checks find, so each calls it
/// before it runs a kernel
pub fn checks_pruned(meta: &ModelMeta) -> Result<(), SearchError> {
    check_model_checks(meta)?;
    Ok(())
}

// the liveness recorder has its own admission. A safety search cannot discharge
// a temporal obligation, even when its atom functions happen to be present
fn search_checks(meta: &ModelMeta) -> Result<(), SearchError> {
    checks_pruned(meta)?;
    check_safety_limits(meta, IntegerLimit::Bits128).map_err(|b| SearchError::Load(b.to_string()))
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

/// A capacity stop is final. Only a complete level can request ordered replay
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelStop {
    /// Incomplete level, with no model verdict
    Capacity(CapacityKind),
    /// The first failure still needs ordering by the trace walk
    Replay(Stop),
}

impl TryFrom<Stop> for LevelStop {
    type Error = Inconsistency;

    fn try_from(stop: Stop) -> Result<Self, Inconsistency> {
        let unknown = abi::unknown_bits(stop.err);
        if unknown != 0 {
            return Err(Inconsistency::UnknownBits(unknown));
        }
        if stop.err == 0 {
            return Err(Inconsistency::EmptyStop);
        }
        Ok(match abi::capacity(stop.err) {
            Some(kind) => Self::Capacity(kind),
            None => Self::Replay(stop),
        })
    }
}

// retain all diagnostic bits for an unordered level, but never adjudicate a partial seed
fn level_stop<E: From<InitError>>(
    meta: &ModelMeta,
    depth: u64,
    stop: Stop,
    eval_init: impl FnOnce(&[u64]) -> Result<(Vec<u64>, Vec<u32>), E>,
) -> Result<Stop, E> {
    if depth == 0 && matches!(LevelStop::try_from(stop), Ok(LevelStop::Replay(_))) {
        resolve_init_stop(meta, stop, eval_init)
    } else {
        Ok(stop)
    }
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

#[cfg(test)]
mod tests {
    use super::{ChecksRefusal, check_model_checks, mock::base_meta};
    use warpspec_lir::meta::Liveness;

    #[test]
    fn unavailable_liveness_cannot_pass_as_safety_only() {
        let mut meta = base_meta(vec![0], vec![]);
        assert_eq!(check_model_checks(&meta), Ok(None));
        meta.liveness = Some(Liveness::Unsupported("missing atoms".into()));
        assert_eq!(
            check_model_checks(&meta),
            Err(ChecksRefusal::MissingLiveness("missing atoms".into()))
        );
    }
}
