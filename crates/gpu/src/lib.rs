//! Shared platform-independent GPU host orchestration for `warpspec-cuda` and
//! `warpspec-metal`.
//!
//! Both backends share one plain BFS level loop ([`bfs`]), one compact/spill orchestration
//! (`compact`, `spill`), one liveness graph-recording and SCC/lasso engine ([`live`]),
//! one random-walk simulation driver ([`sim`]), one two-pass counterexample tracer
//! ([`trace`]), and the rule for when a plain search keeps a dense bitmap ([`dense`]). Backend-specific kernel compilation, memory layout, and driver APIs stay
//! thin adapters behind the traits here, with generic monomorphization on the hot path so
//! dispatch adds no extra copies or synchronization barriers.

pub mod abi;
pub mod bfs;
#[cfg(all(feature = "spill", any(unix, windows)))]
pub mod compact;
pub mod dense;
pub mod error;
pub mod launch;
pub mod live;
pub mod sim;
#[cfg(all(feature = "spill", any(unix, windows)))]
pub mod spill;
pub mod symmetry;
pub mod trace;

#[cfg(kani)]
mod kani_launch;

#[cfg(all(test, feature = "spill", any(unix, windows)))]
mod mock;

#[cfg(all(test, not(all(feature = "spill", any(unix, windows)))))]
#[path = "test_model.rs"]
mod mock;

#[cfg(test)]
mod machine_tests;

#[cfg(not(all(feature = "spill", any(unix, windows))))]
use eyre as _;

#[cfg(all(test, not(all(feature = "spill", any(unix, windows)))))]
use tempfile as _;

use std::collections::HashMap;

use warpspec_lir::gpu::{IntegerLimit, check_search_limits};
pub use warpspec_lir::meta::{ChecksRefusal, check_model_checks};
use warpspec_lir::meta::{InitError, ModelMeta, Stop};

pub use error::{CapacityKind, CapacityLimit, Full, Inconsistency, Limit, LiveError, SearchError};

/// Monotonic time relative to a caller-defined origin.
pub trait Clock {
    fn now(&self) -> std::time::Duration;

    fn elapsed_since(&self, start: std::time::Duration) -> std::time::Duration {
        self.now().saturating_sub(start)
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub struct SystemClock(std::time::Instant);

#[cfg(not(target_arch = "wasm32"))]
impl SystemClock {
    pub fn from_start(start: std::time::Instant) -> Self {
        Self(start)
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Default for SystemClock {
    fn default() -> Self {
        Self(std::time::Instant::now())
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Clock for SystemClock {
    fn now(&self) -> std::time::Duration {
        self.0.elapsed()
    }
}

/// A clock advanced by the host, with no access to a system timer.
#[derive(Default)]
pub struct ManualClock(std::cell::Cell<std::time::Duration>);

impl ManualClock {
    pub fn advance(&self, by: std::time::Duration) {
        self.0.set(self.now().saturating_add(by));
    }
}

impl Clock for ManualClock {
    fn now(&self) -> std::time::Duration {
        self.0.get()
    }
}

/// Per-buffer device limits in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceLimits {
    pub max_storage_buffer_binding_size: u64,
    pub max_buffer_size: u64,
}

impl DeviceLimits {
    pub const UNBOUNDED: Self = Self {
        max_storage_buffer_binding_size: u64::MAX,
        max_buffer_size: u64::MAX,
    };

    pub const fn storage_bytes(self) -> u64 {
        if self.max_buffer_size < self.max_storage_buffer_binding_size {
            self.max_buffer_size
        } else {
            self.max_storage_buffer_binding_size
        }
    }
}

impl Default for DeviceLimits {
    fn default() -> Self {
        Self::UNBOUNDED
    }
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

// a search can size the liveness pass, but only the recorder can check temporal properties
fn search_checks(meta: &ModelMeta) -> Result<(), SearchError> {
    checks_pruned(meta)?;
    check_search_limits(meta, IntegerLimit::Bits128).map_err(|b| SearchError::Load(b.to_string()))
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
    if replay_seed(depth, stop) {
        resolve_init_stop(meta, stop, eval_init)
    } else {
        Ok(stop)
    }
}

fn replay_seed(depth: u64, stop: Stop) -> bool {
    depth == 0 && matches!(LevelStop::try_from(stop), Ok(LevelStop::Replay(_)))
}

#[cfg(not(target_arch = "wasm32"))]
fn print_level(timing: bfs::LevelTiming) {
    let bfs::LevelTiming { depth, states, ms } = timing;
    eprintln!("level {depth} states {states} ms {ms:.3}");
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
