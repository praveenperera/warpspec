//! Random-walk simulation on the GPU (`--simulate`): the host side of cu/sim.cuh, as
//! metal/src/sim.rs is of msl/sim.metal
//!
//! Behaviors run a chunk at a time, one thread each, in order of their number. A chunk's walks
//! advance a few steps a launch, many launches between synchronizations, until none is left
//! running; the host then sums the chunk's walks. A chunk where a behavior failed is the last:
//! its lowest failing behavior is the run's, and the counts are those of every behavior below
//! it and of the failing one's own steps, as host/src/simulate.rs counts them, so a seed gives
//! the same verdict and counts on the CPU and on CUDA. The CPU runner walks the failing
//! behavior again alone (`--replay`) for its counterexample

use std::time::Instant;

use crate::compile::Kernels;
use crate::driver::{Arg, Buffer, Device, Driver, Function, Image};
use crate::search::{R, SearchError};
use crate::{Model, Program};
use warpspec_lir::meta::ViewMode;

/// The error bits a walk fails with, the search's codes
pub use crate::search::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};

/// Behaviors one chunk walks at once by default: far more threads than the GPU runs at once,
/// so it stays busy while some walks end early
pub const CHUNK: u64 = 1 << 18;
/// Steps a walk takes a launch
const SEG: u64 = 32;
/// The time the launches between two synchronizations aim for, so a finished chunk is noticed
/// soon
const TARGET_S: f64 = 0.1;
/// The most launches between two synchronizations
const MAX_PER_SYNC: u64 = 1024;
/// Threads a block
const BLOCK: u32 = 256;
/// Words of cu/sim.cuh's `WsWalk`
const WALK_WORDS: usize = 5;

/// cu/sim.cuh's walk states
const RUNNING: u32 = 0;
const DONE: u32 = 1;
const FAILED: u32 = 2;

/// What to walk
#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub traces: u64,
    /// The most steps a behavior takes after its initial state
    pub depth: u64,
    pub seed: u64,
    /// Whether a state with no successor the CONSTRAINT keeps fails the behavior
    pub deadlock: bool,
    /// Behaviors walked at once
    pub chunk: u64,
}

/// The totals of the behaviors a run counts
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    /// Behaviors walked to their end
    pub completed: u64,
    /// Steps of the completed behaviors
    pub steps: u64,
    /// Successors Next generated, over the completed behaviors and the failing one
    pub generated: u64,
    /// The most steps a completed behavior took
    pub max_depth: u64,
}

/// The behavior that stopped the run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed {
    /// Its number
    pub id: u64,
    /// The steps it took before the state whose expansion failed
    pub steps: u64,
    /// Its error bits
    pub err: u64,
    /// The lowest invariant code a successor of that state failed with, or 0
    pub code: u32,
}

/// A finished run
#[derive(Clone, Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub failed: Option<Failed>,
    pub device: String,
    /// Loading the kernels and allocating
    pub setup_s: f64,
    /// The walks, from the first launch to the last chunk's sums
    pub seconds: f64,
    pub chunks: u64,
}

/// cu/sim.cuh's `WsWalk`, from its five words
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Walk {
    pub rng: u64,
    pub generated: u64,
    pub steps: u64,
    pub status: u32,
    pub err: u32,
    pub code: u32,
}

impl Walk {
    fn of(w: &[u64]) -> Self {
        Self {
            rng: w[0],
            generated: w[1],
            steps: w[2],
            status: w[3] as u32,
            err: (w[3] >> 32) as u32,
            code: w[4] as u32,
        }
    }
}

/// SplitMix64's output function, as cu/sim.cuh's `ws_mix`
fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn grid(n: u64) -> u32 {
    n.div_ceil(u64::from(BLOCK)).clamp(1, u64::from(u32::MAX)) as u32
}

/// A model's simulation kernels loaded on CUDA device 0, with Init's states on the device
pub struct Simulator {
    dev: Device,
    start: Function,
    walk: Function,
    replay: Function,
    init_codes: Function,
    init: Buffer,
    n_init: u64,
    words: usize,
    /// Loading the kernels and Init's states
    pub setup_s: f64,
}

impl Simulator {
    /// Loads `kernels`, which must be the simulation's ([`Program::Simulate`]), on CUDA
    /// device `device`
    pub fn open(kernels: &Kernels, device: usize) -> R<Self> {
        if kernels.program() != Program::Simulate {
            return Err(SearchError::Load(
                "the simulation needs the simulation kernels, not the search's".into(),
            ));
        }
        let t = Instant::now();
        let model: &Model = kernels.model();
        model
            .meta
            .refuse_under_view(ViewMode::Simulate)
            .map_err(|why| SearchError::Stopped(why.into()))?;
        let drv = Driver::load().map_err(|e| SearchError::Device(e.to_string()))?;
        let dev = drv
            .device(device)
            .map_err(|e| SearchError::Device(e.to_string()))?;
        let image = match (kernels.cubin(), kernels.ptx()) {
            (Some(c), _) => Image::cubin(c),
            (None, Some(p)) => Image::ptx(p),
            (None, None) => return Err(SearchError::Load("no kernels to load".into())),
        }
        .map_err(|e| SearchError::Load(e.to_string()))?;
        let module = dev
            .load_module(image)
            .map_err(|e| SearchError::Load(e.to_string()))?;
        let f = |name: &str| {
            module
                .function(name)
                .map_err(|e| SearchError::Load(e.to_string()))
        };
        let (start, walk, replay, init_codes) = (
            f("ws_sim_start")?,
            f("ws_sim_walk")?,
            f("ws_sim_replay")?,
            f("ws_sim_init")?,
        );
        let mut init = dev.alloc(model.meta.init.len().max(1))?;
        init.upload(&model.meta.init)?;
        Ok(Self {
            dev,
            start,
            walk,
            replay,
            init_codes,
            init,
            n_init: model.meta.init_states() as u64,
            words: model.meta.words,
            setup_s: t.elapsed().as_secs_f64(),
        })
    }

    /// The GPU's name
    pub fn device(&self) -> &str {
        self.dev.name()
    }

    /// The invariant code of each of Init's states
    pub fn init_codes(&self) -> R<Vec<u32>> {
        let n = self.n_init;
        let codes = self.dev.alloc(n.max(1) as usize)?;
        if n > 0 {
            // SAFETY: the arguments follow ws_sim_init's parameters, all 8 bytes; `init` holds
            // Init's `n` states and `codes` a word for each
            unsafe {
                self.dev.launch(
                    &self.init_codes,
                    grid(n),
                    BLOCK,
                    &[Arg::Buf(&self.init), Arg::U64(n), Arg::Buf(&codes)],
                )
            }?;
            self.dev.synchronize()?;
        }
        Ok(codes
            .download_prefix(n as usize)?
            .into_iter()
            .map(|c| c as u32)
            .collect())
    }

    /// Walks the behaviors `o` asks for: the totals of every behavior before the first that
    /// failed, and that failure
    pub fn run(&self, o: &Options) -> R<Outcome> {
        walkable(self.n_init)?;
        let t_setup = Instant::now();
        let chunk = o.chunk.clamp(1, 1 << 32).min(o.traces);
        let w = self.words;
        let too_big = || {
            SearchError::Capacity(format!(
                "{chunk} walks of {w}-word states do not fit in memory"
            ))
        };
        let n_words = usize::try_from(chunk).map_err(|_| too_big())?;
        let cur = self
            .dev
            .alloc(n_words.checked_mul(w).ok_or_else(too_big)?)?;
        let walks = self
            .dev
            .alloc(n_words.checked_mul(WALK_WORDS).ok_or_else(too_big)?)?;
        let mut stop = self.dev.alloc(1)?;
        let mut alive = self.dev.alloc(MAX_PER_SYNC as usize)?;
        let need = o.depth.div_ceil(SEG);
        let seed_mix = mix(o.seed);
        let setup_s = self.setup_s + t_setup.elapsed().as_secs_f64();

        let t0 = Instant::now();
        let mut out = Outcome {
            totals: Totals::default(),
            failed: None,
            device: self.dev.name().to_string(),
            setup_s,
            seconds: 0.0,
            chunks: 0,
        };
        let mut per_sync = 4u64;
        let mut base = 0u64;
        while base < o.traces && out.failed.is_none() {
            let n = chunk.min(o.traces - base);
            stop.upload(&[u64::MAX])?;
            // SAFETY: the arguments follow ws_sim_start's parameters, all 8 bytes; `init`
            // holds Init's states, `cur` and `walks` room for `n <= chunk` walks
            unsafe {
                self.dev.launch(
                    &self.start,
                    grid(n),
                    BLOCK,
                    &[
                        Arg::Buf(&self.init),
                        Arg::U64(self.n_init),
                        Arg::U64(seed_mix),
                        Arg::U64(base),
                        Arg::U64(n),
                        Arg::Buf(&cur),
                        Arg::Buf(&walks),
                    ],
                )
            }?;
            let mut sent = 0u64;
            loop {
                let count = per_sync.min(need - sent).max(1);
                alive.zero()?;
                let t = Instant::now();
                for slot in 0..count {
                    // SAFETY: the arguments follow ws_sim_walk's parameters, all 8 bytes;
                    // `cur` and `walks` hold the chunk's `n` walks, `stop` a word and
                    // `alive` MAX_PER_SYNC > slot words
                    unsafe {
                        self.dev.launch(
                            &self.walk,
                            grid(n),
                            BLOCK,
                            &[
                                Arg::Buf(&cur),
                                Arg::Buf(&walks),
                                Arg::U64(n),
                                Arg::U64(o.depth),
                                Arg::U64(SEG),
                                Arg::U64(u64::from(o.deadlock)),
                                Arg::Buf(&stop),
                                Arg::Buf(&alive),
                                Arg::U64(slot),
                            ],
                        )
                    }?;
                }
                self.dev.synchronize()?;
                let took = t.elapsed().as_secs_f64();
                sent += count;
                let mut left = [0u64];
                alive.download_at(count as usize - 1, &mut left)?;
                if left[0] == 0 {
                    break;
                }
                if sent >= need {
                    return Err(SearchError::Stopped(format!(
                        "{} walks still running after {} steps",
                        left[0], o.depth
                    )));
                }
                per_sync =
                    ((TARGET_S / (took / count as f64).max(1e-6)) as u64).clamp(1, MAX_PER_SYNC);
            }
            out.chunks += 1;
            let rows = walks.download_prefix(n as usize * WALK_WORDS)?;
            let mut low = [0u64];
            stop.download(&mut low)?;
            let counted = if low[0] == u64::MAX { n } else { low[0] };
            for (i, r) in rows
                .chunks(WALK_WORDS)
                .take(counted as usize)
                .map(Walk::of)
                .enumerate()
            {
                if r.status != DONE {
                    return Err(SearchError::Stopped(format!(
                        "behavior {} below the lowest failing one ended as {}, not done",
                        base + i as u64,
                        r.status
                    )));
                }
                out.totals.completed += 1;
                out.totals.steps += r.steps;
                out.totals.generated += r.generated;
                out.totals.max_depth = out.totals.max_depth.max(r.steps);
            }
            if low[0] != u64::MAX {
                let at = low[0] as usize * WALK_WORDS;
                let r = Walk::of(&rows[at..at + WALK_WORDS]);
                if r.status != FAILED {
                    return Err(SearchError::Stopped(format!(
                        "the lowest failing walk ended as {}",
                        r.status
                    )));
                }
                out.totals.generated += r.generated;
                out.failed = Some(Failed {
                    id: base + low[0],
                    steps: r.steps,
                    err: u64::from(r.err),
                    code: r.code,
                });
            }
            base += n;
        }
        out.seconds = t0.elapsed().as_secs_f64();
        Ok(out)
    }

    /// Walks behavior `id` alone for at most `depth` steps: its states from the initial one to
    /// the last it reached, and how it ended
    pub fn replay(&self, o: &Options, id: u64, depth: u64) -> R<(Vec<Vec<u64>>, Walk)> {
        // ws_sim_begin draws an index below n_init and reads Init there
        walkable(self.n_init)?;
        let w = self.words;
        let max = depth
            .checked_add(1)
            .and_then(|m| usize::try_from(m).ok())
            .and_then(|m| m.checked_mul(w))
            .ok_or_else(|| SearchError::Capacity(format!("a replay of {depth} steps")))?;
        let path = self.dev.alloc(max)?;
        let rec = self.dev.alloc(WALK_WORDS)?;
        // SAFETY: the arguments follow ws_sim_replay's parameters, all 8 bytes; `path` holds
        // the `depth + 1` states the walk can reach, `rec` one walk
        unsafe {
            self.dev.launch(
                &self.replay,
                1,
                1,
                &[
                    Arg::Buf(&self.init),
                    Arg::U64(self.n_init),
                    Arg::U64(mix(o.seed)),
                    Arg::U64(id),
                    Arg::U64(depth),
                    Arg::U64(u64::from(o.deadlock)),
                    Arg::Buf(&path),
                    Arg::Buf(&rec),
                ],
            )
        }?;
        self.dev.synchronize()?;
        let walk = Walk::of(&rec.download_prefix(WALK_WORDS)?);
        if walk.status == RUNNING {
            return Err(SearchError::Stopped("the replayed walk did not end".into()));
        }
        let words = path.download_prefix((walk.steps as usize + 1) * w)?;
        Ok((words.chunks(w).map(<[u64]>::to_vec).collect(), walk))
    }
}

/// Refuses a walk from no initial state, which the kernels cannot start: they draw one of
/// Init's `n_init` states
fn walkable(n_init: u64) -> R<()> {
    if n_init == 0 {
        return Err(SearchError::Stopped("no initial state to walk from".into()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_initial_state_stops_a_walk() {
        assert!(matches!(walkable(0), Err(SearchError::Stopped(m)) if m.contains("no initial")));
        assert!(walkable(1).is_ok());
    }
}
