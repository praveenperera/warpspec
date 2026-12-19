//! Random-walk simulation on NVIDIA GPUs (`--simulate`): thin CUDA adapter delegating the
//! chunk loop, adaptive synchronization, and walk reduction to `warpspec-gpu::sim`.

use std::time::Instant;

use warpspec_gpu::abi::WALK_RUNNING;
use warpspec_gpu::mix;
use warpspec_gpu::sim::{SimDevice, SimOptions, StepResult, run as run_sim, walkable};
use warpspec_lir::meta::ViewMode;

pub use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
pub use warpspec_gpu::sim::{CHUNK, Failed, Totals, Walk};

use crate::compile::Kernels;
use crate::driver::{Arg, Buffer, Device, Driver, Function, Image};
use crate::search::{R, SearchError, drv_err};
use crate::{Model, Program};

/// Threads a block
const BLOCK: u32 = 256;
/// Words of cu/sim.cuh's `WsWalk`
const WALK_WORDS: usize = 5;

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

fn walk_of(w: &[u64]) -> Walk {
    Walk {
        rng: w[0],
        generated: w[1],
        steps: w[2],
        status: w[3] as u32,
        err: (w[3] >> 32) as u32,
        code: w[4] as u32,
    }
}

fn grid(n: u64) -> u32 {
    n.div_ceil(u64::from(BLOCK)).clamp(1, u64::from(u32::MAX)) as u32
}

/// A model's simulation kernels loaded on a CUDA device, with Init's states on the device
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

struct RunBufs {
    cur: Buffer,
    walks: Buffer,
    stop: Buffer,
    alive: Buffer,
}

struct CudaSim<'s>(&'s Simulator);

impl SimDevice for CudaSim<'_> {
    type RunState = RunBufs;
    type Error = SearchError;

    fn device_name(&self) -> String {
        self.0.dev.name().to_string()
    }

    fn n_init(&self) -> u64 {
        self.0.n_init
    }

    fn max_chunk(&self) -> u64 {
        1 << 32
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn alloc_run(&self, chunk: u64, max_per_sync: u32) -> R<RunBufs> {
        let w = self.0.words;
        let too_big = || {
            SearchError::Capacity(format!(
                "{chunk} walks of {w}-word states do not fit in memory"
            ))
        };
        let n_words = usize::try_from(chunk).map_err(|_| too_big())?;
        Ok(RunBufs {
            cur: self
                .0
                .dev
                .alloc(n_words.checked_mul(w).ok_or_else(too_big)?)
                .map_err(drv_err)?,
            walks: self
                .0
                .dev
                .alloc(n_words.checked_mul(WALK_WORDS).ok_or_else(too_big)?)
                .map_err(drv_err)?,
            stop: self.0.dev.alloc(1).map_err(drv_err)?,
            alive: self.0.dev.alloc(max_per_sync as usize).map_err(drv_err)?,
        })
    }

    fn start_chunk(
        &self,
        state: &mut RunBufs,
        seed_mix: u64,
        base: u64,
        n: u64,
        _depth: u64,
        _seg: u32,
        _deadlock: bool,
    ) -> R<()> {
        state.stop.upload(&[u64::MAX]).map_err(drv_err)?;
        // SAFETY: arguments follow ws_sim_start's parameters in cu/sim.cuh
        unsafe {
            self.0.dev.launch(
                &self.0.start,
                grid(n),
                BLOCK,
                &[
                    Arg::Buf(&self.0.init),
                    Arg::U64(self.0.n_init),
                    Arg::U64(seed_mix),
                    Arg::U64(base),
                    Arg::U64(n),
                    Arg::Buf(&state.cur),
                    Arg::Buf(&state.walks),
                ],
            )
        }
        .map_err(drv_err)
    }

    fn step_chunk(
        &self,
        state: &mut RunBufs,
        n: u64,
        depth: u64,
        seg: u32,
        deadlock: bool,
        count: u32,
    ) -> R<StepResult> {
        state.alive.zero().map_err(drv_err)?;
        let t = Instant::now();
        for slot in 0..u64::from(count) {
            // SAFETY: arguments follow ws_sim_walk's parameters in cu/sim.cuh
            unsafe {
                self.0.dev.launch(
                    &self.0.walk,
                    grid(n),
                    BLOCK,
                    &[
                        Arg::Buf(&state.cur),
                        Arg::Buf(&state.walks),
                        Arg::U64(n),
                        Arg::U64(depth),
                        Arg::U64(u64::from(seg)),
                        Arg::U64(u64::from(deadlock)),
                        Arg::Buf(&state.stop),
                        Arg::Buf(&state.alive),
                        Arg::U64(slot),
                    ],
                )
            }
            .map_err(drv_err)?;
        }
        self.0.dev.synchronize().map_err(drv_err)?;
        let took = t.elapsed().as_secs_f64();
        let mut left = [0u64];
        state
            .alive
            .download_at(count as usize - 1, &mut left)
            .map_err(drv_err)?;
        Ok(StepResult {
            alive: left[0],
            timing_s: took,
            gpu_s: 0.0,
        })
    }

    fn finish_chunk(
        &self,
        state: &RunBufs,
        base: u64,
        n: u64,
        totals: &mut Totals,
    ) -> R<Option<Failed>> {
        let mut low = [0u64];
        state.stop.download(&mut low).map_err(drv_err)?;
        let low_opt = (low[0] != u64::MAX).then_some(low[0]);
        let needed = match low_opt {
            Some(idx) if idx < n => idx + 1,
            _ => n,
        };
        let rows = state
            .walks
            .download_prefix(needed as usize * WALK_WORDS)
            .map_err(drv_err)?;
        warpspec_gpu::sim::reduce_chunk_rows(
            base,
            n,
            low_opt,
            |i| walk_of(&rows[i * WALK_WORDS..(i + 1) * WALK_WORDS]),
            totals,
            SearchError::Stopped,
        )
    }
}

impl Simulator {
    /// Loads `kernels`, which must be the simulation's ([`Program::Simulate`]), on CUDA
    /// device `device`.
    pub fn open(kernels: &Kernels, device: usize) -> R<Self> {
        if kernels.program() != Program::Simulate {
            return Err(SearchError::Load(
                "the simulation needs the simulation kernels, not the search's".into(),
            ));
        }
        let t = Instant::now();
        let model: &Model = kernels.model();
        warpspec_gpu::checks_pruned(model.meta())?;
        model
            .meta()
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
        let meta = model.meta();
        let mut init = dev.alloc(meta.init.len().max(1)).map_err(drv_err)?;
        init.upload(&meta.init).map_err(drv_err)?;
        Ok(Self {
            dev,
            start,
            walk,
            replay,
            init_codes,
            init,
            n_init: meta.init_states() as u64,
            words: meta.words,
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
        let codes = self.dev.alloc(n.max(1) as usize).map_err(drv_err)?;
        if n > 0 {
            // SAFETY: arguments follow ws_sim_init's parameters in cu/sim.cuh
            unsafe {
                self.dev.launch(
                    &self.init_codes,
                    grid(n),
                    BLOCK,
                    &[Arg::Buf(&self.init), Arg::U64(n), Arg::Buf(&codes)],
                )
            }
            .map_err(drv_err)?;
            self.dev.synchronize().map_err(drv_err)?;
        }
        Ok(codes
            .download_prefix(n as usize)
            .map_err(drv_err)?
            .into_iter()
            .map(|c| c as u32)
            .collect())
    }

    /// Walks the behaviors `o` asks for: the totals of every behavior before the first that
    /// failed, and that failure.
    pub fn run(&self, o: &Options) -> R<Outcome> {
        let sim_opts = SimOptions {
            traces: o.traces,
            depth: o.depth,
            seed: o.seed,
            deadlock: o.deadlock,
            chunk: o.chunk,
        };
        let out = run_sim(&CudaSim(self), &sim_opts, self.setup_s)?;
        Ok(Outcome {
            totals: out.totals,
            failed: out.failed,
            device: out.device,
            setup_s: out.setup_s,
            seconds: out.seconds,
            chunks: out.chunks,
        })
    }

    /// Walks behavior `id` alone for at most `depth` steps: its states from the initial one to
    /// the last it reached, and how it ended.
    pub fn replay(&self, o: &Options, id: u64, depth: u64) -> R<(Vec<Vec<u64>>, Walk)> {
        walkable(self.n_init, SearchError::Stopped)?;
        let w = self.words;
        let max = depth
            .checked_add(1)
            .and_then(|m| usize::try_from(m).ok())
            .and_then(|m| m.checked_mul(w))
            .ok_or_else(|| SearchError::Capacity(format!("a replay of {depth} steps")))?;
        let path = self.dev.alloc(max).map_err(drv_err)?;
        let rec = self.dev.alloc(WALK_WORDS).map_err(drv_err)?;
        // SAFETY: arguments follow ws_sim_replay's parameters in cu/sim.cuh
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
        }
        .map_err(drv_err)?;
        self.dev.synchronize().map_err(drv_err)?;
        let walk = walk_of(&rec.download_prefix(WALK_WORDS).map_err(drv_err)?);
        if walk.status == WALK_RUNNING {
            return Err(SearchError::Stopped("the replayed walk did not end".into()));
        }
        let words = path
            .download_prefix((walk.steps as usize + 1) * w)
            .map_err(drv_err)?;
        Ok((words.chunks(w).map(<[u64]>::to_vec).collect(), walk))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_initial_state_stops_a_walk() {
        assert!(
            matches!(walkable(0, SearchError::Stopped), Err(SearchError::Stopped(m)) if m.contains("no initial"))
        );
        assert!(walkable(1, SearchError::Stopped).is_ok());
    }

    #[test]
    fn sim_kernels_match_abi_error_bits() {
        for (name, v) in [
            ("WS_SIM_ERR_INVARIANT", ERR_INVARIANT),
            ("WS_SIM_ERR_ENCODING", ERR_ENCODING),
            ("WS_SIM_ERR_DEADLOCK", ERR_DEADLOCK),
        ] {
            assert!(
                crate::SIM_KERNELS.contains(&format!("#define {name} {v}u\n")),
                "{name}"
            );
        }
    }
}
