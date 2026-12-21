//! Random-walk simulation on Apple silicon (`--simulate`): thin Metal `SimDevice` adapter
//! delegating the chunk loop, adaptive synchronization, and walk reduction to
//! `warpspec-gpu::sim`.

use std::num::NonZeroUsize;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use warpspec_gpu::abi::WALK_RUNNING;
use warpspec_gpu::mix;
use warpspec_gpu::sim::{
    SEG, SimDevice, SimOptions, StepResult, Walk as SharedWalk, next_per_sync, run as run_sim,
    walkable,
};
use warpspec_lir::meta::ViewMode;

pub use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
pub use warpspec_gpu::sim::{CHUNK, Failed, Totals};

use crate::Model;
use crate::bfs::bytes_of;
use crate::runtime::{ArchiveUse, Arg, Batch, Buffer, Gpu, Kernel};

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
    /// Threads per threadgroup
    pub group: NonZeroUsize,
}

/// A finished run
#[derive(Clone, Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub failed: Option<Failed>,
    pub device: String,
    /// The walks, from the first dispatch to the last chunk's sums
    pub seconds: f64,
    /// GPU time over every command buffer
    pub gpu_s: f64,
    pub chunks: u64,
    pub command_buffers: u64,
}

/// msl/sim.metal's `SimArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct SimArgs {
    seed_mix: u64,
    base: u64,
    n: u64,
    depth: u64,
    n_init: u64,
    seg: u32,
    deadlock: u32,
    slot: u32,
    pad: u32,
}

/// msl/sim.metal's `Walk`
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Walk {
    pub rng: u64,
    pub generated: u64,
    pub steps: u64,
    pub status: u32,
    pub err: u32,
    pub code: u32,
    pub pad: u32,
}

impl From<Walk> for SharedWalk {
    fn from(w: Walk) -> Self {
        Self {
            rng: w.rng,
            generated: w.generated,
            steps: w.steps,
            status: w.status,
            err: w.err,
            code: w.code,
        }
    }
}

/// A lowered model's simulation kernels, compiled, with Init's states on the GPU
pub struct Simulator {
    gpu: Gpu,
    start: Kernel,
    walk: Kernel,
    replay: Kernel,
    init_codes: Kernel,
    init: Buffer,
    n_init: u64,
    words: usize,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// How the model's pipeline cache served the kernels
    pub archive: ArchiveUse,
}

struct MetalSim<'s> {
    sim: &'s Simulator,
    group: NonZeroUsize,
}

struct MetalSimState {
    cur: Buffer,
    walks: Buffer,
    stop: Buffer,
    alive: Buffer,
    pending: Option<Batch>,
    args: SimArgs,
}

impl SimDevice for MetalSim<'_> {
    type RunState = MetalSimState;
    type Error = eyre::Report;

    fn device_name(&self) -> String {
        self.sim.gpu.name()
    }

    fn n_init(&self) -> u64 {
        self.sim.n_init
    }

    fn max_chunk(&self) -> u64 {
        u64::from(u32::MAX)
    }

    fn stopped_error(msg: String) -> eyre::Report {
        eyre!("{msg}")
    }

    fn alloc_run(&self, chunk: u64, max_per_sync: u32) -> Result<MetalSimState> {
        let w = self.sim.words;
        Ok(MetalSimState {
            cur: self
                .sim
                .gpu
                .buffer(crate::bfs::state_bytes(chunk, w)?, "the walks' states")?,
            walks: self
                .sim
                .gpu
                .buffer(usize::try_from(chunk)? * size_of::<Walk>(), "the walks")?,
            stop: self.sim.gpu.buffer(4, "the lowest failing walk")?,
            alive: self
                .sim
                .gpu
                .buffer(max_per_sync as usize * 4, "running walks")?,
            pending: None,
            args: SimArgs {
                seed_mix: 0,
                base: 0,
                n: 0,
                depth: 0,
                n_init: self.sim.n_init,
                seg: SEG,
                deadlock: 0,
                slot: 0,
                pad: 0,
            },
        })
    }

    fn start_chunk(
        &self,
        state: &mut MetalSimState,
        seed_mix: u64,
        base: u64,
        n: u64,
        depth: u64,
        seg: u32,
        deadlock: bool,
    ) -> Result<()> {
        state.args = SimArgs {
            seed_mix,
            base,
            n,
            depth,
            n_init: self.sim.n_init,
            seg,
            deadlock: u32::from(deadlock),
            slot: 0,
            pad: 0,
        };
        // SAFETY: nothing is queued
        unsafe { state.stop.slice_mut::<u32>(1)[0] = u32::MAX };
        let mut b = self.sim.gpu.batch()?;
        b.dispatch(
            &self.sim.start,
            &[
                Arg::Buf(&self.sim.init),
                Arg::Buf(&state.cur),
                Arg::Buf(&state.walks),
                Arg::Bytes(bytes_of(&state.args)),
            ],
            n,
            self.group,
        );
        // Fuse `ws_sim_start` into the first `ws_sim_walk` command buffer.
        state.pending = Some(b);
        Ok(())
    }

    fn step_chunk(
        &self,
        state: &mut MetalSimState,
        n: u64,
        _depth: u64,
        _seg: u32,
        _deadlock: bool,
        count: u32,
    ) -> Result<StepResult> {
        // SAFETY: nothing is queued except `pending`, which has not touched `alive` yet
        unsafe { state.alive.slice_mut::<u32>(count as usize).fill(0) };
        let mut b = match state.pending.take() {
            Some(b) => b,
            None => self.sim.gpu.batch()?,
        };
        for slot in 0..count {
            let a = SimArgs { slot, ..state.args };
            b.dispatch(
                &self.sim.walk,
                &[
                    Arg::Buf(&state.cur),
                    Arg::Buf(&state.walks),
                    Arg::Buf(&state.stop),
                    Arg::Buf(&state.alive),
                    Arg::Bytes(bytes_of(&a)),
                ],
                n,
                self.group,
            );
        }
        let done = b.finish()?;
        // SAFETY: the command buffer finished
        let left = unsafe { state.alive.slice::<u32>(count as usize)[count as usize - 1] };
        Ok(StepResult {
            alive: u64::from(left),
            timing_s: done.gpu_s,
            gpu_s: done.gpu_s,
        })
    }

    fn finish_chunk(
        &self,
        state: &MetalSimState,
        base: u64,
        n: u64,
        totals: &mut Totals,
    ) -> Result<Option<Failed>> {
        // SAFETY: nothing is queued; reduce directly over unified memory without copying.
        let (rows, low) = unsafe {
            (
                state.walks.slice::<Walk>(n as usize),
                state.stop.slice::<u32>(1)[0],
            )
        };
        let low_opt = (low != u32::MAX).then_some(u64::from(low));
        warpspec_gpu::sim::reduce_chunk_rows(
            base,
            n,
            low_opt,
            |i| SharedWalk::from(rows[i]),
            totals,
            |m| eyre!("{m}"),
        )
    }
}

impl Simulator {
    /// Compiles `model` with the simulation kernels
    pub fn new(model: &Model) -> Result<Self> {
        let meta = model.meta();
        warpspec_gpu::checks_pruned(meta).map_err(|e| eyre!("{e}"))?;
        meta.refuse_under_view(ViewMode::Simulate)
            .map_err(|why| eyre!(why))?;
        let gpu = Gpu::new()?;
        let t = Instant::now();
        let lib = gpu.compile_cached(&model.sim_source(), model.pipeline_cache())?;
        let start = gpu.kernel(&lib, "ws_sim_start")?;
        let walk = gpu.kernel(&lib, "ws_sim_walk")?;
        let replay = gpu.kernel(&lib, "ws_sim_replay")?;
        let init_codes = gpu.kernel(&lib, "ws_sim_init")?;
        let archive = lib.finish();
        let compile_s = t.elapsed().as_secs_f64();
        let init = gpu.buffer(meta.init.len() * 8, "Init's states")?;
        // SAFETY: a new buffer no command uses yet, as long as Init's words
        unsafe {
            init.slice_mut::<u64>(meta.init.len())
                .copy_from_slice(&meta.init)
        };
        Ok(Self {
            gpu,
            start,
            walk,
            replay,
            init_codes,
            init,
            n_init: model.init_states() as u64,
            words: meta.words,
            compile_s,
            archive,
        })
    }

    /// The GPU's name
    pub fn device(&self) -> String {
        self.gpu.name()
    }

    fn args(&self, o: &Options, base: u64, n: u64) -> SimArgs {
        SimArgs {
            seed_mix: mix(o.seed),
            base,
            n,
            depth: o.depth,
            n_init: self.n_init,
            seg: SEG,
            deadlock: u32::from(o.deadlock),
            slot: 0,
            pad: 0,
        }
    }

    /// The invariant code of each of Init's states
    pub fn init_codes(&self) -> Result<Vec<u32>> {
        let n = usize::try_from(self.n_init)?;
        let codes = self.gpu.buffer(n * 4, "Init's invariant codes")?;
        let args = SimArgs {
            seed_mix: 0,
            base: 0,
            n: 0,
            depth: 0,
            n_init: self.n_init,
            seg: 0,
            deadlock: 0,
            slot: 0,
            pad: 0,
        };
        if n > 0 {
            let mut b = self.gpu.batch()?;
            b.dispatch(
                &self.init_codes,
                &[
                    Arg::Buf(&self.init),
                    Arg::Buf(&codes),
                    Arg::Bytes(bytes_of(&args)),
                ],
                self.n_init,
                self.init_codes.max_threads().min(crate::DEFAULT_GROUP),
            );
            b.finish()?;
        }
        // SAFETY: the dispatch finished
        Ok(unsafe { codes.slice::<u32>(n) }.to_vec())
    }

    /// Walks the behaviors `o` asks for: the totals of every behavior before the first that
    /// failed, and that failure
    pub fn run(&self, o: &Options) -> Result<Outcome> {
        let group = o
            .group
            .min(self.start.max_threads())
            .min(self.walk.max_threads());
        let adapter = MetalSim { sim: self, group };
        let sim_opts = SimOptions {
            traces: o.traces,
            depth: o.depth,
            seed: o.seed,
            deadlock: o.deadlock,
            chunk: o.chunk,
        };
        let out = run_sim(&adapter, &sim_opts, 0.0)?;
        Ok(Outcome {
            totals: out.totals,
            failed: out.failed,
            device: out.device,
            seconds: out.seconds,
            gpu_s: out.gpu_s,
            chunks: out.chunks,
            command_buffers: out.command_buffers,
        })
    }

    /// Walks behavior `id` alone for at most `depth` steps: its states from the initial one to
    /// the last it reached, and how it ended. The walk advances `SEG` steps a dispatch so a
    /// deep one never holds a command buffer long enough for macOS to stop it
    pub fn replay(&self, o: &Options, id: u64, depth: u64) -> Result<(Vec<Vec<u64>>, Walk)> {
        walkable(self.n_init, |m| eyre!("{m}"))?;
        let w = self.words;
        let max = depth
            .checked_add(1)
            .ok_or_else(|| eyre!("a replay of {depth} steps"))?;
        let path = self
            .gpu
            .buffer(crate::bfs::state_bytes(max, w)?, "the replayed path")?;
        let cur = self
            .gpu
            .buffer(crate::bfs::state_bytes(1, w)?, "the replayed state")?;
        let rec = self.gpu.buffer(size_of::<Walk>(), "the replayed walk")?;
        let args = SimArgs {
            depth,
            ..self.args(o, id, 1)
        };
        let need = depth.div_ceil(u64::from(SEG));
        let mut b = self.gpu.batch()?;
        b.dispatch(
            &self.start,
            &[
                Arg::Buf(&self.init),
                Arg::Buf(&cur),
                Arg::Buf(&rec),
                Arg::Bytes(bytes_of(&args)),
            ],
            1,
            NonZeroUsize::MIN,
        );
        let mut pending = Some(b);
        let mut per_cb: u32 = 4;
        let mut sent = 0u64;
        let walk = loop {
            let count = u64::from(per_cb).min(need - sent).max(1) as u32;
            let mut b = match pending.take() {
                Some(b) => b,
                None => self.gpu.batch()?,
            };
            for _ in 0..count {
                b.dispatch(
                    &self.replay,
                    &[
                        Arg::Buf(&cur),
                        Arg::Buf(&path),
                        Arg::Buf(&rec),
                        Arg::Bytes(bytes_of(&args)),
                    ],
                    1,
                    NonZeroUsize::MIN,
                );
            }
            let done = b.finish()?;
            sent += u64::from(count);
            // SAFETY: the command buffer finished
            let walk = unsafe { rec.slice::<Walk>(1)[0] };
            if walk.status != WALK_RUNNING {
                break walk;
            }
            if sent >= need {
                bail!("the replayed walk did not end");
            }
            per_cb = next_per_sync(done.gpu_s, count);
        };
        let states = (walk.steps + 1) as usize;
        // SAFETY: the dispatches finished, and wrote the states the walk reached
        let words = unsafe { path.slice::<u64>(states * w) };
        Ok((words.chunks(w).map(<[u64]>::to_vec).collect(), walk))
    }
}
