//! Random-walk simulation on the GPU (`--simulate`): the host side of msl/sim.metal
//!
//! Behaviors run a chunk at a time, one thread each, in order of their number. A chunk's walks
//! advance a few steps a dispatch, many dispatches to a command buffer, until none is left
//! running; the host then sums the chunk's walks. A chunk where a behavior failed is the last:
//! its lowest failing behavior is the run's, and the counts are those of every behavior below
//! it and of the failing one's own steps, as host/src/simulate.rs counts them, so a seed gives
//! the same verdict and counts on the CPU and on Metal
//!
//! A failing behavior's path comes from [`Simulator::replay`], which walks it again alone and
//! keeps its states; [`warpspec_trace::label`] then names each step's action through the trace
//! kernels, so the counterexample needs no rustc

use std::time::Instant;

use eyre::{Result, bail, eyre};

use crate::Model;
use crate::bfs::bytes_of;
use crate::runtime::{ArchiveUse, Arg, Buffer, Gpu, Kernel};
use warpspec_lir::meta::ViewMode;

/// The error bits a walk fails with, the search's codes
pub use crate::bfs::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};

/// Behaviors one chunk walks at once by default: far more threads than the GPU runs at once,
/// so it stays busy while some walks end early
pub const CHUNK: u64 = 1 << 18;
/// Steps a walk takes a dispatch
const SEG: u32 = 32;
/// The GPU time a command buffer aims for, so that none runs long enough for macOS to stop it
/// and a finished chunk is noticed soon
const TARGET_CB_S: f64 = 0.1;
/// The most dispatches a command buffer holds
const MAX_PER_CB: u32 = 1024;

/// msl/sim.metal's walk states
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
    /// Threads per threadgroup
    pub group: usize,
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

/// SplitMix64's output function, as msl/sim.metal's `ws_mix`
fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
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

impl Simulator {
    /// Compiles `model` with the simulation kernels
    pub fn new(model: &Model) -> Result<Self> {
        model
            .meta
            .refuse_under_view(ViewMode::Simulate)
            .map_err(|why| eyre!(why))?;
        let gpu = Gpu::new()?;
        let t = Instant::now();
        let lib = gpu.compile_cached(&model.sim_source(), model.pipeline_cache.as_deref())?;
        let start = gpu.kernel(&lib, "ws_sim_start")?;
        let walk = gpu.kernel(&lib, "ws_sim_walk")?;
        let replay = gpu.kernel(&lib, "ws_sim_replay")?;
        let init_codes = gpu.kernel(&lib, "ws_sim_init")?;
        let archive = lib.finish();
        let compile_s = t.elapsed().as_secs_f64();
        let init = gpu.buffer(model.meta.init.len() * 8, "Init's states")?;
        // SAFETY: a new buffer no command uses yet, as long as Init's words
        unsafe {
            init.slice_mut::<u64>(model.meta.init.len())
                .copy_from_slice(&model.meta.init)
        };
        Ok(Self {
            gpu,
            start,
            walk,
            replay,
            init_codes,
            init,
            n_init: model.init_states() as u64,
            words: model.meta.words,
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
                self.init_codes.max_threads().min(256),
            );
            b.finish()?;
        }
        // SAFETY: the dispatch finished
        Ok(unsafe { codes.slice::<u32>(n) }.to_vec())
    }

    /// Walks the behaviors `o` asks for: the totals of every behavior before the first that
    /// failed, and that failure
    pub fn run(&self, o: &Options) -> Result<Outcome> {
        self.walkable()?;
        let chunk = o.chunk.clamp(1, u64::from(u32::MAX)).min(o.traces);
        let group = o
            .group
            .min(self.start.max_threads())
            .min(self.walk.max_threads())
            .max(1);
        let w = self.words;
        let cur = self
            .gpu
            .buffer(crate::bfs::state_bytes(chunk, w)?, "the walks' states")?;
        let walks = self
            .gpu
            .buffer(usize::try_from(chunk)? * size_of::<Walk>(), "the walks")?;
        let stop = self.gpu.buffer(4, "the lowest failing walk")?;
        // a dispatch counts the walks still running into a word of its own
        let alive = self.gpu.buffer(MAX_PER_CB as usize * 4, "running walks")?;
        // dispatches to take a walk `depth` steps
        let need = o.depth.div_ceil(u64::from(SEG));

        let t0 = Instant::now();
        let mut out = Outcome {
            totals: Totals::default(),
            failed: None,
            device: self.gpu.name(),
            seconds: 0.0,
            gpu_s: 0.0,
            chunks: 0,
            command_buffers: 0,
        };
        let mut per_cb: u32 = 4;
        let mut base = 0u64;
        while base < o.traces && out.failed.is_none() {
            let n = chunk.min(o.traces - base);
            let args = self.args(o, base, n);
            // SAFETY: nothing is queued
            unsafe { stop.slice_mut::<u32>(1)[0] = u32::MAX };
            let mut b = self.gpu.batch()?;
            b.dispatch(
                &self.start,
                &[
                    Arg::Buf(&self.init),
                    Arg::Buf(&cur),
                    Arg::Buf(&walks),
                    Arg::Bytes(bytes_of(&args)),
                ],
                n,
                group,
            );
            // the start goes in the first command buffer of walks
            let mut pending = Some(b);
            let mut sent = 0u64;
            loop {
                let count = u64::from(per_cb).min(need - sent).max(1) as u32;
                // SAFETY: nothing is queued but `b`, which has not touched `alive` yet
                unsafe { alive.slice_mut::<u32>(count as usize).fill(0) };
                let mut b = match pending.take() {
                    Some(b) => b,
                    None => self.gpu.batch()?,
                };
                for slot in 0..count {
                    let a = SimArgs { slot, ..args };
                    b.dispatch(
                        &self.walk,
                        &[
                            Arg::Buf(&cur),
                            Arg::Buf(&walks),
                            Arg::Buf(&stop),
                            Arg::Buf(&alive),
                            Arg::Bytes(bytes_of(&a)),
                        ],
                        n,
                        group,
                    );
                }
                let done = b.finish()?;
                out.gpu_s += done.gpu_s;
                out.command_buffers += 1;
                sent += u64::from(count);
                // SAFETY: the command buffer finished
                let left = unsafe { alive.slice::<u32>(count as usize)[count as usize - 1] };
                if left == 0 {
                    break;
                }
                if sent >= need {
                    bail!("{left} walks still running after {} steps", o.depth);
                }
                per_cb = next_per_cb(done.gpu_s, count);
            }
            out.chunks += 1;
            // SAFETY: nothing is queued
            let (rows, low) = unsafe { (walks.slice::<Walk>(n as usize), stop.slice::<u32>(1)[0]) };
            let counted = if low == u32::MAX { n } else { u64::from(low) };
            for (i, r) in rows[..counted as usize].iter().enumerate() {
                if r.status != DONE {
                    bail!(
                        "behavior {} below the lowest failing one ended as {}, not done",
                        base + i as u64,
                        r.status
                    );
                }
                out.totals.completed += 1;
                out.totals.steps += r.steps;
                out.totals.generated += r.generated;
                out.totals.max_depth = out.totals.max_depth.max(r.steps);
            }
            if low != u32::MAX {
                let r = rows[low as usize];
                if r.status != FAILED {
                    bail!("the lowest failing walk ended as {}", r.status);
                }
                out.totals.generated += r.generated;
                out.failed = Some(Failed {
                    id: base + u64::from(low),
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
    /// the last it reached, and how it ended. The walk advances `SEG` steps a dispatch, as a
    /// chunk's do, so a deep one never holds a command buffer long enough for macOS to stop it
    pub fn replay(&self, o: &Options, id: u64, depth: u64) -> Result<(Vec<Vec<u64>>, Walk)> {
        // ws_sim_begin draws an index below n_init and reads Init there
        self.walkable()?;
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
        // dispatches to take the walk `depth` steps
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
            1,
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
                    1,
                );
            }
            let done = b.finish()?;
            sent += u64::from(count);
            // SAFETY: the command buffer finished
            let walk = unsafe { rec.slice::<Walk>(1)[0] };
            if walk.status != RUNNING {
                break walk;
            }
            if sent >= need {
                bail!("the replayed walk did not end");
            }
            per_cb = next_per_cb(done.gpu_s, count);
        };
        let states = (walk.steps + 1) as usize;
        // SAFETY: the dispatches finished, and wrote the states the walk reached
        let words = unsafe { path.slice::<u64>(states * w) };
        Ok((words.chunks(w).map(<[u64]>::to_vec).collect(), walk))
    }

    /// Refuses a walk from no initial state, which the kernels cannot start: they draw one of
    /// Init's `n_init` states
    fn walkable(&self) -> Result<()> {
        if self.n_init == 0 {
            bail!("no initial state to walk from");
        }
        Ok(())
    }
}

/// As many dispatches as fill a command buffer's target time, at what the last `count` took
fn next_per_cb(gpu_s: f64, count: u32) -> u32 {
    let each = gpu_s / f64::from(count);
    ((TARGET_CB_S / each.max(1e-6)) as u32).clamp(1, MAX_PER_CB)
}
