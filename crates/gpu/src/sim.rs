//! Shared GPU random-walk simulation orchestration (`--simulate`, `--generate`) for CUDA and Metal.
//!
//! Behaviors run a chunk at a time, one thread each, in order of their number. Each chunk
//! advances `SEG` steps per dispatch, adapting launches per synchronization to aim for
//! `TARGET_S`, then sums every walk below the lowest failing behavior so a seed produces the
//! same verdict and counts across CPU, CUDA, and Metal.

use crate::Clock;

use crate::SearchError;
use crate::abi::{WALK_DONE, WALK_FAILED};

pub use warpspec_abi::walk::StepRule;

/// Behaviors one chunk walks at once by default.
pub const CHUNK: u64 = 1 << 18;
/// Steps a walk takes per dispatch.
pub const SEG: u32 = 32;
/// Target seconds between synchronizations so a finished chunk is noticed promptly and no
/// macOS command buffer runs long enough to trip the GPU watchdog.
pub const TARGET_S: f64 = 0.1;
/// Maximum dispatches between two synchronizations.
pub const MAX_PER_SYNC: u32 = 1024;

/// Simulation parameters independent of backend-specific threadgroup tuning.
#[derive(Clone, Copy, Debug)]
pub struct SimOptions {
    /// The first behavior walked, 0 but for a behavior selected by its number.
    pub first: u64,
    /// Behaviors walked, from `first` on.
    pub traces: u64,
    /// Maximum steps a behavior takes after its initial state.
    pub depth: u64,
    pub seed: u64,
    /// Whether a state with no successor kept fails the behavior.
    pub deadlock: bool,
    /// Behaviors walked at once.
    pub chunk: u64,
}

/// Totals of the behaviors a simulation run counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    /// Behaviors walked to their end.
    pub completed: u64,
    /// Steps of the completed behaviors.
    pub steps: u64,
    /// Successors Next generated, over the completed behaviors and the failing one.
    pub generated: u64,
    /// Most steps a completed behavior took.
    pub max_depth: u64,
}

impl Totals {
    /// Counts a walk that ended without a failure, None where a total passes a u64
    fn complete(&mut self, w: &Walk) -> Option<()> {
        self.completed = self.completed.checked_add(1)?;
        self.steps = self.steps.checked_add(w.steps)?;
        self.generated = self.generated.checked_add(w.generated)?;
        self.max_depth = self.max_depth.max(w.steps);
        Some(())
    }
}

/// What stops a run whose totals no longer fit
const COUNT_OVERFLOW: &str = "the walks' totals pass a u64";

/// The behavior that stopped the run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed {
    /// Its behavior index.
    pub id: u64,
    /// Steps taken before the state whose expansion failed.
    pub steps: u64,
    /// Error bits.
    pub err: u64,
    /// Lowest invariant code a successor of that state failed with, or 0.
    pub code: u32,
    /// Successors the behavior counted, those of the failing step included.
    pub generated: u64,
}

/// One walk record returned by the simulation kernels.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Walk {
    pub rng: u64,
    /// The generator `--generate` draws its retries from.
    pub retries: u64,
    pub generated: u64,
    pub steps: u64,
    pub status: u32,
    pub err: u32,
    pub code: u32,
}

/// Result of running a batch of `count` walk segments on the current chunk.
#[derive(Clone, Copy, Debug)]
pub struct StepResult {
    /// Walks still running after the last dispatch in the batch.
    pub alive: u64,
    /// Duration used to adapt the next batch's `per_sync` (GPU time on Metal, wall time on CUDA).
    pub timing_s: f64,
    /// GPU time to accumulate into the outcome (0.0 when untracked).
    pub gpu_s: f64,
}

/// Outcome of [`run`].
#[derive(Clone, Debug)]
pub struct SimOutcome {
    pub totals: Totals,
    pub failed: Option<Failed>,
    pub device: String,
    pub setup_s: f64,
    pub seconds: f64,
    pub gpu_s: f64,
    pub chunks: u64,
    pub command_buffers: u64,
}

/// A model's simulation kernels on a device, as the host settles their walks.
pub trait Walker {
    /// The device's name.
    fn device_name(&self) -> String;

    /// The invariant code of each of Init's states, in Init's order.
    fn init_codes(&mut self) -> Result<Vec<u32>, SearchError>;

    /// Walks the behaviors `o` asks for: the totals of every behavior before the first that
    /// failed, and that failure.
    fn walk(&mut self, o: &SimOptions) -> Result<SimOutcome, SearchError>;

    /// Walks behavior `id` alone for at most `depth` steps: its states from the initial one
    /// to the last it reached, and how it ended.
    fn replay(
        &mut self,
        o: &SimOptions,
        id: u64,
        depth: u64,
    ) -> Result<(Vec<Vec<u64>>, Walk), SearchError>;
}

/// Backend adapter for [`run`].
pub trait SimDevice {
    type RunState;
    type Error;

    fn device_name(&self) -> String;
    fn n_init(&self) -> u64;
    fn max_chunk(&self) -> u64;
    fn stopped_error(msg: String) -> Self::Error;

    /// Allocates buffers for walking up to `chunk` behaviors at once with at most
    /// `max_per_sync` dispatches per synchronization.
    fn alloc_run(&self, chunk: u64, max_per_sync: u32) -> Result<Self::RunState, Self::Error>;

    /// Initializes chunk `base..base + n` (on Metal, may open a command buffer with
    /// `ws_sim_start` to be fused into the first [`Self::step_chunk`]).
    #[allow(clippy::too_many_arguments)]
    fn start_chunk(
        &self,
        state: &mut Self::RunState,
        seed: u64,
        base: u64,
        n: u64,
        depth: u64,
        seg: u32,
        deadlock: bool,
    ) -> Result<(), Self::Error>;

    /// Advances the current chunk by `count` segments of `seg` steps each and synchronizes.
    fn step_chunk(
        &self,
        state: &mut Self::RunState,
        n: u64,
        depth: u64,
        seg: u32,
        deadlock: bool,
        count: u32,
    ) -> Result<StepResult, Self::Error>;

    /// Reduces the chunk's walk results into `totals` and returns the lowest failing walk (if
    /// any) via [`reduce_chunk_rows`], avoiding intermediate copies of the chunk's walk records.
    fn finish_chunk(
        &self,
        state: &Self::RunState,
        base: u64,
        n: u64,
        totals: &mut Totals,
    ) -> Result<Option<Failed>, Self::Error>;
}

/// Shared zero-allocation chunk reducer: verifies and accumulates every walk below `low` (or
/// all `n` walks when `low` is `None`), plus the failing walk at `low`, calling `walk_at(i)`
/// only for indices `0..=low` (or `0..n`).
pub fn reduce_chunk_rows<E>(
    base: u64,
    n: u64,
    low: Option<u64>,
    walk_at: impl Fn(usize) -> Walk,
    totals: &mut Totals,
    stopped_error: impl Fn(String) -> E,
) -> Result<Option<Failed>, E> {
    if let Some(low_idx) = low
        && low_idx >= n
    {
        return Err(stopped_error(format!(
            "the lowest failing walk index {low_idx} is out of range for a chunk of {n} walks"
        )));
    }
    let counted = low.unwrap_or(n);
    for i in 0..counted as usize {
        let r = walk_at(i);
        if r.status != WALK_DONE {
            return Err(stopped_error(format!(
                "behavior {} below the lowest failing one ended as {}, not done",
                base + i as u64,
                r.status
            )));
        }
        totals
            .complete(&r)
            .ok_or_else(|| stopped_error(COUNT_OVERFLOW.into()))?;
    }
    if let Some(low_idx) = low {
        let r = walk_at(low_idx as usize);
        if r.status != WALK_FAILED {
            return Err(stopped_error(format!(
                "the lowest failing walk ended as {}",
                r.status
            )));
        }
        totals.generated = totals
            .generated
            .checked_add(r.generated)
            .ok_or_else(|| stopped_error(COUNT_OVERFLOW.into()))?;
        return Ok(Some(Failed {
            id: base + low_idx,
            steps: r.steps,
            err: u64::from(r.err),
            code: r.code,
            generated: r.generated,
        }));
    }
    Ok(None)
}

/// Refuses a walk from no initial state, which the kernels cannot start.
pub fn walkable<E>(n_init: u64, err: impl FnOnce(String) -> E) -> Result<(), E> {
    if n_init == 0 {
        return Err(err("no initial state to walk from".into()));
    }
    Ok(())
}

/// Adapts the number of dispatches per synchronization to aim for [`TARGET_S`].
pub fn next_per_sync(took_s: f64, count: u32) -> u32 {
    let each = took_s / f64::from(count.max(1));
    ((TARGET_S / each.max(1e-6)) as u32).clamp(1, MAX_PER_SYNC)
}

/// Runs random-walk simulation on `dev` for `opts`.
#[cfg(not(target_arch = "wasm32"))]
pub fn run<D: SimDevice>(
    dev: &D,
    opts: &SimOptions,
    base_setup_s: f64,
) -> Result<SimOutcome, D::Error> {
    run_with_clock(dev, opts, base_setup_s, &crate::SystemClock::default())
}

pub fn run_with_clock<D: SimDevice>(
    dev: &D,
    opts: &SimOptions,
    base_setup_s: f64,
    clock: &impl Clock,
) -> Result<SimOutcome, D::Error> {
    walkable(dev.n_init(), D::stopped_error)?;
    let t_setup = clock.now();
    let chunk = opts.chunk.clamp(1, dev.max_chunk()).min(opts.traces);
    let mut state = dev.alloc_run(chunk, MAX_PER_SYNC)?;
    let need = opts.depth.div_ceil(u64::from(SEG));
    let setup_s = base_setup_s + clock.elapsed_since(t_setup).as_secs_f64();

    let t0 = clock.now();
    let mut out = SimOutcome {
        totals: Totals::default(),
        failed: None,
        device: dev.device_name(),
        setup_s,
        seconds: 0.0,
        gpu_s: 0.0,
        chunks: 0,
        command_buffers: 0,
    };

    let mut per_sync: u32 = 4;
    let end = opts
        .first
        .checked_add(opts.traces)
        .ok_or_else(|| D::stopped_error("the last behavior's number passes a u64".into()))?;
    let mut base = opts.first;
    while base < end && out.failed.is_none() {
        let n = chunk.min(end - base);
        dev.start_chunk(
            &mut state,
            opts.seed,
            base,
            n,
            opts.depth,
            SEG,
            opts.deadlock,
        )?;
        let mut sent = 0u64;
        loop {
            let count = u64::from(per_sync).min(need.saturating_sub(sent)).max(1) as u32;
            let step = dev.step_chunk(&mut state, n, opts.depth, SEG, opts.deadlock, count)?;
            out.gpu_s += step.gpu_s;
            out.command_buffers += 1;
            sent += u64::from(count);
            if step.alive == 0 {
                break;
            }
            if sent >= need {
                return Err(D::stopped_error(format!(
                    "{} walks still running after {} steps",
                    step.alive, opts.depth
                )));
            }
            per_sync = next_per_sync(step.timing_s, count);
        }
        out.chunks += 1;
        out.failed = dev.finish_chunk(&state, base, n, &mut out.totals)?;
        base += n;
    }

    out.seconds = clock.elapsed_since(t0).as_secs_f64();
    Ok(out)
}
