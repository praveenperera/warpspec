//! Shared plain breadth-first search orchestration for CUDA and Metal.
//!
//! One level loop drives both discrete-memory CUDA devices (default-stream single-batch
//! execution with dynamic table growth, dynamic frontier growth, and restart on frontier
//! overflow) and unified-memory Metal devices (double-buffered in-flight command buffers,
//! volatile stop polling, and power-of-two table growth).

use std::collections::VecDeque;
use std::time::{Duration, Instant};

use serde_json::{Value, json};
use warpspec_lir::meta::{InitCutoff, ModelMeta, Stop};

use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL, STOP_DONE, STOP_PAUSE};
use crate::{Progress, Totals, resolve_init_stop};

/// Levels queued per batch by default.
pub const BATCH: u32 = 16;

/// Most slots a table holds: the slot of a key is `((fp >> 32) * slots) >> 32`.
pub const MAX_SLOTS: u64 = 1 << 32;

/// The slots a growing table of `slots` moves to: fourfold while below `fourfold_below`,
/// then twofold; never past `max`.
pub fn grown_slots_with(slots: u64, max: u64, fourfold_below: u64) -> u64 {
    let by = if slots < fourfold_below { 4 } else { 2 };
    slots.saturating_mul(by).min(max)
}

/// The slots a growing table of `slots` moves to: fourfold while it is small, since each
/// growth pauses the search, then twofold from 2^26 slots (512 MiB), past which a fourfold
/// table may be far more than the model needs; never past `max`.
pub fn grown_slots(slots: u64, max: u64) -> u64 {
    grown_slots_with(slots, max, 1 << 26)
}

/// The states a table of `slots` holds before the search pauses to grow it, half its slots;
/// none for a table that cannot grow.
pub fn grow_at(slots: u64, max: u64) -> u64 {
    if slots < max { slots / 2 } else { u64::MAX }
}

/// The states a table of `slots` holds before the search pauses to grow it at load factor
/// `grow_load`; `u64::MAX` when the table cannot grow or `grow_load >= 1.0`.
pub fn grow_at_load(slots: u64, max: u64, grow_load: f64) -> u64 {
    if slots >= max || grow_load >= 1.0 {
        u64::MAX
    } else if (grow_load - 0.5).abs() < f64::EPSILON {
        slots / 2
    } else {
        (grow_load * slots as f64) as u64
    }
}

/// The states a frontier of `frontier` takes a level to before the search pauses to grow
/// it, a quarter, so that a level up to four times wider than the last still fits; none
/// for a frontier that cannot grow.
pub fn front_at(frontier: u64, max: u64) -> u64 {
    if frontier < max {
        (frontier / 4).max(1)
    } else {
        u64::MAX
    }
}

/// The frontier a growing frontier of `frontier` moves to, fourfold, never past `max`.
pub fn grown_frontier(frontier: u64, max: u64) -> u64 {
    frontier.saturating_mul(4).min(max)
}

/// The sizes a growth from `from` to `to` tries, largest first: `to`, then halving it while
/// it is still more than `from`, so a GPU without memory for the whole step still takes a
/// smaller one before the search stops growing.
pub fn growth_sizes(from: u64, to: u64) -> impl Iterator<Item = u64> {
    std::iter::successors(Some(to), |&s| Some(s / 2)).take_while(move |&s| s > from)
}

/// The first of `sizes` whose buffers `alloc` finds memory for, with them, or `None` when
/// none fits; `alloc` answers `Ok(None)` for a size the GPU has no memory for.
pub fn first_fit<T, E>(
    sizes: impl IntoIterator<Item = u64>,
    mut alloc: impl FnMut(u64) -> Result<Option<T>, E>,
) -> Result<Option<(u64, T)>, E> {
    for size in sizes {
        if let Some(b) = alloc(size)? {
            return Ok(Some((size, b)));
        }
    }
    Ok(None)
}

/// Control words read back from the GPU after a plain BFS batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BfsControl {
    pub n: u64,
    pub stopped: u64,
    pub depth: u64,
    pub widest: u64,
    pub snap_gen_all: u64,
    pub snap_gen_in: u64,
}

/// Stats words read back from the GPU after a plain BFS batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BfsStats {
    pub gen_all: u64,
    pub gen_in: u64,
    pub added: u64,
    pub err: u64,
    pub inv: u32,
}

/// What the plain search does once its control words say it stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// The search is over, with or without an error.
    Done,
    /// The step paused before a level: grow the table, the frontiers, or both, then go on.
    Grow { table: bool, frontier: bool },
    /// The table filled mid-level: grow it and run the level again.
    Refill,
    /// A frontier overflowed, losing states the table holds: start over with larger ones.
    Restart,
}

/// Decides what the plain search does after stopping with control words `ctl` and stats `st`,
/// with table `(slots, max_slots)`, frontier `(frontier, max_frontier)`, and table growth
/// threshold `table_grow_at`.
pub fn next(
    ctl: &BfsControl,
    st: &BfsStats,
    (slots, max_slots): (u64, u64),
    (frontier, max_frontier): (u64, u64),
    table_grow_at: u64,
) -> Next {
    let err = st.err;
    if ctl.stopped == STOP_PAUSE {
        return Next::Grow {
            table: st.added >= table_grow_at,
            frontier: ctl.n >= front_at(frontier, max_frontier),
        };
    }
    let fills = ERR_TABLE_FULL | ERR_FRONTIER_FULL;
    if err & ERR_FRONTIER_FULL != 0 && err & !fills == 0 && frontier < max_frontier {
        Next::Restart
    } else if err & ERR_TABLE_FULL != 0 && err & ERR_FRONTIER_FULL == 0 && slots < max_slots {
        Next::Refill
    } else {
        Next::Done
    }
}

/// Configuration for [`run_plain`].
#[derive(Clone, Copy, Debug)]
pub struct PlainConfig {
    pub slots: u64,
    pub max_slots: u64,
    pub frontier: u64,
    pub max_frontier: u64,
    pub batch: u32,
    /// Table load threshold before proactive growth (default 0.5; >= 1.0 disables proactive growth).
    pub grow_load: f64,
    /// Below this slot count, tables grow fourfold; at or above it, twofold.
    pub fourfold_below: u64,
    /// Maximum in-flight batches (1 for CUDA default stream; 2 for Metal pipelined command buffers).
    pub max_in_flight: usize,
    /// Minimum interval between draining the pipeline to report live progress.
    pub progress_every: Duration,
    /// Print and record per-level timings.
    pub levels: bool,
    /// Live progress hook.
    pub progress: Option<Progress>,
    /// Report table growth sizes as log2(slots) (Metal) rather than raw slot counts (CUDA).
    pub log2_grows: bool,
    /// Record each level using the post-batch control words (Metal) vs pre-batch input (CUDA).
    pub log_post_level: bool,
}

/// Outcome of [`run_plain`].
#[derive(Clone, Debug)]
pub struct PlainOutcome {
    pub totals: Totals,
    pub stop: Option<Stop>,
    pub device: String,
    pub setup_s: f64,
    pub seconds: f64,
    pub gpu_s: f64,
    pub slots: u64,
    pub frontier: u64,
    pub per_level: Vec<Value>,
    pub table_grows: Vec<Value>,
    pub frontier_grows: Vec<Value>,
    pub frontier_restarts: Vec<Value>,
}

/// Backend operations needed by [`run_plain`].
pub trait BfsDevice {
    /// Holds the backend's allocated search buffers (`front[2]`, `table`, `stats`, `ctl`, etc.).
    type State;
    /// Token representing one submitted batch (`()` on CUDA; `InFlight` command buffer on Metal).
    type InFlight;
    type Error;

    fn device_name(&self) -> String;

    /// True if `err` represents device memory exhaustion (`Capacity` / `AllocError`), allowing
    /// growth/restart ladders to step down to a smaller size.
    fn is_capacity_error(err: &Self::Error) -> bool;

    /// Constructs a backend error for a search stop message.
    fn stopped_error(msg: String) -> Self::Error;

    /// Constructs a backend error for a typed capacity limit (frontier/candidate overflow).
    fn capacity_limit_error(_kind: warpspec_abi::CapacityKind, msg: String) -> Self::Error {
        Self::stopped_error(msg)
    }

    /// Allocates and initializes buffers for `(slots, frontier)` with `meta.init` and
    /// `init_pruned_stop(meta)`.
    fn init_state(
        &self,
        slots: u64,
        frontier: u64,
        meta: &ModelMeta,
    ) -> Result<Self::State, Self::Error>;

    /// Queues `count` levels starting at `first_level` (level 0 seeds `n_init` states, ordered
    /// when `symmetry` is true) with pause thresholds `(grow_at, front_at)`.
    #[allow(clippy::too_many_arguments)]
    fn submit_batch(
        &self,
        state: &Self::State,
        first_level: u64,
        count: u64,
        n_init: u64,
        symmetry: bool,
        grow_at: u64,
        front_at: u64,
    ) -> Result<Self::InFlight, Self::Error>;

    /// Waits for a submitted batch to finish; returns GPU time in seconds (0.0 when untracked).
    fn wait_batch(&self, inflight: Self::InFlight) -> Result<f64, Self::Error>;

    /// Non-blocking check whether the GPU has written a nonzero stop code into `ctl`.
    /// Used when `max_in_flight > 1` so pipelined submission stops once a segment pauses/ends.
    fn poll_stopped(&self, state: &Self::State) -> Result<bool, Self::Error>;

    /// Reads the control words (implicitly synchronizes on CUDA's default stream).
    fn read_control(&self, state: &Self::State) -> Result<BfsControl, Self::Error>;

    /// Reads the full stats words.
    fn read_stats(&self, state: &Self::State) -> Result<BfsStats, Self::Error>;

    /// Reads `(gen_all, distinct)` for live progress reporting.
    fn read_progress_counts(
        &self,
        state: &Self::State,
        ctl: &BfsControl,
    ) -> Result<(u64, u64), Self::Error> {
        let st = self.read_stats(state)?;
        let _ = ctl;
        Ok((st.gen_all, st.added))
    }

    /// Grows the visited table toward `to` slots and rehashes `added` fingerprints into it.
    /// Returns `Ok(Some((new_slots, gpu_s)))` if growth succeeded, or `Ok(None)` if the device
    /// lacks memory for any larger table.
    fn grow_table(
        &self,
        state: &mut Self::State,
        to: u64,
        added: u64,
    ) -> Result<Option<(u64, f64)>, Self::Error>;

    /// Grows both frontier buffers toward `to` states, preserving `n` states in `front[cur]`.
    /// Returns `Ok(Some(new_frontier))` if growth succeeded, or `Ok(None)` if the device lacks
    /// memory or does not grow frontiers in place.
    fn grow_frontier(
        &self,
        state: &mut Self::State,
        to: u64,
        cur: usize,
        n: u64,
    ) -> Result<Option<u64>, Self::Error>;

    /// Restores stats on a mid-level refill (`refill == true`), clears `CTL_STOPPED = 0`, and
    /// updates any indirect dispatch grid for `ctl.n`.
    fn resume(
        &self,
        state: &mut Self::State,
        ctl: &BfsControl,
        refill: bool,
    ) -> Result<(), Self::Error>;

    /// Evaluates fingerprints and invariant codes on `init` states (for `resolve_init_stop`).
    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;
}

/// Runs the plain breadth-first search on `dev` for `meta` with `cfg`.
pub fn run_plain<D: BfsDevice>(
    dev: &D,
    meta: &ModelMeta,
    cfg: &PlainConfig,
    t_setup: Instant,
) -> Result<PlainOutcome, D::Error> {
    let n_init = meta.init_states() as u64;
    if n_init > cfg.max_frontier {
        return Err(D::capacity_limit_error(
            warpspec_abi::CapacityKind::FrontierOverflow,
            "frontier smaller than Init".into(),
        ));
    }
    let init_only = meta.view_init_error;
    let per_batch = if cfg.levels || init_only {
        1
    } else {
        u64::from(cfg.batch.max(1))
    };
    let max_in_flight = cfg.max_in_flight.max(1);

    let mut slots = cfg.slots;
    let mut max_slots = cfg.max_slots;
    let mut frontier = cfg.frontier.max(n_init);
    let mut max_frontier = cfg.max_frontier;

    let mut state = dev.init_state(slots, frontier, meta)?;
    let setup_s = t_setup.elapsed().as_secs_f64();
    let device = dev.device_name();

    let start = Instant::now();
    let mut gpu_s = 0.0;
    let mut per_level = Vec::new();
    let mut table_grows = Vec::new();
    let mut frontier_grows = Vec::new();
    let mut frontier_restarts = Vec::new();

    let mut first_level = 0u64;
    let mut init_distinct = n_init;
    let mut input: Option<(u64, u64)> = None;

    let build_outcome = |dev: &D,
                         c: &BfsControl,
                         st: &BfsStats,
                         init_distinct: u64,
                         slots: u64,
                         frontier: u64,
                         gpu_s: f64,
                         per_level: Vec<Value>,
                         table_grows: Vec<Value>,
                         frontier_grows: Vec<Value>,
                         frontier_restarts: Vec<Value>,
                         override_stop: Option<Stop>|
     -> Result<PlainOutcome, D::Error> {
        let tot = Totals {
            init: init_distinct,
            // the seed kernel counts no generated states; Init's count comes from the model
            gen_all: st.gen_all + meta.init_generated,
            gen_in: st.gen_in,
            distinct: st.added,
            depth: c.depth,
            widest: c.widest,
        };
        let stop = match override_stop {
            Some(s) => Some(s),
            None if st.err == 0 => None,
            None if c.depth == 0 => Some(resolve_init_stop(
                meta,
                Stop::new(st.err, st.inv),
                |init| dev.eval_init(init),
            )?),
            None => Some(Stop::new(st.err, st.inv)),
        };
        Ok(PlainOutcome {
            totals: tot,
            stop,
            device: device.clone(),
            setup_s,
            seconds: start.elapsed().as_secs_f64(),
            gpu_s,
            slots,
            frontier,
            per_level,
            table_grows,
            frontier_grows,
            frontier_restarts,
        })
    };

    loop {
        let cur_grow_at = grow_at_load(slots, max_slots, cfg.grow_load);
        let cur_front_at = front_at(frontier, max_frontier);

        let first_count = if first_level == 0 && meta.symmetry {
            1
        } else {
            per_batch
        };
        let t_first = Instant::now();
        let cb = dev.submit_batch(
            &state,
            first_level,
            first_count,
            n_init,
            meta.symmetry,
            cur_grow_at,
            cur_front_at,
        )?;
        let mut queued: VecDeque<(D::InFlight, Instant)> = VecDeque::from([(cb, t_first)]);
        let mut next_level = first_level + first_count;
        let mut init_pending = first_level == 0 && meta.symmetry;
        let mut progress_due = Instant::now();
        let mut last_ctl: Option<BfsControl> = None;

        while let Some((front_cb, t_batch)) = queued.pop_front() {
            let t_wait = Instant::now();
            gpu_s += dev.wait_batch(front_cb)?;

            if max_in_flight == 1 {
                let c = dev.read_control(&state)?;
                if init_pending {
                    init_distinct = c.n;
                    init_pending = false;
                }
                if cfg.levels {
                    let ms = t_batch.elapsed().as_secs_f64() * 1e3;
                    if cfg.log_post_level {
                        eprintln!("level {} states {} ms {ms:.3}", c.depth, c.n);
                        per_level.push(json!([c.depth, c.n, ms]));
                    } else if let Some((depth, n)) = input {
                        eprintln!("level {depth} states {n} ms {ms:.3}");
                        per_level.push(json!([depth, n, ms]));
                    }
                }
                input = Some((c.depth, c.n));
                if let Some(hook) = cfg.progress
                    && c.stopped != STOP_DONE
                {
                    let (gen_all, distinct) = dev.read_progress_counts(&state, &c)?;
                    hook(c.depth, gen_all + meta.init_generated, distinct, c.n);
                }
                if init_only || c.stopped != 0 {
                    last_ctl = Some(c);
                    break;
                }
                let t_next = Instant::now();
                let cb = dev.submit_batch(
                    &state,
                    next_level,
                    per_batch,
                    n_init,
                    meta.symmetry,
                    cur_grow_at,
                    cur_front_at,
                )?;
                next_level += per_batch;
                queued.push_back((cb, t_next));
            } else {
                if init_pending {
                    init_distinct = dev.read_control(&state)?.n;
                    init_pending = false;
                }
                if cfg.levels {
                    let c = dev.read_control(&state)?;
                    let ms = t_wait.elapsed().as_secs_f64() * 1e3;
                    eprintln!("level {} states {} ms {ms:.3}", c.depth, c.n);
                    per_level.push(json!([c.depth, c.n, ms]));
                }
                if let Some(hook) = cfg.progress
                    && queued.is_empty()
                {
                    let c = dev.read_control(&state)?;
                    let (gen_all, distinct) = dev.read_progress_counts(&state, &c)?;
                    hook(c.depth, gen_all + meta.init_generated, distinct, c.n);
                    progress_due = Instant::now() + cfg.progress_every;
                }
                if dev.poll_stopped(&state)? || init_only {
                    continue;
                }
                let depth = match (cfg.levels, cfg.progress) {
                    (true, _) => 1,
                    (false, Some(_)) if Instant::now() >= progress_due => 1,
                    (false, _) => max_in_flight,
                };
                while queued.len() < depth {
                    let t_next = Instant::now();
                    let cb = dev.submit_batch(
                        &state,
                        next_level,
                        per_batch,
                        n_init,
                        meta.symmetry,
                        cur_grow_at,
                        cur_front_at,
                    )?;
                    next_level += per_batch;
                    queued.push_back((cb, t_next));
                }
            }
        }

        let c = match last_ctl {
            Some(c) => c,
            None => dev.read_control(&state)?,
        };
        let st = dev.read_stats(&state)?;

        // Under a VIEW whose evaluation fails on an initial state, TLC checks Init and stops
        // unless Init failed an invariant or filled the table and seeds again into a larger one.
        if init_only && st.err == 0 {
            let cut = InitCutoff {
                generated: meta.init_generated,
                distinct: st.added,
            };
            return build_outcome(
                dev,
                &c,
                &st,
                init_distinct,
                slots,
                frontier,
                gpu_s,
                per_level,
                table_grows,
                frontier_grows,
                frontier_restarts,
                Some(Stop::init_view(cut)),
            );
        }

        let t_grow = Instant::now();
        let was = (slots, frontier);
        let action = next(
            &c,
            &st,
            (slots, max_slots),
            (frontier, max_frontier),
            cur_grow_at,
        );
        // Under INIT_ERROR only Init's level runs: a full table refills, but a proactive pause
        // ends the search (already handled above when st.err == 0).
        let action = if init_only && !matches!(action, Next::Refill | Next::Restart) {
            Next::Done
        } else {
            action
        };

        match action {
            Next::Grow {
                table: grow_t,
                frontier: grow_f,
            } => {
                if grow_t {
                    let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                    match dev.grow_table(&mut state, target, st.added)? {
                        Some((to, g_s)) => {
                            gpu_s += g_s;
                            slots = to;
                        }
                        None => {
                            max_slots = slots;
                        }
                    }
                }
                if grow_f {
                    let target = grown_frontier(frontier, max_frontier);
                    let cur = (c.depth % 2) as usize;
                    match dev.grow_frontier(&mut state, target, cur, c.n)? {
                        Some(to) => {
                            frontier = to;
                        }
                        None => {
                            max_frontier = frontier;
                        }
                    }
                }
                let ms = t_grow.elapsed().as_secs_f64() * 1e3;
                if slots != was.0 {
                    record_table_grow(&mut table_grows, was.0, slots, ms, false, cfg.log2_grows);
                }
                if frontier != was.1 {
                    frontier_grows.push(json!([was.1, frontier, ms]));
                }
                dev.resume(&mut state, &c, false)?;
                first_level = c.depth;
            }
            Next::Refill => {
                let target = grown_slots_with(slots, max_slots, cfg.fourfold_below);
                let Some((to, g_s)) = dev.grow_table(&mut state, target, st.added)? else {
                    max_slots = slots;
                    let _ = max_slots;
                    return build_outcome(
                        dev,
                        &c,
                        &st,
                        init_distinct,
                        slots,
                        frontier,
                        gpu_s,
                        per_level,
                        table_grows,
                        frontier_grows,
                        frontier_restarts,
                        None,
                    );
                };
                gpu_s += g_s;
                slots = to;
                let ms = t_grow.elapsed().as_secs_f64() * 1e3;
                record_table_grow(&mut table_grows, was.0, slots, ms, true, cfg.log2_grows);
                dev.resume(&mut state, &c, true)?;
                first_level = c.depth;
            }
            Next::Restart => {
                let full = build_outcome(
                    dev,
                    &c,
                    &st,
                    init_distinct,
                    slots,
                    frontier,
                    gpu_s,
                    per_level.clone(),
                    table_grows.clone(),
                    frontier_grows.clone(),
                    frontier_restarts.clone(),
                    None,
                )?;
                let from = frontier;
                let to = grown_frontier(from, max_frontier);
                // Free the old buffers before allocating the larger pair.
                drop(state);
                let fit = first_fit(growth_sizes(from, to), |f| {
                    match dev.init_state(slots, f, meta) {
                        Ok(s) => Ok(Some(s)),
                        Err(e) if D::is_capacity_error(&e) => Ok(None),
                        Err(e) => Err(e),
                    }
                })?;
                let Some((f, fresh)) = fit else {
                    return Ok(full);
                };
                state = fresh;
                frontier = f;
                let ms = t_grow.elapsed().as_secs_f64() * 1e3;
                frontier_restarts.push(json!([from, f, ms]));
                first_level = 0;
                input = None;
            }
            Next::Done => {
                return build_outcome(
                    dev,
                    &c,
                    &st,
                    init_distinct,
                    slots,
                    frontier,
                    gpu_s,
                    per_level,
                    table_grows,
                    frontier_grows,
                    frontier_restarts,
                    None,
                );
            }
        }
    }
}

fn record_table_grow(out: &mut Vec<Value>, from: u64, to: u64, ms: f64, forced: bool, log2: bool) {
    if log2 {
        out.push(json!([
            from.trailing_zeros(),
            to.trailing_zeros(),
            ms,
            forced
        ]));
    } else {
        out.push(json!([from, to, ms, forced]));
    }
}
