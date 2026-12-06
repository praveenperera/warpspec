//! The breadth-first search on the GPU: one dispatch per level, double-buffered frontiers and
//! the two-word visited set of msl/bfs.metal, the same level structure as the CUDA driver
//! (host/src/generated.rs)

use std::time::{Duration, Instant};

use eyre::{Result, bail};
use serde_json::{Value, json};

use std::collections::VecDeque;

use crate::runtime::{Arg, Batch, Buffer, Gpu, InFlight, Library};
use crate::{Model, Stop};
use warpspec_lir::meta::InitCutoff;

/// How to size and run a search
#[derive(Clone, Debug)]
pub struct Options {
    /// The visited set holds 2^slots_log2 fingerprints of 8 bytes
    pub slots_log2: u32,
    /// States each of the two frontier buffers holds
    pub frontier: u64,
    /// Threads per threadgroup
    pub group: usize,
    /// Print each level's size and time on stderr, which takes one command buffer a level
    pub levels: bool,
    /// Levels encoded in one command buffer; the GPU stops the search itself, so levels past
    /// the last cost an empty dispatch each
    pub batch: u32,
    /// The table may grow, fourfold or twofold at a time, up to 2^max_slots_log2 slots:
    /// before a level once it holds `grow_load` of its slots, and after a level it filled,
    /// which then runs again. Equal to `slots_log2`, the table never grows and a full one
    /// stops the search
    pub max_slots_log2: u32,
    /// The fraction of its slots a table fills before it grows
    pub grow_load: f64,
    /// Called after each batch of levels with the depth, the states generated and distinct so
    /// far, and the states the next level expands, for the live progress a long run shows
    pub progress: Option<Progress>,
}

/// A live progress hook: `(depth, generated, distinct, queue)`
pub type Progress = fn(u64, u64, u64, u64);

impl Options {
    /// A fixed table of 2^slots_log2 slots and frontiers of `frontier` states
    pub fn fixed(slots_log2: u32, frontier: u64) -> Self {
        Self {
            slots_log2,
            frontier,
            group: 256,
            levels: false,
            batch: BATCH,
            max_slots_log2: slots_log2,
            grow_load: 0.5,
            progress: None,
        }
    }
}

/// Fewest table slots: the slot-relative key encoding needs the probe window of 2^16 slots to
/// cover at most 2^30 values of a key's top half
pub const MIN_SLOTS_LOG2: u32 = 18;
/// Levels a command buffer holds by default
pub const BATCH: u32 = 16;

/// How many doublings a table of 2^k slots grows by. A small table grows fourfold, since
/// each growth pauses the GPU; from 2^26 slots (512 MiB) it only doubles, since the first
/// touch of a new buffer's pages costs about 30 ms a GiB and a fourfold table can be twice
/// what the model needs
fn grow_step(k: u32) -> u32 {
    if k + 2 <= 26 { 2 } else { 1 }
}
pub const MAX_SLOTS_LOG2: u32 = 32;
/// Most states a frontier holds: the kernels count them in uints
pub const MAX_FRONTIER: u64 = u32::MAX as u64;

/// Error bits of the kernels' stats word, the CUDA kernels' codes
pub const ERR_INVARIANT: u64 = 1;
pub const ERR_FRONTIER_FULL: u64 = 2;
pub const ERR_ENCODING: u64 = 4;
pub const ERR_TABLE_FULL: u64 = 8;
pub const ERR_DEADLOCK: u64 = 16;
pub const ERR_SET_FULL: u64 = 32;

/// The counts TLC reports
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    pub init: u64,
    pub distinct: u64,
    /// Every successor Next generated, plus Init's states, TLC's "states generated"
    pub gen_all: u64,
    /// Successors that satisfied the CONSTRAINT
    pub gen_in: u64,
    pub depth: u64,
    pub widest: u64,
}

/// A finished search: its counts and timings, and why it stopped early, if it did
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub device: String,
    /// Search time, from the seed dispatch to the last level's result
    pub seconds: f64,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    /// `[depth, states, ms]` per level when `levels` was asked for
    pub per_level: Vec<Value>,
    /// Each time the table grew: `[from log2, to log2, ms, after a full level]`
    pub grows: Vec<Value>,
    /// The table's final size, log2 of its slots
    pub slots_log2: u32,
    pub stop: Option<Stop>,
    pub opts: Options,
}

/// Scalar arguments, laid out as msl/bfs.metal's `Args`
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct Args {
    pub n: u64,
    pub next_cap: u64,
    pub k: u32,
    /// Nonzero when a state with no successor is a deadlock: the model's `check_deadlock`
    pub deadlock: u32,
}

impl Args {
    pub(crate) fn bytes(&self) -> &[u8] {
        // SAFETY: Args is repr(C) plain data with no padding bytes
        unsafe { std::slice::from_raw_parts((self as *const Self).cast(), size_of::<Self>()) }
    }
}

/// Words of the stats buffer: three 64-bit counters as uint pairs, error bits, invariant key
pub(crate) const STATS_WORDS: usize = 8;
/// Words of the level control buffer (msl/bfs.metal `CTL_*`): the states in the next
/// level, whether the search stopped or paused, the depth and the widest level, and the
/// generated counters before the level in `cur`
pub(crate) const CTL_WORDS: usize = 8;
/// How often a search with a progress hook drains its pipeline to read one batch's counters
const PROGRESS_EVERY: Duration = Duration::from_millis(250);
pub(crate) const CTL_N: usize = 0;
const CTL_STOPPED: usize = 1;
const CTL_DEPTH: usize = 2;
const CTL_WIDEST: usize = 3;
const CTL_SNAP: usize = 4;
const STOP_PAUSE: u32 = 2;

/// msl/bfs.metal's `StepArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct StepArgs {
    grow_at: u64,
    group: u32,
    pad: u32,
}

/// The bytes of a plain value, for `setBytes`
pub(crate) fn bytes_of<T: Copy>(v: &T) -> &[u8] {
    // SAFETY: T is plain data the caller passes by value to a kernel
    unsafe { std::slice::from_raw_parts((v as *const T).cast(), size_of::<T>()) }
}

/// The counters a run's stats buffer holds
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Stats {
    pub gen_all: u64,
    pub gen_in: u64,
    pub added: u64,
    pub err: u64,
    pub inv: u32,
}

pub(crate) fn read_stats(b: &Buffer) -> Stats {
    // SAFETY: called only between command buffers
    let w = unsafe { b.slice::<u32>(STATS_WORDS) };
    let pair = |i: usize| u64::from(w[i]) | (u64::from(w[i + 1]) << 32);
    Stats {
        gen_all: pair(0),
        gen_in: pair(2),
        added: pair(4),
        err: u64::from(w[6]),
        inv: if w[7] == 0 { 0 } else { u32::MAX - w[7] },
    }
}

/// What Init's pruned states fail, which no kernel sees: TLC checks them with Init's kept
/// states, so a failure stops the search after level 0 as a kept initial state's would
pub(crate) fn init_pruned_stop(m: &crate::ModelMeta) -> Stop {
    m.pruned
        .codes()
        .map_or(Stop::new(0, 0), |c| c.init_failure())
}

/// Resolves a seed-level stop to the first failing initial state in Init's order (`init_at`),
/// keeping any non-spec capacity bits intact
pub(crate) fn resolve_init_stop(
    gpu: &Gpu,
    lib: &Library,
    m: &crate::ModelMeta,
    stop: Stop,
) -> Result<Stop> {
    if stop.err & (ERR_INVARIANT | ERR_ENCODING) == 0 {
        return Ok(stop);
    }
    let n = m.init_states();
    let (fps, codes) = if n == 0 {
        (Vec::new(), Vec::new())
    } else {
        let eval = gpu.kernel(lib, "ws_init_eval")?;
        let cur = gpu.buffer(state_bytes(n as u64, m.words)?, "Init's states")?;
        // SAFETY: nothing is queued on `cur`
        unsafe { cur.slice_mut::<u64>(m.init.len()).copy_from_slice(&m.init) };
        let fp = gpu.buffer(n * 8, "Init fingerprints")?;
        let code = gpu.buffer(n * 4, "Init invariant codes")?;
        let count = n as u64;
        let mut b = gpu.batch()?;
        b.dispatch(
            &eval,
            &[
                Arg::Buf(&cur),
                Arg::Buf(&fp),
                Arg::Buf(&code),
                Arg::Bytes(bytes_of(&count)),
            ],
            count,
            eval.max_threads().min(256),
        );
        b.finish()?;
        // SAFETY: the dispatch finished
        unsafe { (fp.slice::<u64>(n).to_vec(), code.slice::<u32>(n).to_vec()) }
    };
    if let Some(first) = m.first_init_failure(&codes, Some(&fps)) {
        let other = stop.err & !(ERR_INVARIANT | ERR_ENCODING);
        return Ok(Stop {
            err: other | first.stop.err,
            inv: first.stop.inv,
            init: first.stop.init,
        });
    }
    Ok(stop)
}

/// The models whose kernels check what TLC checks: one lowered without its checks on pruned
/// states would pass a state TLC fails
pub(crate) fn checks_pruned(m: &crate::ModelMeta) -> Result<()> {
    if matches!(m.pruned, warpspec_lir::meta::Pruned::Skipped) {
        bail!(
            "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec"
        );
    }
    Ok(())
}

/// Checked byte size of `n` states of `words` words
pub(crate) fn state_bytes(n: u64, words: usize) -> Result<usize> {
    usize::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(words))
        .and_then(|w| w.checked_mul(8))
        .ok_or_else(|| eyre::eyre!("a buffer of {n} states of {words} words doesn't fit in memory"))
}

/// Compiles `model` and searches its state space
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    checks_pruned(&model.meta)?;
    let range = MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2;
    if !range.contains(&opts.slots_log2) || !range.contains(&opts.max_slots_log2) {
        bail!(
            "the Metal visited set needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{} to 2^{}",
            opts.slots_log2,
            opts.max_slots_log2
        );
    }
    let w = model.meta.words;
    let n_init = model.init_states() as u64;
    if n_init > opts.frontier {
        bail!("frontier smaller than Init");
    }
    if opts.frontier > MAX_FRONTIER {
        bail!(
            "the Metal frontier holds at most 2^32 - 1 states, not {}",
            opts.frontier
        );
    }

    let gpu = Gpu::new()?;
    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.source(), model.pipeline_cache.as_ref())?;
    let seed = gpu.kernel(&lib, "ws_seed")?;
    let seed_ordered = gpu.kernel(&lib, "ws_seed_ordered")?;
    let expand = gpu.kernel(&lib, "ws_expand")?;
    let step = gpu.kernel(&lib, "ws_step")?;
    let zero = gpu.kernel(&lib, "ws_zero")?;
    let rehash = gpu.kernel(&lib, "ws_rehash")?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = opts.group.min(expand.max_threads()).min(seed.max_threads());

    // a table of 2^k slots, cleared on the GPU, which is faster than the host and maps its
    // pages for the GPU before the search; a new buffer's contents are not relied on
    let new_table = |b: &mut Batch, k: u32| -> Result<Buffer> {
        let t = gpu.buffer(usize::try_from(8u64 << k)?, "visited set")?;
        let blocks = (t.bytes / 16) as u64;
        b.dispatch(
            &zero,
            &[Arg::Buf(&t), Arg::Bytes(bytes_of(&blocks))],
            blocks,
            zero.max_threads().min(1024),
        );
        Ok(t)
    };

    let t_setup = Instant::now();
    let mut k = opts.slots_log2;
    let mut b = gpu.batch()?;
    let mut table = new_table(&mut b, k)?;
    b.finish()?;
    // level L expands frontier[L % 2] into frontier[(L + 1) % 2]; the seed is level 0
    let front = [
        gpu.buffer(state_bytes(opts.frontier, w)?, "frontier")?,
        gpu.buffer(state_bytes(opts.frontier, w)?, "frontier")?,
    ];
    let next_len = gpu.buffer(4, "frontier length")?;
    let stats = gpu.buffer(STATS_WORDS * 4, "stats")?;
    let ctl = gpu.buffer(CTL_WORDS * 4, "level control")?;
    let grid = gpu.buffer(12, "dispatch grid")?;
    // SAFETY: nothing is queued
    unsafe {
        front[0]
            .slice_mut::<u64>(model.meta.init.len())
            .copy_from_slice(&model.meta.init);
        ctl.slice_mut::<u32>(CTL_WORDS).fill(0);
        let st = stats.slice_mut::<u32>(STATS_WORDS);
        st.fill(0);
        // the seed level's error bits and invariant key, as the kernels keep them
        let init = init_pruned_stop(&model.meta);
        st[6] = init.err as u32;
        st[7] = if init.inv == 0 {
            0
        } else {
            u32::MAX - init.inv
        };
    }
    let setup_s = t_setup.elapsed().as_secs_f64();

    let group_u32 = u32::try_from(group)?;
    // under a VIEW whose evaluation fails on an initial state, TLC checks Init and stops
    let init_only = model.meta.view_init_error;
    let per_batch = if opts.levels || init_only {
        1
    } else {
        u64::from(opts.batch.max(1))
    };
    let start = Instant::now();
    let mut gpu_s = 0.0;
    let mut per_level = Vec::new();
    let mut grows = Vec::new();
    // the level the next segment starts with; a segment runs until the GPU stops or pauses
    let mut first_level = 0u64;
    let mut init_distinct = n_init;
    loop {
        let args = Args {
            n: n_init,
            next_cap: opts.frontier,
            k,
            deadlock: u32::from(model.meta.check_deadlock),
        };
        let step_args = StepArgs {
            grow_at: if k < opts.max_slots_log2 {
                (opts.grow_load * (1u64 << k) as f64) as u64
            } else {
                u64::MAX
            },
            group: group_u32,
            pad: 0,
        };
        let table_ref = &table;
        let level_args = |level: u64| {
            let (cur, next) = (
                &front[(level % 2) as usize],
                &front[((level + 1) % 2) as usize],
            );
            [
                Arg::Buf(cur),
                Arg::Buf(next),
                Arg::Buf(&next_len),
                Arg::Buf(table_ref),
                Arg::Buf(&stats),
                Arg::Bytes(args.bytes()),
                Arg::Buf(&ctl),
            ]
        };
        let step_list = [
            Arg::Buf(&next_len),
            Arg::Buf(&stats),
            Arg::Buf(&ctl),
            Arg::Buf(&grid),
            Arg::Bytes(bytes_of(&step_args)),
        ];
        // levels first..first + count, each an expand sized by the step before it
        let encode = |b: &mut Batch, first: u64, count: u64| {
            for level in first..first + count {
                if level == 0 && model.meta.symmetry {
                    b.dispatch(&seed_ordered, &level_args(0)[..6], 1, 1);
                } else if level == 0 {
                    b.dispatch(&seed, &level_args(0)[..6], n_init, group);
                } else {
                    b.dispatch_indirect(&expand, &level_args(level), &grid, 0, group);
                }
                b.dispatch(&step, &step_list, 1, 1);
            }
        };
        let stopped = || {
            // SAFETY: an aligned u32 the GPU only moves from 0 to nonzero during a segment;
            // a stale 0 queues one more batch of empty levels
            unsafe { std::ptr::read_volatile(ctl.ptr::<u32>().add(CTL_STOPPED)) != 0 }
        };

        let mut b = gpu.batch()?;
        let first_count = if first_level == 0 && model.meta.symmetry {
            1
        } else {
            per_batch
        };
        encode(&mut b, first_level, first_count);
        let mut queued: VecDeque<InFlight> = VecDeque::from([b.commit()]);
        let mut next_level = first_level + first_count;
        let mut init_pending = first_level == 0 && model.meta.symmetry;
        let mut progress_due = Instant::now();
        // two command buffers in flight, so the GPU never waits for the host between batches
        while let Some(front_cb) = queued.pop_front() {
            let t_level = Instant::now();
            gpu_s += front_cb.wait()?.gpu_s;
            if init_pending {
                // SAFETY: the seed batch finished and no later batch was queued yet
                let c = unsafe { ctl.slice::<u32>(CTL_WORDS) };
                init_distinct = u64::from(c[CTL_N]);
                init_pending = false;
            }
            if opts.levels {
                // SAFETY: the only queued command buffer just finished
                let c = unsafe { ctl.slice::<u32>(CTL_WORDS) };
                let ms = t_level.elapsed().as_secs_f64() * 1e3;
                eprintln!("level {} states {} ms {:.3}", c[CTL_DEPTH], c[CTL_N], ms);
                per_level.push(json!([c[CTL_DEPTH], c[CTL_N], ms]));
            }
            // the counters belong to one batch only while no other runs, so progress reads them
            // only then, letting the pipeline drain once a report is due
            if let Some(p) = opts.progress
                && queued.is_empty()
            {
                // SAFETY: no command buffer is in flight, so nothing moves these words
                let (c, st) =
                    unsafe { (ctl.slice::<u32>(CTL_WORDS), stats.slice::<u32>(STATS_WORDS)) };
                let pair = |i: usize| u64::from(st[i]) | (u64::from(st[i + 1]) << 32);
                p(
                    u64::from(c[CTL_DEPTH]),
                    pair(0) + model.meta.init_generated,
                    pair(4),
                    u64::from(c[CTL_N]),
                );
                progress_due = Instant::now() + PROGRESS_EVERY;
            }
            if stopped() || init_only {
                continue;
            }
            let depth = match (opts.levels, opts.progress) {
                (true, _) => 1,
                (false, Some(_)) if Instant::now() >= progress_due => 1,
                (false, _) => 2,
            };
            while queued.len() < depth {
                let mut b = gpu.batch()?;
                encode(&mut b, next_level, per_batch);
                next_level += per_batch;
                queued.push_back(b.commit());
            }
        }

        // SAFETY: every command buffer finished
        let c: Vec<u32> = unsafe { ctl.slice::<u32>(CTL_WORDS) }.to_vec();
        let st = read_stats(&stats);
        let paused = c[CTL_STOPPED] == STOP_PAUSE;
        // a full table loses only the states it could not hold, which running the level
        // again finds; a full frontier lost states the table holds, so it cannot be redone
        let refill = st.err & ERR_TABLE_FULL != 0 && st.err & ERR_FRONTIER_FULL == 0;
        // under `INIT_ERROR` only Init's level runs: a full table runs it again, but a pause the
        // step took to grow the table before the next level ends the search
        if !(paused || refill) || k >= opts.max_slots_log2 || (init_only && !refill) {
            break;
        }

        let t_grow = Instant::now();
        let nk = (k + grow_step(k)).min(opts.max_slots_log2);
        let moved = gpu.buffer(4, "rehash count")?;
        let bad = gpu.buffer(4, "rehash error")?;
        let mut b = gpu.batch()?;
        let grown = new_table(&mut b, nk)?;
        let ks = [k, nk];
        b.dispatch(
            &rehash,
            &[
                Arg::Buf(&table),
                Arg::Buf(&grown),
                Arg::Buf(&moved),
                Arg::Buf(&bad),
                Arg::Bytes(bytes_of(&ks)),
            ],
            1u64 << k,
            group,
        );
        gpu_s += b.finish()?.gpu_s;
        // SAFETY: the rehash finished and nothing is queued
        let (m, e) = unsafe { (moved.slice::<u32>(1)[0], bad.slice::<u32>(1)[0]) };
        if e != 0 || u64::from(m) != st.added {
            bail!(
                "growing the visited set moved {m} of {} fingerprints (error {e})",
                st.added
            );
        }
        table = grown;
        grows.push(json!([k, nk, t_grow.elapsed().as_secs_f64() * 1e3, refill]));
        k = nk;
        // SAFETY: nothing is queued
        unsafe {
            if refill {
                // the level runs again from the counters it started with; the states it
                // added stay added, in the table and in `next`
                let w = stats.slice_mut::<u32>(STATS_WORDS);
                w[..4].copy_from_slice(&c[CTL_SNAP..CTL_SNAP + 4]);
                w[6] &= !(ERR_TABLE_FULL as u32);
            }
            ctl.slice_mut::<u32>(CTL_WORDS)[CTL_STOPPED] = 0;
            grid.slice_mut::<u32>(3)
                .copy_from_slice(&[c[CTL_N].div_ceil(group_u32), 1, 1]);
        }
        // a paused step already took the next level; a refilled level is the depth's own
        first_level = u64::from(c[CTL_DEPTH]);
    }

    // SAFETY: every command buffer finished
    let c = unsafe { ctl.slice::<u32>(CTL_WORDS) };
    let st = read_stats(&stats);
    let tot = Totals {
        init: init_distinct,
        distinct: st.added,
        gen_all: st.gen_all + model.meta.init_generated,
        gen_in: st.gen_in,
        depth: u64::from(c[CTL_DEPTH]),
        widest: u64::from(c[CTL_WIDEST]),
    };
    let stop = match st.err {
        // the seed's batch counted Init's states, where TLC stops
        0 if init_only => Some(Stop::init_view(InitCutoff {
            generated: model.meta.init_generated,
            distinct: tot.distinct,
        })),
        0 => None,
        err if tot.depth == 0 => Some(resolve_init_stop(
            &gpu,
            &lib,
            &model.meta,
            Stop::new(err, st.inv),
        )?),
        err => Some(Stop::new(err, st.inv)),
    };

    Ok(Outcome {
        totals: tot,
        device: gpu.name(),
        seconds: start.elapsed().as_secs_f64(),
        compile_s,
        setup_s,
        gpu_s,
        per_level,
        grows,
        slots_log2: k,
        stop,
        opts: Options {
            group,
            ..opts.clone()
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ModelMeta;

    /// State 0 has no successor and every other state steps to the next; no invariant fails
    const STEPPER: &str = "
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;

template <typename S>
uint successors(thread const State& st, thread S& sink) {
    if (st[0] == 0) {
        return 0;
    }
    sink.generated();
    State t;
    t[0] = st[0] + 1;
    sink.emit(t);
    return 1;
}

uint invariants_hold(thread const State& st) { return 0; }

ulong fingerprint(thread const State& st) { return (st[0] + 1) * 0x9e3779b97f4a7c15ul; }
";

    fn stepper() -> Model {
        Model {
            meta: ModelMeta {
                name: "stepper".into(),
                words: 1,
                init: vec![1],
                init_generated: 1,
                check_deadlock: true,
                invariant_names: Vec::new(),
                inv_eval_error: 1 << 30,
                inv_overflow: 1 << 29,
                liveness: None,
                runtime: None,
                pruned: Default::default(),
                init_at: Vec::new(),
                symmetry: false,
                view: false,
                view_init_error: false,
                inv_one_code: false,
                int_bits: 64,
            },
            msl: STEPPER.to_string(),
            defines: Vec::new(),
            pipeline_cache: None,
        }
    }

    /// One ws_expand of states 5 and 0 with `err` already in the stats, as another thread
    /// that filled the table would have left it: the stats after, the frontier's length and
    /// the table's used slots
    fn expand_after(gpu: &Gpu, lib: &crate::runtime::Library, err: u32) -> (Stats, u32, usize) {
        let k = MIN_SLOTS_LOG2;
        let kernel = gpu.kernel(lib, "ws_expand").expect("ws_expand");
        let cur = gpu.buffer(16, "cur").expect("cur");
        let next = gpu.buffer(16, "next").expect("next");
        let next_len = gpu.buffer(4, "next length").expect("next length");
        let table = gpu.buffer(8 << k, "table").expect("table");
        let stats = gpu.buffer(STATS_WORDS * 4, "stats").expect("stats");
        let ctl = gpu.buffer(CTL_WORDS * 4, "ctl").expect("ctl");
        // SAFETY: nothing is queued, and each slice fits its buffer
        unsafe {
            cur.slice_mut::<u64>(2).copy_from_slice(&[5, 0]);
            stats.slice_mut::<u32>(STATS_WORDS)[6] = err;
            ctl.slice_mut::<u32>(CTL_WORDS)[CTL_N] = 2;
        }
        let args = Args {
            n: 2,
            next_cap: 2,
            k,
            deadlock: 1,
        };
        let mut b = gpu.batch().expect("batch");
        b.dispatch(
            &kernel,
            &[
                Arg::Buf(&cur),
                Arg::Buf(&next),
                Arg::Buf(&next_len),
                Arg::Buf(&table),
                Arg::Buf(&stats),
                Arg::Bytes(args.bytes()),
                Arg::Buf(&ctl),
            ],
            2,
            32,
        );
        b.finish().expect("expand");
        // SAFETY: the command buffer finished
        let (len, used) = unsafe {
            (
                next_len.slice::<u32>(1)[0],
                table
                    .slice::<u32>(2 << k)
                    .iter()
                    .filter(|&&w| w != 0)
                    .count(),
            )
        };
        (read_stats(&stats), len, used)
    }

    /// Once another thread published a full table, ws_expand still runs every state's
    /// successors, so a deadlocked state reports its deadlock, but no successor probes the
    /// table or reaches the frontier
    #[test]
    fn a_full_metal_table_still_reports_a_deadlock() {
        let gpu = Gpu::new().expect("a Metal device");
        let lib = gpu.compile(&stepper().source()).expect("compile");

        let (st, len, used) = expand_after(&gpu, &lib, 0);
        assert_eq!(st.err, ERR_DEADLOCK);
        assert_eq!((st.gen_all, st.gen_in, st.added), (1, 1, 1));
        assert_eq!((len, used), (1, 2));

        let (st, len, used) = expand_after(&gpu, &lib, ERR_TABLE_FULL as u32);
        assert_eq!(st.err, ERR_TABLE_FULL | ERR_DEADLOCK);
        assert_eq!((st.gen_all, st.gen_in, st.added), (1, 1, 0));
        assert_eq!((len, used), (0, 0));
    }
}
