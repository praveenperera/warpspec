//! The breadth-first search on Apple silicon GPUs: thin Metal `BfsDevice` adapter delegating
//! the pipelined level loop, table growth, refill, and stop resolution to `warpspec-gpu::bfs`.

use std::num::{NonZeroU32, NonZeroUsize};
use std::time::{Duration, Instant};

use eyre::{Result, bail, eyre};
use serde_json::Value;
use warpspec_gpu::abi::inv_key;
use warpspec_gpu::bfs::{
    BfsControl, BfsDevice, BfsStats, MIN_SYM_CANDS, PlainConfig, PlainOutcome, SymCommitResult,
    SymExpandResult, first_fit, growth_sizes, run_plain,
};
use warpspec_gpu::{SearchError, init_pruned_stop};
use warpspec_lir::meta::{ChecksRefusal, InitError, ModelMeta};

pub use warpspec_gpu::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
};
pub use warpspec_gpu::bfs::BATCH;
pub use warpspec_gpu::{Progress, Totals};

use crate::runtime::{
    AllocError, ArchiveUse, Arg, Batch, Buffer, CompileError, Gpu, InFlight, Kernel, Library,
};
use crate::{Model, Stop};

/// How to size and run a search
#[derive(Clone, Debug)]
pub struct Options {
    /// The visited set holds 2^slots_log2 fingerprints of 8 bytes
    pub slots_log2: u32,
    /// States each of the two frontier buffers holds
    pub frontier: u64,
    /// The frontiers may grow, fourfold at a time, up to this many states: before a level
    /// that would hold a quarter of them, and from scratch after a level that overflowed
    /// them. Equal to `frontier`, they never grow and a full one stops the search
    pub max_frontier: u64,
    /// Threads per threadgroup
    pub group: NonZeroUsize,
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
    /// Whether the search may keep a dense bitmap for a model whose one word is its own key
    /// ([`warpspec_gpu::dense::plain_key`]); `--no-dense-bitmap` keeps the table
    pub dense: bool,
}

impl Options {
    /// A fixed fingerprint table of 2^slots_log2 slots and frontiers of `frontier` states,
    /// which fills as its capacity says: a dense bitmap is the auto-sized search's choice
    pub fn fixed(slots_log2: u32, frontier: u64) -> Self {
        Self {
            slots_log2,
            frontier,
            max_frontier: frontier,
            group: crate::DEFAULT_GROUP,
            levels: false,
            batch: BATCH,
            max_slots_log2: slots_log2,
            grow_load: 0.5,
            progress: None,
            dense: false,
        }
    }
}

pub use crate::{MAX_SLOTS_LOG2, MIN_SLOTS_LOG2};
/// Most states a frontier holds: the kernels count them in uints
pub const MAX_FRONTIER: u64 = u32::MAX as u64;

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
    /// The dense key the table was a bitmap of, if it was one
    pub dense: Option<warpspec_gpu::dense::DenseKey>,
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
    /// Nonzero when the table is a dense bitmap keyed by the state's one word
    /// ([`warpspec_gpu::dense::DenseKey`])
    pub dense: u32,
    pub pad: u32,
}

impl Args {
    pub(crate) fn bytes(&self) -> &[u8] {
        // SAFETY: Args is repr(C) plain data with no padding bytes
        unsafe { std::slice::from_raw_parts((self as *const Self).cast(), size_of::<Self>()) }
    }
}

/// Words of the stats buffer: three 64-bit counters as uint pairs, error bits, invariant key
pub(crate) const STATS_WORDS: usize = 8;
/// Words of the level control buffer (msl/bfs.metal `CTL_*`)
pub(crate) const CTL_WORDS: usize = 8;
/// How often a search with a progress hook drains its pipeline to read one batch's counters
const PROGRESS_EVERY: Duration = Duration::from_millis(250);
pub(crate) const CTL_N: usize = 0;
const CTL_STOPPED: usize = 1;
const CTL_DEPTH: usize = 2;
const CTL_WIDEST: usize = 3;
const CTL_SNAP: usize = 4;

/// msl/bfs.metal's `StepArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct StepArgs {
    grow_at: u64,
    front_at: u64,
    group: u32,
    pad: u32,
}

/// msl/bfs.metal's `SymExpandArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct SymExpandArgs {
    base_in: u64,
    n: u64,
    cand_cap: u64,
    k: u32,
    deadlock: u32,
}

/// msl/bfs.metal's `SymCommitArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct SymCommitArgs {
    n_win: u64,
    base_out: u64,
    next_cap: u64,
    k: u32,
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
        inv: warpspec_gpu::abi::inv_code(u64::from(w[7])),
    }
}

/// Evaluates `fingerprint` and `invariants_hold` on Init's states via `ws_init_eval`.
pub(crate) fn eval_init_states(
    gpu: &Gpu,
    lib: &Library,
    words: usize,
    init: &[u64],
) -> Result<(Vec<u64>, Vec<u32>)> {
    let n = init.len() / words.max(1);
    if n == 0 {
        return Ok((Vec::new(), Vec::new()));
    }
    let eval = gpu.kernel(lib, "ws_init_eval")?;
    let cur = gpu.buffer(state_bytes(n as u64, words)?, "Init's states")?;
    // SAFETY: nothing is queued on `cur`
    unsafe { cur.slice_mut::<u64>(init.len()).copy_from_slice(init) };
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
        eval.max_threads().min(crate::DEFAULT_GROUP),
    );
    b.finish()?;
    // SAFETY: the dispatch finished
    Ok(unsafe { (fp.slice::<u64>(n).to_vec(), code.slice::<u32>(n).to_vec()) })
}

/// Checked byte size of `n` states of `words` words
pub(crate) fn state_bytes(n: u64, words: usize) -> Result<usize> {
    usize::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(words))
        .and_then(|w| w.checked_mul(8))
        .ok_or_else(|| eyre!("a buffer of {n} states of {words} words doesn't fit in memory"))
}

struct MetalBfs<'g> {
    gpu: &'g Gpu,
    lib: &'g Library,
    seed: Kernel,
    seed_ordered: Kernel,
    expand: Kernel,
    expand_sym: Kernel,
    sym_commit: Kernel,
    step: Kernel,
    zero: Kernel,
    rehash: Kernel,
    words: usize,
    group: NonZeroUsize,
    group_u32: NonZeroU32,
    deadlock: bool,
    /// Whether the table is a dense bitmap keyed by the state's one word
    dense: bool,
    /// Maximum visited-set buffer size in bytes (the GPU's `max_buffer()` in production)
    max_table_bytes: usize,
}

struct MetalSymBufs {
    cand: Buffer,
    cand_fp: Buffer,
    cand_key: Buffer,
    cand_len: Buffer,
    winners: Buffer,
    span_stats: Buffer,
    cap: u64,
}

struct MetalBfsState {
    front: [Buffer; 2],
    table: Buffer,
    next_len: Buffer,
    stats: Buffer,
    ctl: Buffer,
    grid: Buffer,
    k: u32,
    frontier: u64,
    sym: Option<MetalSymBufs>,
}

impl MetalBfs<'_> {
    fn alloc_table(&self, bytes: usize) -> Result<Buffer> {
        if bytes > self.max_table_bytes {
            return Err(AllocError(format!(
                "visited set: {bytes} bytes exceeds Metal's {}-byte table limit",
                self.max_table_bytes
            ))
            .into());
        }
        self.gpu.buffer(bytes, "visited set")
    }

    fn zero_table(&self, b: &mut Batch, t: &Buffer) {
        let blocks = (t.bytes / 16) as u64;
        b.dispatch(
            &self.zero,
            &[Arg::Buf(t), Arg::Bytes(bytes_of(&blocks))],
            blocks,
            self.zero
                .max_threads()
                .min(NonZeroUsize::new(1024).unwrap()),
        );
    }

    fn new_table(&self, b: &mut Batch, k: u32) -> Result<Buffer> {
        let t = self.alloc_table(usize::try_from(8u64 << k)?)?;
        self.zero_table(b, &t);
        Ok(t)
    }
}

impl BfsDevice for MetalBfs<'_> {
    type State = MetalBfsState;
    type InFlight = InFlight;
    type Error = eyre::Report;

    fn device_name(&self) -> String {
        self.gpu.name()
    }

    fn is_capacity_error(err: &eyre::Report) -> bool {
        err.downcast_ref::<AllocError>().is_some()
    }

    fn stopped_error(msg: String) -> eyre::Report {
        eyre!("{msg}")
    }

    fn capacity_limit_error(kind: warpspec_gpu::CapacityKind, msg: String) -> eyre::Report {
        eyre::Report::new(warpspec_gpu::CapacityLimit::new(kind, msg))
    }

    fn init_state(&self, slots: u64, frontier: u64, meta: &ModelMeta) -> Result<MetalBfsState> {
        let k = slots.trailing_zeros();
        let mut b = self.gpu.batch()?;
        let table = self.new_table(&mut b, k)?;
        b.finish()?;
        let front = [
            self.gpu
                .buffer(state_bytes(frontier, self.words)?, "frontier")?,
            self.gpu
                .buffer(state_bytes(frontier, self.words)?, "frontier")?,
        ];
        let next_len = self.gpu.buffer(4, "frontier length")?;
        let stats = self.gpu.buffer(STATS_WORDS * 4, "stats")?;
        let ctl = self.gpu.buffer(CTL_WORDS * 4, "level control")?;
        let grid = self.gpu.buffer(12, "dispatch grid")?;
        // SAFETY: nothing is queued
        unsafe {
            front[0]
                .slice_mut::<u64>(meta.init.len())
                .copy_from_slice(&meta.init);
            ctl.slice_mut::<u32>(CTL_WORDS).fill(0);
            let st = stats.slice_mut::<u32>(STATS_WORDS);
            st.fill(0);
            let init = init_pruned_stop(meta)?;
            st[6] = init.err as u32;
            st[7] = inv_key(init.inv);
        }
        let sym = if meta.needs_ordered_representatives() {
            let cap = frontier.max(MIN_SYM_CANDS).min(u64::from(u32::MAX));
            let cap_usize = usize::try_from(cap)?;
            Some(MetalSymBufs {
                cand: self
                    .gpu
                    .buffer(state_bytes(cap, self.words)?, "ordered candidates")?,
                cand_fp: self
                    .gpu
                    .buffer(cap_usize * 8, "ordered candidate fingerprints")?,
                cand_key: self.gpu.buffer(cap_usize * 8, "ordered candidate keys")?,
                cand_len: self.gpu.buffer(4, "ordered candidate count")?,
                winners: self.gpu.buffer(cap_usize.max(1) * 4, "ordered winners")?,
                span_stats: self.gpu.buffer(STATS_WORDS * 4, "ordered span stats")?,
                cap,
            })
        } else {
            None
        };
        Ok(MetalBfsState {
            front,
            table,
            next_len,
            stats,
            ctl,
            grid,
            k,
            frontier,
            sym,
        })
    }

    fn submit_batch(
        &self,
        state: &MetalBfsState,
        first_level: u64,
        count: u64,
        n_init: u64,
        ordered: bool,
        grow_at: u64,
        front_at: u64,
    ) -> Result<InFlight> {
        let args = Args {
            n: n_init,
            next_cap: state.frontier,
            k: state.k,
            deadlock: u32::from(self.deadlock),
            dense: u32::from(self.dense),
            pad: 0,
        };
        let step_args = StepArgs {
            grow_at,
            front_at,
            group: self.group_u32.get(),
            pad: 0,
        };
        let step_list = [
            Arg::Buf(&state.next_len),
            Arg::Buf(&state.stats),
            Arg::Buf(&state.ctl),
            Arg::Buf(&state.grid),
            Arg::Bytes(bytes_of(&step_args)),
        ];
        let mut b = self.gpu.batch()?;
        for level in first_level..first_level + count {
            let (cur, next) = (
                &state.front[(level % 2) as usize],
                &state.front[((level + 1) % 2) as usize],
            );
            let level_args = [
                Arg::Buf(cur),
                Arg::Buf(next),
                Arg::Buf(&state.next_len),
                Arg::Buf(&state.table),
                Arg::Buf(&state.stats),
                Arg::Bytes(args.bytes()),
                Arg::Buf(&state.ctl),
            ];
            if level == 0 && ordered {
                b.dispatch(&self.seed_ordered, &level_args[..6], 1, NonZeroUsize::MIN);
            } else if level == 0 {
                b.dispatch(&self.seed, &level_args[..6], n_init, self.group);
            } else {
                b.dispatch_indirect(&self.expand, &level_args, &state.grid, 0, self.group);
            }
            b.dispatch(&self.step, &step_list, 1, NonZeroUsize::MIN);
        }
        Ok(b.commit())
    }

    fn wait_batch(&self, inflight: InFlight) -> Result<f64> {
        Ok(inflight.wait()?.gpu_s)
    }

    fn poll_stopped(&self, state: &MetalBfsState) -> Result<bool> {
        // SAFETY: aligned u32 that the GPU only transitions from 0 to nonzero during a segment
        Ok(unsafe { std::ptr::read_volatile(state.ctl.ptr::<u32>().add(CTL_STOPPED)) != 0 })
    }

    fn read_control(&self, state: &MetalBfsState) -> Result<BfsControl> {
        // SAFETY: called only after wait_batch when no other command writes ctl
        let c = unsafe { state.ctl.slice::<u32>(CTL_WORDS) };
        let pair = |i: usize| u64::from(c[i]) | (u64::from(c[i + 1]) << 32);
        Ok(BfsControl {
            n: u64::from(c[CTL_N]),
            stopped: u64::from(c[CTL_STOPPED]),
            depth: crate::level_depth(c[CTL_DEPTH]).ok_or_else(|| {
                SearchError::Capacity("Metal search depth reached its 32-bit limit".into())
            })?,
            widest: u64::from(c[CTL_WIDEST]),
            snap_gen_all: pair(CTL_SNAP),
            snap_gen_in: pair(CTL_SNAP + 2),
        })
    }

    fn read_stats(&self, state: &MetalBfsState) -> Result<BfsStats> {
        let st = read_stats(&state.stats);
        Ok(BfsStats {
            gen_all: st.gen_all,
            gen_in: st.gen_in,
            added: st.added,
            err: st.err,
            inv: st.inv,
        })
    }

    fn grow_table(
        &self,
        state: &mut MetalBfsState,
        to: u64,
        added: u64,
    ) -> Result<Option<(u64, f64)>> {
        let from = 1u64 << state.k;
        let fit = |res: Result<Buffer>| match res {
            Ok(buf) => Ok(Some(buf)),
            Err(e) if Self::is_capacity_error(&e) => Ok(None),
            Err(e) => Err(e),
        };
        let try_size = |s: u64| -> Result<Option<(u32, Buffer, Buffer, Buffer)>> {
            if !s.is_power_of_two() {
                return Ok(None);
            }
            let nk = s.trailing_zeros();
            if nk > MAX_SLOTS_LOG2 {
                return Ok(None);
            }
            let Some(bytes) = s.checked_mul(8).and_then(|b| usize::try_from(b).ok()) else {
                return Ok(None);
            };
            let Some(grown) = fit(self.alloc_table(bytes))? else {
                return Ok(None);
            };
            let Some(moved) = fit(self.gpu.buffer(4, "rehash count"))? else {
                return Ok(None);
            };
            let Some(bad) = fit(self.gpu.buffer(4, "rehash error"))? else {
                return Ok(None);
            };
            Ok(Some((nk, grown, moved, bad)))
        };
        let Some((to, (nk, grown, moved, bad))) = first_fit(growth_sizes(from, to), try_size)?
        else {
            return Ok(None);
        };
        let mut b = self.gpu.batch()?;
        self.zero_table(&mut b, &grown);
        let ks = [state.k, nk];
        b.dispatch(
            &self.rehash,
            &[
                Arg::Buf(&state.table),
                Arg::Buf(&grown),
                Arg::Buf(&moved),
                Arg::Buf(&bad),
                Arg::Bytes(bytes_of(&ks)),
            ],
            from,
            self.group,
        );
        let gpu_s = b.finish()?.gpu_s;
        // SAFETY: the rehash finished and nothing is queued
        let (m, e) = unsafe { (moved.slice::<u32>(1)[0], bad.slice::<u32>(1)[0]) };
        if e != 0 || u64::from(m) != added {
            bail!("growing the visited set moved {m} of {added} fingerprints (error {e})");
        }
        state.table = grown;
        state.k = nk;
        Ok(Some((to, gpu_s)))
    }

    fn grow_frontier(
        &self,
        state: &mut MetalBfsState,
        to: u64,
        cur: usize,
        n: u64,
    ) -> Result<Option<u64>> {
        let frontier = |s: u64| self.gpu.buffer(state_bytes(s, self.words)?, "frontier");
        // free the inactive frontier first so the new pair can take its memory
        state.front[1 - cur] = frontier(0)?;
        let pair = |s: u64| -> Result<Option<[Buffer; 2]>> {
            let fit = || match frontier(s) {
                Ok(b) => Ok(Some(b)),
                Err(e) if Self::is_capacity_error(&e) => Ok(None),
                Err(e) => Err(e),
            };
            let Some(a) = fit()? else { return Ok(None) };
            let Some(b) = fit()? else { return Ok(None) };
            Ok(Some([a, b]))
        };
        let Some((to, front)) = first_fit(growth_sizes(state.frontier, to), pair)? else {
            state.front[1 - cur] = frontier(state.frontier)?;
            return Ok(None);
        };
        let words = usize::try_from(n)
            .ok()
            .filter(|_| n <= state.frontier)
            .and_then(|n| n.checked_mul(self.words))
            .ok_or_else(|| eyre!("a level of {n} states past its {} frontier", state.frontier))?;
        // SAFETY: the batch that wrote `front[cur]` finished and nothing is queued, the old
        // buffer holds the level's `words` and the larger new one has room for them
        unsafe {
            front[cur]
                .slice_mut::<u64>(words)
                .copy_from_slice(state.front[cur].slice::<u64>(words));
        }
        state.front = front;
        state.frontier = to;
        Ok(Some(to))
    }

    fn resume(&self, state: &mut MetalBfsState, ctl: &BfsControl, refill: bool) -> Result<()> {
        // SAFETY: nothing is queued
        unsafe {
            if refill {
                let w = state.stats.slice_mut::<u32>(STATS_WORDS);
                w[0] = ctl.snap_gen_all as u32;
                w[1] = (ctl.snap_gen_all >> 32) as u32;
                w[2] = ctl.snap_gen_in as u32;
                w[3] = (ctl.snap_gen_in >> 32) as u32;
                w[6] &= !(ERR_TABLE_FULL as u32);
            }
            state.ctl.slice_mut::<u32>(CTL_WORDS)[CTL_STOPPED] = 0;
            state.grid.slice_mut::<u32>(3).copy_from_slice(&[
                (ctl.n as u32).div_ceil(self.group_u32.get()),
                1,
                1,
            ]);
        }
        Ok(())
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>)> {
        eval_init_states(self.gpu, self.lib, self.words, init)
    }

    fn sym_cand_cap(&self, state: &MetalBfsState) -> u64 {
        state.sym.as_ref().map_or(0, |s| s.cap)
    }

    fn sym_expand_span(
        &self,
        state: &mut MetalBfsState,
        cur: usize,
        offset: u64,
        n: u64,
    ) -> Result<SymExpandResult> {
        let sym = state
            .sym
            .as_mut()
            .ok_or_else(|| eyre!("ordered staging buffers were not allocated"))?;
        // SAFETY: no command buffer is queued on these buffers
        unsafe {
            sym.cand_len.slice_mut::<u32>(1)[0] = 0;
            sym.span_stats.slice_mut::<u32>(STATS_WORDS).fill(0);
        }
        let args = SymExpandArgs {
            base_in: offset,
            n,
            cand_cap: sym.cap,
            k: state.k,
            deadlock: u32::from(self.deadlock),
        };
        let mut b = self.gpu.batch()?;
        b.dispatch(
            &self.expand_sym,
            &[
                Arg::Buf(&state.front[cur]),
                Arg::Buf(&sym.cand),
                Arg::Buf(&sym.cand_fp),
                Arg::Buf(&sym.cand_key),
                Arg::Buf(&sym.cand_len),
                Arg::Buf(&state.table),
                Arg::Buf(&sym.span_stats),
                Arg::Bytes(bytes_of(&args)),
            ],
            n,
            self.group.min(self.expand_sym.max_threads()),
        );
        let gpu_s = b.finish()?.gpu_s;
        let st = read_stats(&sym.span_stats);
        // SAFETY: the command buffer finished
        let n_cand = u64::from(unsafe { sym.cand_len.slice::<u32>(1)[0] });
        Ok(SymExpandResult {
            n_cand,
            gen_all: st.gen_all,
            gen_in: st.gen_in,
            err: st.err,
            inv: st.inv,
            gpu_s_nanos: (gpu_s * 1e9) as u64,
        })
    }

    fn sym_read_candidates(
        &self,
        state: &MetalBfsState,
        n_cand: u64,
    ) -> Result<(Vec<u64>, Vec<u64>)> {
        let sym = state
            .sym
            .as_ref()
            .ok_or_else(|| eyre!("ordered staging buffers were not allocated"))?;
        let n = usize::try_from(n_cand)?;
        // SAFETY: the expand command buffer finished and wrote `n` entries
        Ok(unsafe {
            (
                sym.cand_fp.slice::<u64>(n).to_vec(),
                sym.cand_key.slice::<u64>(n).to_vec(),
            )
        })
    }

    fn sym_commit_winners(
        &self,
        state: &mut MetalBfsState,
        next: usize,
        base_out: u64,
        winners: &[u32],
    ) -> Result<SymCommitResult> {
        let sym = state
            .sym
            .as_mut()
            .ok_or_else(|| eyre!("ordered staging buffers were not allocated"))?;
        if winners.is_empty() {
            return Ok(SymCommitResult::default());
        }
        let need_bytes = winners.len() * 4;
        if need_bytes > sym.winners.bytes {
            sym.winners = self.gpu.buffer(need_bytes, "symmetry winners")?;
        }
        // SAFETY: no command buffer is queued on these buffers
        unsafe {
            sym.winners
                .slice_mut::<u32>(winners.len())
                .copy_from_slice(winners);
            sym.span_stats.slice_mut::<u32>(STATS_WORDS).fill(0);
        }
        let args = SymCommitArgs {
            n_win: winners.len() as u64,
            base_out,
            next_cap: state.frontier,
            k: state.k,
            pad: 0,
        };
        let mut b = self.gpu.batch()?;
        b.dispatch(
            &self.sym_commit,
            &[
                Arg::Buf(&sym.cand),
                Arg::Buf(&sym.cand_fp),
                Arg::Buf(&sym.winners),
                Arg::Buf(&state.front[next]),
                Arg::Buf(&state.table),
                Arg::Buf(&sym.span_stats),
                Arg::Bytes(bytes_of(&args)),
            ],
            winners.len() as u64,
            self.group.min(self.sym_commit.max_threads()),
        );
        let gpu_s = b.finish()?.gpu_s;
        let st = read_stats(&sym.span_stats);
        Ok(SymCommitResult {
            added: st.added,
            err: st.err,
            inv: st.inv,
            gpu_s_nanos: (gpu_s * 1e9) as u64,
        })
    }
}

/// A search as the device boundary settles it: the shared plain outcome, which only
/// `warpspec_gpu::bfs::PlainOutcome::end` decodes, beside how the run compiled
#[derive(Debug)]
pub struct Searched {
    /// The level-synchronous search's counts and stop, undecoded
    pub plain: PlainOutcome,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// How the model's binary archive served the search's pipelines
    pub archive: ArchiveUse,
    /// The dense key the table was a bitmap of, if it was one
    pub dense: Option<warpspec_gpu::dense::DenseKey>,
    /// Threads per threadgroup the kernels ran with
    pub group: NonZeroUsize,
}

/// Compiles `model` and searches its state space
///
/// A failure keeps its typed source for downcasting: `runtime::CompileError` for MSL or a
/// pipeline Metal refused, `runtime::AllocError` for a buffer it could not give,
/// `warpspec_gpu::CapacityLimit` for a typed capacity stop, else a [`SearchError`]
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    let s = searched(model, opts)?;
    let out = s.plain;
    Ok(Outcome {
        totals: out.totals,
        device: out.device,
        seconds: out.seconds,
        compile_s: s.compile_s,
        setup_s: out.setup_s,
        gpu_s: out.gpu_s,
        per_level: out.per_level,
        grows: out.table_grows,
        slots_log2: out.slots.trailing_zeros(),
        dense: s.dense,
        stop: out.stop,
        opts: Options {
            group: s.group,
            ..opts.clone()
        },
    })
}

/// `run`, keeping the shared plain outcome and typing why no outcome came: options the
/// Metal buffers cannot take, no device, kernels that would not load, or what the search
/// itself stopped on
pub fn search(model: &Model, opts: &Options) -> Result<Searched, SearchError> {
    searched(model, opts).map_err(search_error)
}

/// The one search `run` and `search` share, its failure an eyre report whose typed source
/// [`search_error`] reads
fn searched(model: &Model, opts: &Options) -> Result<Searched> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(eyre::Report::new)?;
    let range = MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2;
    if !range.contains(&opts.slots_log2) || !range.contains(&opts.max_slots_log2) {
        return Err(eyre::Report::new(SearchError::Capacity(format!(
            "the Metal visited set needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{} to 2^{}",
            opts.slots_log2, opts.max_slots_log2
        ))));
    }
    warpspec_gpu::bfs::check_frontier(
        "Metal",
        (opts.frontier, opts.max_frontier),
        Some(MAX_FRONTIER),
    )
    .map_err(eyre::Report::new)?;
    let n_init = model.init_states() as u64;
    if n_init > opts.max_frontier {
        return Err(eyre::Report::new(warpspec_gpu::CapacityLimit::new(
            warpspec_gpu::CapacityKind::FrontierOverflow,
            "frontier smaller than Init",
        )));
    }

    let gpu = Gpu::new().map_err(|e| eyre::Report::new(SearchError::Device(e.to_string())))?;
    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.source(), model.pipeline_cache())?;
    let kernel = |name: &str| gpu.kernel(&lib, name);
    let seed = kernel("ws_seed")?;
    let seed_ordered = kernel("ws_seed_ordered")?;
    let expand = kernel("ws_expand")?;
    let expand_sym = kernel("ws_expand_sym")?;
    let sym_commit = kernel("ws_sym_commit")?;
    let step = kernel("ws_step")?;
    let zero = kernel("ws_zero")?;
    let rehash = kernel("ws_rehash")?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = opts.group.min(expand.max_threads()).min(seed.max_threads());
    let group_u32 = NonZeroU32::try_from(group)
        .map_err(|e| eyre::Report::new(SearchError::Load(e.to_string())))?;

    // a dense bitmap is a fixed table of 2^k slots, 2^(k+6) bits, which no state the model
    // reaches fills; the table's smallest size may hold more bits than the model's keys
    let dense =
        warpspec_gpu::dense::plain_key(model.meta(), opts.dense, 8u64 << opts.max_slots_log2);
    let (slots_log2, max_slots_log2) = match dense {
        Some(key) => {
            let k = key.bits().saturating_sub(6).max(MIN_SLOTS_LOG2);
            (k, k)
        }
        None => (opts.slots_log2, opts.max_slots_log2),
    };
    let t_setup = Instant::now();
    let dev = MetalBfs {
        gpu: &gpu,
        lib: &lib,
        seed,
        seed_ordered,
        expand,
        expand_sym,
        sym_commit,
        step,
        zero,
        rehash,
        words: model.meta().words,
        group,
        group_u32,
        deadlock: model.meta().check_deadlock,
        dense: dense.is_some(),
        max_table_bytes: gpu.max_buffer(),
    };
    let cfg = PlainConfig {
        slots: 1u64 << slots_log2,
        max_slots: 1u64 << max_slots_log2,
        frontier: opts.frontier,
        max_frontier: opts.max_frontier,
        batch: opts.batch,
        grow_load: opts.grow_load,
        // k + 2 <= 26 <=> k <= 24 <=> slots < 1 << 25
        fourfold_below: 1 << 25,
        max_in_flight: 2,
        progress_every: PROGRESS_EVERY,
        levels: opts.levels,
        progress: opts.progress,
        log2_grows: true,
        log_post_level: true,
    };
    let plain = run_plain(&dev, model.meta(), &cfg, t_setup);
    drop(dev);
    // written back before the outcome returns, so a later run of the same program loads it
    let archive = lib.finish();
    Ok(Searched {
        plain: plain?,
        compile_s,
        archive,
        dense,
        group,
    })
}

/// Why a Metal search or tracer gave no outcome, typed by the error it raised: a stop already
/// typed, a typed capacity stop, MSL or a pipeline Metal refused (`ws_init_eval`'s too), a
/// buffer that did not fit, the model's Init evidence or checks, else the driver
pub(crate) fn search_error(e: eyre::Report) -> SearchError {
    let e = match e.downcast::<SearchError>() {
        Ok(s) => return s,
        Err(e) => e,
    };
    let e = match e.downcast::<CompileError>() {
        Ok(c) => return SearchError::Load(c.0),
        Err(e) => e,
    };
    let e = match e.downcast::<warpspec_gpu::CapacityLimit>() {
        Ok(c) => {
            return SearchError::CapacityLimit {
                kind: c.kind,
                message: c.message,
            };
        }
        Err(e) => e,
    };
    let e = match e.downcast::<AllocError>() {
        Ok(a) => return SearchError::Capacity(a.0),
        Err(e) => e,
    };
    let e = match e.downcast::<InitError>() {
        Ok(i) => return SearchError::Init(i),
        Err(e) => e,
    };
    let e = match e.downcast::<warpspec_gpu::trace::OrderedRecordError>() {
        Ok(r) => return SearchError::OrderedRecord(r),
        Err(e) => e,
    };
    match e.downcast::<ChecksRefusal>() {
        Ok(r) => SearchError::Checks(r),
        Err(e) => SearchError::Stopped(format!("{e:#}")),
    }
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

bool fingerprint(thread const State& st, thread ulong& key) {
    key = (st[0] + 1) * 0x9e3779b97f4a7c15ul;
    return true;
}
";

    fn stepper() -> Model {
        Model::raw_for_test(
            ModelMeta {
                dropped_checks: false,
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
                uses_intern: false,
                invariant_failed: false,
                pruned: Default::default(),
                init_at: Vec::new(),
                tlc_action_ids: Vec::new(),
                cursor_words: 1,
                symmetry: false,
                view: false,
                view_init_error: false,
                inv_one_code: false,
                dense_key_bits: 0,
                int_bits: 64,
            },
            STEPPER.to_string(),
        )
    }

    #[test]
    fn metal_depth_limit_stops_indirect_dispatch_without_wrapping() {
        let gpu = Gpu::new().unwrap();
        let lib = gpu.compile(&stepper().source()).unwrap();
        let step = gpu.kernel(&lib, "ws_step").unwrap();
        let next = gpu.buffer(4, "next").unwrap();
        let stats = gpu.buffer(STATS_WORDS * 4, "stats").unwrap();
        let ctl = gpu.buffer(CTL_WORDS * 4, "control").unwrap();
        let grid = gpu.buffer(12, "grid").unwrap();
        let args = StepArgs {
            grow_at: u64::MAX,
            front_at: u64::MAX,
            group: 1,
            pad: 0,
        };
        for depth in [u32::MAX - 1, u32::MAX] {
            // SAFETY: each buffer is idle and holds the indicated number of words
            unsafe {
                next.slice_mut::<u32>(1)[0] = 1;
                let control = ctl.slice_mut::<u32>(CTL_WORDS);
                control[CTL_STOPPED] = 0;
                control[CTL_DEPTH] = depth;
                grid.slice_mut::<u32>(3)[0] = 1;
            }
            let mut batch = gpu.batch().unwrap();
            batch.dispatch(
                &step,
                &[
                    Arg::Buf(&next),
                    Arg::Buf(&stats),
                    Arg::Buf(&ctl),
                    Arg::Buf(&grid),
                    Arg::Bytes(bytes_of(&args)),
                ],
                1,
                NonZeroUsize::MIN,
            );
            batch.finish().unwrap();
            // SAFETY: finish completed all writes to the control and grid buffers
            unsafe {
                let control = ctl.slice::<u32>(CTL_WORDS);
                assert_eq!(control[CTL_DEPTH], u32::MAX);
                assert_ne!(control[CTL_STOPPED], 0);
                assert_eq!(grid.slice::<u32>(3)[0], 0);
            }
        }
    }

    /// `ws_step` builds its pipeline and pauses exactly when the added counter, compared in
    /// its two 32-bit halves, reaches `grow_at`
    ///
    /// Apple's shader compiler cannot legalize a 64-bit value combined from two adjacent
    /// atomic loads, which failed the whole `ws_step` pipeline at creation
    #[test]
    fn metal_ws_step_builds_and_pauses_across_the_32_bit_boundary() {
        let gpu = Gpu::new().unwrap();
        let lib = gpu.compile(&stepper().source()).unwrap();
        let step = gpu.kernel(&lib, "ws_step").unwrap();
        let next = gpu.buffer(4, "next").unwrap();
        let stats = gpu.buffer(STATS_WORDS * 4, "stats").unwrap();
        let ctl = gpu.buffer(CTL_WORDS * 4, "control").unwrap();
        let grid = gpu.buffer(12, "grid").unwrap();
        // added in (lo, hi) words, and the pause threshold it is compared against
        for (added, grow_at, pauses) in [
            (0u64, 0u64, true),
            (0xffff_ffff, 0x1_0000_0000, false),
            (0x1_0000_0000, 0x1_0000_0000, true),
            (0x1_0000_0001, 0x1_0000_0000, true),
            (0x2_0000_0000, 0x1_ffff_ffff, true),
            (0x1_ffff_ffff, 0x2_0000_0000, false),
            (u64::MAX, u64::MAX, true),
        ] {
            let args = StepArgs {
                grow_at,
                front_at: u64::MAX,
                group: 1,
                pad: 0,
            };
            // SAFETY: each buffer is idle and holds the indicated number of words
            unsafe {
                next.slice_mut::<u32>(1)[0] = 1;
                let st = stats.slice_mut::<u32>(STATS_WORDS);
                st[4] = added as u32;
                st[5] = (added >> 32) as u32;
                let control = ctl.slice_mut::<u32>(CTL_WORDS);
                control[CTL_STOPPED] = 0;
                grid.slice_mut::<u32>(3)[0] = 1;
            }
            let mut batch = gpu.batch().unwrap();
            batch.dispatch(
                &step,
                &[
                    Arg::Buf(&next),
                    Arg::Buf(&stats),
                    Arg::Buf(&ctl),
                    Arg::Buf(&grid),
                    Arg::Bytes(bytes_of(&args)),
                ],
                1,
                NonZeroUsize::MIN,
            );
            batch.finish().unwrap();
            // SAFETY: finish completed all writes to the control and grid buffers
            unsafe {
                let control = ctl.slice::<u32>(CTL_WORDS);
                assert_eq!(
                    control[CTL_STOPPED] != 0,
                    pauses,
                    "added {added:#x}, grow_at {grow_at:#x}"
                );
                assert_eq!(grid.slice::<u32>(3)[0], u32::from(!pauses));
            }
        }
    }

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
            dense: 0,
            pad: 0,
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
            NonZeroUsize::new(32).unwrap(),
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

    /// Every failure a Metal search or tracer raises settles by its typed source, so a
    /// pipeline Metal refuses, `ws_init_eval`'s too, is a load stop and never a driver stop
    #[test]
    fn a_failure_settles_by_its_typed_source() {
        let typed = |e: eyre::Report| match search_error(e) {
            SearchError::Load(m) => format!("load: {m}"),
            SearchError::Capacity(m) => format!("capacity: {m}"),
            SearchError::CapacityLimit { kind, message } => format!("{kind:?}: {message}"),
            SearchError::Device(m) => format!("device: {m}"),
            SearchError::Stopped(m) => format!("stopped: {m}"),
            other => format!("{other:?}"),
        };
        let refused = "pipeline for ws_init_eval: refused";
        assert_eq!(
            typed(eyre::Report::new(CompileError(refused.into()))),
            format!("load: {refused}")
        );
        assert_eq!(
            typed(eyre::Report::new(AllocError("Init's states".into()))),
            "capacity: Init's states"
        );
        assert_eq!(
            typed(eyre::Report::new(warpspec_gpu::CapacityLimit::new(
                warpspec_gpu::CapacityKind::FrontierOverflow,
                "frontier smaller than Init",
            ))),
            "FrontierOverflow: frontier smaller than Init"
        );
        assert_eq!(
            typed(eyre::Report::new(SearchError::Device("no GPU".into()))),
            "device: no GPU"
        );
        assert_eq!(typed(eyre!("lost the device")), "stopped: lost the device");
        // the trace walk's records keep their typed error, as CUDA's tracer does
        let record = warpspec_gpu::trace::OrderedRecordError::Copy { at: 3 };
        assert!(matches!(
            search_error(eyre::Report::new(record)),
            SearchError::OrderedRecord(r) if r == record
        ));
    }

    #[test]
    fn invalid_frontier_bounds_take_precedence_over_init_overflow() {
        let zero = Options::fixed(MIN_SLOTS_LOG2, 0);
        assert_eq!(zero.group.get(), 256);
        assert!(matches!(
            search(&stepper(), &zero),
            Err(SearchError::Capacity(_))
        ));
        let mut opts = Options::fixed(MIN_SLOTS_LOG2, 1);
        opts.max_frontier = 0;
        assert!(matches!(
            search(&stepper(), &opts),
            Err(SearchError::Capacity(_))
        ));
    }

    /// MSL Metal will not compile stays a `CompileError` callers of `run` and
    /// `Tracer::with_run` can downcast, and a load stop for the device boundary
    #[test]
    fn msl_metal_refuses_stays_a_typed_compile_error() {
        let broken = Model::raw_for_test(stepper().meta().clone(), "not MSL".to_string());
        let opts = Options::fixed(MIN_SLOTS_LOG2, 64);
        let Err(err) = run(&broken, &opts) else {
            panic!("a search of MSL Metal refuses");
        };
        assert!(err.downcast_ref::<CompileError>().is_some(), "{err:#}");
        assert!(
            matches!(search(&broken, &opts), Err(SearchError::Load(_))),
            "a load stop"
        );
        let Err(err) = crate::trace::Tracer::with_run(&broken, crate::trace::MAX_RUN) else {
            panic!("trace kernels of MSL Metal refuses");
        };
        assert!(err.downcast_ref::<CompileError>().is_some(), "{err:#}");
        assert!(
            matches!(
                crate::trace::Tracer::open(&broken, crate::trace::MAX_RUN),
                Err(SearchError::Load(_))
            ),
            "a load stop"
        );
    }

    #[test]
    fn a_model_that_left_out_a_check_never_reaches_the_search() {
        let mut m = stepper();
        m.meta_mut_for_test().dropped_checks = true;
        let Err(err) = run(&m, &Options::fixed(MIN_SLOTS_LOG2, 64)) else {
            panic!("a verdict search of a probe's model");
        };
        assert_eq!(
            err.to_string(),
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
        );
    }

    #[test]
    fn a_model_that_leaves_out_a_check_never_reaches_sim_trace_or_liveness() {
        let mut dropped = stepper();
        dropped.meta_mut_for_test().dropped_checks = true;
        let mut skipped = stepper();
        skipped.meta_mut_for_test().pruned = warpspec_lir::meta::Pruned::Skipped;
        for (m, why) in [
            (
                dropped,
                "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it",
            ),
            (
                skipped,
                "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec",
            ),
        ] {
            let Err(err) = crate::sim::Simulator::new(&m, crate::StepRule::Successor) else {
                panic!("a simulation of a model without its checks");
            };
            assert_eq!(err.to_string(), why);
            let Err(err) = crate::trace::Tracer::new(&m) else {
                panic!("a trace of a model without its checks");
            };
            assert_eq!(err.to_string(), why);
            let live_opts = crate::live::Options {
                slots_log2: MIN_SLOTS_LOG2,
                states: 1,
                edges: 1,
                group: NonZeroUsize::new(64).unwrap(),
            };
            let Err(err) = crate::live::run(&m, &live_opts) else {
                panic!("liveness on a model without its checks");
            };
            assert_eq!(err.to_string(), why);
        }
    }

    /// A successor whose fingerprint traps has no key to look up, so every Metal pass that
    /// fingerprints stops at it and none takes it for a repeat of Init's state
    #[test]
    fn metal_stops_at_a_successor_whose_fingerprint_traps() {
        use warpspec_gpu::live::Verdict;
        use warpspec_trace::{Candidate, OrderedEnd, Target, reconstruct, reconstruct_ordered};

        let model = crate::test_support::trapped_key(false);
        let group = crate::DEFAULT_GROUP;
        let exact = run(&model, &Options::fixed(MIN_SLOTS_LOG2, 64)).expect("the exact search");
        let compact = crate::compact::Options {
            buckets: 1000,
            level_slots_log2: MIN_SLOTS_LOG2,
            chunk: 1,
            cands: 64,
            group,
            levels: false,
            spill: None,
        };
        let compact = crate::compact::run(&model, &compact).expect("the compact search");
        for (search, stop) in [("exact", exact.stop), ("compact", compact.stop)] {
            let stop = stop.unwrap_or_else(|| panic!("the {search} search passed"));
            assert_eq!(stop.err, warpspec_abi::ERR_ENCODING, "{search}");
        }
        assert_eq!(exact.totals.distinct, 1);
        // a stopped compact search reports no totals
        assert_eq!(compact.totals, Totals::default());

        let live = crate::live::Options {
            slots_log2: MIN_SLOTS_LOG2,
            states: 2,
            edges: 1,
            group,
        };
        let live = crate::live::run(&crate::test_support::trapped_key(true), &live)
            .expect("the liveness pass");
        let Verdict::Stopped(stop) = live.verdict else {
            panic!("the liveness pass answered {:?}", live.verdict);
        };
        assert_eq!(stop.err, warpspec_abi::ERR_ENCODING);

        let mut tracer = crate::trace::Tracer::new(&model).expect("the trace kernels");
        let shown = reconstruct(&mut tracer, Target::Invariant(1), 100);
        assert!(matches!(
            shown,
            Err(warpspec_trace::search::Error::Evidence(_))
        ));
        let path = reconstruct_ordered(&mut tracer, 100).expect("the ordered replay");
        assert_eq!(path.end, OrderedEnd::Successor);
        let results: Vec<_> = path.edges().map(|e| e.result.clone()).collect();
        assert_eq!(results, [Candidate::Trapped(vec![1])]);
    }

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

    /// Finite 16-state counter `0 -> 1 -> ... -> 15 -> 0` for table-growth fallback tests
    const RING16: &str = "
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;

template <typename S>
uint successors(thread const State& st, thread S& sink) {
    sink.generated();
    State t;
    t[0] = (st[0] + 1) % 16;
    sink.emit(t);
    return 1;
}

uint invariants_hold(thread const State& st) { return 0; }

bool fingerprint(thread const State& st, thread ulong& key) {
    key = (st[0] + 1) * 0x9e3779b97f4a7c15ul;
    return true;
}
";

    fn ring16() -> Model {
        let mut meta = stepper().meta().clone();
        meta.name = "ring16".into();
        meta.init = vec![0];
        meta.check_deadlock = false;
        Model::raw_for_test(meta, RING16.to_string())
    }

    fn make_metal_bfs<'g>(
        gpu: &'g Gpu,
        lib: &'g Library,
        meta: &ModelMeta,
        max_table_bytes: usize,
    ) -> MetalBfs<'g> {
        let kernel = |name: &str| gpu.kernel(lib, name).expect(name);
        let seed = kernel("ws_seed");
        let expand = kernel("ws_expand");
        let group = crate::DEFAULT_GROUP
            .min(expand.max_threads())
            .min(seed.max_threads());
        MetalBfs {
            gpu,
            lib,
            seed,
            seed_ordered: kernel("ws_seed_ordered"),
            expand,
            expand_sym: kernel("ws_expand_sym"),
            sym_commit: kernel("ws_sym_commit"),
            step: kernel("ws_step"),
            zero: kernel("ws_zero"),
            rehash: kernel("ws_rehash"),
            words: meta.words,
            group,
            group_u32: NonZeroU32::try_from(group).unwrap(),
            deadlock: meta.check_deadlock,
            dense: false,
            max_table_bytes,
        }
    }

    /// When no larger table fits, `grow_table` returns `Ok(None)` without failing or corrupting
    /// the existing table; when 4x exceeds capacity and 2x fits, it steps down cleanly to 2x;
    /// and `run_plain` caps `max_slots` and finishes with exact counts in both cases
    #[test]
    fn metal_grow_table_falls_back_on_capacity_and_steps_down_from_4x_to_2x() {
        let gpu = Gpu::new().expect("a Metal device");
        let model = ring16();
        let meta = model.meta();
        let lib = gpu.compile(&model.source()).expect("compile");
        let k0 = MIN_SLOTS_LOG2;
        let slots0 = 1u64 << k0;
        let bytes0 = usize::try_from(8u64 << k0).unwrap();

        // 1. Direct grow_table: no larger size fits -> Ok(None), table stays bit-for-bit intact
        let mut dev = make_metal_bfs(&gpu, &lib, meta, bytes0);
        let mut state = dev.init_state(slots0, 64, meta).unwrap();
        let cb = dev
            .submit_batch(&state, 0, 4, 1, false, u64::MAX, u64::MAX)
            .unwrap();
        dev.wait_batch(cb).unwrap();
        let st = dev.read_stats(&state).unwrap();
        assert_eq!(st.added, 4);
        // SAFETY: batch completed and no commands are queued on `state.table`
        let before = unsafe { state.table.slice::<u32>(2 << k0).to_vec() };
        assert!(before.iter().any(|&w| w != 0));

        assert!(
            dev.grow_table(&mut state, slots0 * 4, st.added)
                .unwrap()
                .is_none()
        );
        assert_eq!(state.k, k0);
        // SAFETY: grow_table did not touch `state.table` and nothing is queued
        let after = unsafe { state.table.slice::<u32>(2 << k0).to_vec() };
        assert_eq!(after, before);

        // 2. Direct grow_table: 4x exceeds capacity, 2x fits -> steps down to 2x and moves all keys
        dev.max_table_bytes = bytes0 * 2;
        let grown = dev
            .grow_table(&mut state, slots0 * 4, st.added)
            .unwrap()
            .expect("2x table should fit after 4x exceeds capacity");
        assert_eq!(grown.0, slots0 * 2);
        assert_eq!(state.k, k0 + 1);
        // SAFETY: rehash completed and nothing is queued on the grown table
        let nonempty = unsafe {
            state
                .table
                .slice::<u32>(2 << (k0 + 1))
                .as_chunks::<2>()
                .0
                .iter()
                .filter(|pair| pair[0] != 0)
                .count()
        };
        assert_eq!(nonempty as u64, st.added);

        // 3. End-to-end run_plain: proactive growth hits capacity -> caps max_slots and finishes
        let base_cfg = PlainConfig {
            slots: slots0,
            max_slots: slots0 * 4,
            frontier: 64,
            max_frontier: 64,
            batch: 1,
            // force proactive table growth as soon as at least 1 state is added
            grow_load: 1e-9,
            fourfold_below: 1 << 25,
            max_in_flight: 2,
            progress_every: PROGRESS_EVERY,
            levels: false,
            progress: None,
            log2_grows: true,
            log_post_level: true,
        };
        dev.max_table_bytes = bytes0;
        let capped = run_plain(&dev, meta, &base_cfg, Instant::now()).unwrap();
        assert_eq!(capped.stop, None);
        assert_eq!(
            (
                capped.totals.gen_all,
                capped.totals.distinct,
                capped.totals.depth
            ),
            (17, 16, 16)
        );
        assert_eq!(capped.slots, slots0);
        assert!(capped.table_grows.is_empty(), "{:?}", capped.table_grows);

        // 4. End-to-end run_plain: 4x exceeds capacity, 2x fits -> grows once to 2x and finishes
        dev.max_table_bytes = bytes0 * 2;
        let stepped = run_plain(&dev, meta, &base_cfg, Instant::now()).unwrap();
        assert_eq!(stepped.stop, None);
        assert_eq!(
            (
                stepped.totals.gen_all,
                stepped.totals.distinct,
                stepped.totals.depth
            ),
            (17, 16, 16)
        );
        assert_eq!(stepped.slots, slots0 * 2);
        assert_eq!(stepped.table_grows.len(), 1, "{:?}", stepped.table_grows);
        assert_eq!(stepped.table_grows[0][0], serde_json::json!(k0));
        assert_eq!(stepped.table_grows[0][1], serde_json::json!(k0 + 1));
    }
}
