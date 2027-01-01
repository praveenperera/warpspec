//! Buffers and dispatches behind `warpspec_gpu::bfs`, which decides when to grow, refill,
//! restart and stop

use std::num::{NonZeroU32, NonZeroUsize};

use eyre::{Result, bail, eyre};
use warpspec_gpu::abi::{ERR_TABLE_FULL, inv_key};
use warpspec_gpu::bfs::{
    BfsControl, BfsDevice, BfsStats, MIN_SYM_CANDS, SymCommitResult, SymExpandResult, first_fit,
    growth_sizes,
};
use warpspec_gpu::launch::buffer_words;
use warpspec_gpu::{SearchError, init_pruned_stop};
use warpspec_lir::meta::ModelMeta;

use crate::MAX_SLOTS_LOG2;
use crate::bfs::args::{
    Args, CTL_DEPTH, CTL_N, CTL_SNAP, CTL_STOPPED, CTL_WIDEST, CTL_WORDS, STATS_WORDS, StepArgs,
    SymCommitArgs, SymExpandArgs, bytes_of, read_stats,
};
use crate::runtime::{AllocError, Arg, Batch, Buffer, Gpu, InFlight, Kernel, Library};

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
    buffer_words(n, words)
        .map(|w| w * 8)
        .ok_or_else(|| eyre!("a buffer of {n} states of {words} words doesn't fit in memory"))
}

pub(super) struct MetalBfs<'g> {
    pub(super) gpu: &'g Gpu,
    pub(super) lib: &'g Library,
    pub(super) seed: Kernel,
    pub(super) seed_ordered: Kernel,
    pub(super) expand: Kernel,
    pub(super) expand_sym: Kernel,
    pub(super) sym_commit: Kernel,
    pub(super) step: Kernel,
    pub(super) zero: Kernel,
    pub(super) rehash: Kernel,
    pub(super) words: usize,
    pub(super) group: NonZeroUsize,
    pub(super) group_u32: NonZeroU32,
    pub(super) deadlock: bool,
    /// Whether the table is a dense bitmap keyed by the state's one word
    pub(super) dense: bool,
    /// Maximum visited-set buffer size in bytes (the GPU's `max_buffer()` in production)
    pub(super) max_table_bytes: usize,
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

pub(super) struct MetalBfsState {
    front: [Buffer; 2],
    pub(super) table: Buffer,
    next_len: Buffer,
    stats: Buffer,
    ctl: Buffer,
    grid: Buffer,
    pub(super) k: u32,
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
        let words = buffer_words(n, self.words)
            .filter(|_| n <= state.frontier)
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
