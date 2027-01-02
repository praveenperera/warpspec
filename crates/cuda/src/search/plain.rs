//! The plain search: buffers and launches behind `warpspec_gpu::bfs`, which decides when to
//! grow, refill, restart and stop

use std::time::{Duration, Instant};

use serde_json::json;
use warpspec_gpu::abi::{ERR_TABLE_FULL, inv_code};
use warpspec_gpu::bfs::{
    BfsControl, BfsDevice, BfsStats, MIN_SYM_CANDS, PlainConfig, PlainOutcome, SymCommitResult,
    SymExpandResult, first_fit, growth_sizes, run_plain,
};
use warpspec_gpu::launch::buffer_words;
use warpspec_gpu::{SearchError, init_pruned_stats};
use warpspec_lir::admission::{Admitted, Search};
use warpspec_ptx::abi::{CTL_DEPTH, CTL_N, CTL_SNAP, CTL_STOPPED, CTL_WIDEST, CTL_WORDS};

use crate::ModelMeta;
use crate::driver::Buffer;
use crate::search::kernels::{Commit, Gpu, Level, Ranked, SymTable, Visited};
use crate::search::{Options, R, Searched, drv_err};

/// Staging buffers allocated only when `meta.needs_ordered_representatives()` is true for
/// deterministic parent-order tie-breaking in plain BFS.
struct SymBufs {
    cand: Buffer,
    ranked: Ranked,
    cand_len: Buffer,
    span_stats: Buffer,
    cap: u64,
}

/// Buffers held by one CUDA plain BFS session.
struct PlainState {
    front: [Buffer; 2],
    table: Buffer,
    next_len: Buffer,
    stats: Buffer,
    ctl: Buffer,
    slots: u64,
    frontier: u64,
    sym: Option<SymBufs>,
}

/// Private adapter so `BfsDevice` associated types stay internal to `warpspec-cuda`, with what
/// the plain search's table is
struct CudaBfs<'g>(&'g Gpu, Visited);

impl BfsDevice for CudaBfs<'_> {
    type State = PlainState;
    type InFlight = ();
    type Error = SearchError;

    fn device_name(&self) -> String {
        self.0.dev.name().to_string()
    }

    fn is_capacity_error(err: &SearchError) -> bool {
        matches!(err, SearchError::Capacity(_))
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn capacity_limit_error(kind: warpspec_gpu::CapacityKind, message: String) -> SearchError {
        SearchError::CapacityLimit { kind, message }
    }

    fn init_state(&self, slots: u64, frontier: u64, meta: &ModelMeta) -> R<PlainState> {
        let sym = if meta.needs_ordered_representatives() {
            let cap = frontier.max(MIN_SYM_CANDS).min(u64::from(u32::MAX));
            let mut sb = SymBufs {
                cand: self.0.alloc(cap, self.0.w)?,
                ranked: Ranked::alloc(self.0, cap)?,
                cand_len: self.0.alloc(1, 1)?,
                span_stats: self.0.alloc(5, 1)?,
                cap,
            };
            sb.cand_len.zero().map_err(drv_err)?;
            sb.span_stats.zero().map_err(drv_err)?;
            Some(sb)
        } else {
            None
        };
        let mut p = PlainState {
            front: [
                self.0.alloc(frontier, self.0.w)?,
                self.0.alloc(frontier, self.0.w)?,
            ],
            table: self.0.alloc(slots, 1)?,
            next_len: self.0.alloc(1, 1)?,
            stats: self.0.alloc(5, 1)?,
            ctl: self.0.alloc(CTL_WORDS as u64, 1)?,
            slots,
            frontier,
            sym,
        };
        for b in [&mut p.table, &mut p.next_len, &mut p.stats, &mut p.ctl] {
            b.zero().map_err(drv_err)?;
        }
        p.front[0].upload(&meta.init).map_err(drv_err)?;
        p.stats
            .upload_at(3, &init_pruned_stats(meta)?)
            .map_err(drv_err)?;
        self.0.dev.synchronize().map_err(drv_err)?;
        Ok(p)
    }

    fn submit_batch(
        &self,
        state: &PlainState,
        first_level: u64,
        count: u64,
        n_init: u64,
        ordered: bool,
        grow_at: u64,
        front_at: u64,
    ) -> R<()> {
        for level in first_level..first_level + count {
            if level == 0 && ordered && !self.0.seeds_in_order() {
                return Err(SearchError::Load(
                    "ws_seed was not compiled for ordered seeding".into(),
                ));
            }
            let cur = &state.front[(level % 2) as usize];
            let next = &state.front[((level + 1) % 2) as usize];
            let (mode, n) = if level == 0 {
                (Level::Seed(self.1), n_init)
            } else {
                (Level::Next(self.1, &state.ctl), state.frontier)
            };
            self.0.expand(
                mode,
                cur,
                n,
                next,
                &state.next_len,
                state.frontier,
                &state.table,
                state.slots,
                &state.stats,
            )?;
            self.0
                .step(&state.next_len, &state.stats, &state.ctl, grow_at, front_at)?;
        }
        Ok(())
    }

    fn wait_batch(&self, _inflight: ()) -> R<f64> {
        Ok(0.0)
    }

    fn poll_stopped(&self, state: &PlainState) -> R<bool> {
        Ok(self.read_control(state)?.stopped != 0)
    }

    fn read_control(&self, state: &PlainState) -> R<BfsControl> {
        let c = state.ctl.download_prefix(CTL_WORDS).map_err(drv_err)?;
        Ok(BfsControl {
            n: c[CTL_N],
            stopped: c[CTL_STOPPED],
            depth: c[CTL_DEPTH],
            widest: c[CTL_WIDEST],
            snap_gen_all: c[CTL_SNAP],
            snap_gen_in: c[CTL_SNAP + 1],
        })
    }

    fn read_stats(&self, state: &PlainState) -> R<BfsStats> {
        let st = state.stats.download_prefix(5).map_err(drv_err)?;
        Ok(BfsStats {
            gen_all: st[0],
            gen_in: st[1],
            added: st[2],
            err: st[3],
            inv: inv_code(st[4]),
        })
    }

    fn read_progress_counts(&self, state: &PlainState, ctl: &BfsControl) -> R<(u64, u64)> {
        let distinct = state.stats.download_prefix(3).map_err(drv_err)?[2];
        Ok((ctl.snap_gen_all, distinct))
    }

    fn grow_table(&self, state: &mut PlainState, to: u64, added: u64) -> R<Option<(u64, f64)>> {
        let fit = first_fit(growth_sizes(state.slots, to), |s| self.0.try_alloc(s, 1))?;
        let Some((to, mut grown)) = fit else {
            return Ok(None);
        };
        grown.zero().map_err(drv_err)?;
        let mut moved = self.0.alloc(4, 1)?;
        moved.zero().map_err(drv_err)?;
        self.0
            .rehash(&state.table, state.slots, &grown, to, &moved)?;
        let m = moved.download_prefix(4).map_err(drv_err)?;
        if m != [added, 0, 0, 0] {
            return Err(SearchError::Stopped(format!(
                "checker error: growing the visited set from {} to {to} slots moved {} of {added} fingerprints ({} already there, error bits {})",
                state.slots, m[0], m[1], m[3]
            )));
        }
        state.table = grown;
        state.slots = to;
        Ok(Some((to, 0.0)))
    }

    fn grow_frontier(&self, state: &mut PlainState, to: u64, cur: usize, n: u64) -> R<Option<u64>> {
        let w = self.0.w;
        // Free the inactive frontier first so the new pair can reuse its memory.
        state.front[1 - cur] = self.0.alloc(1, w)?;
        let pair = |s| -> R<Option<[Buffer; 2]>> {
            Ok(match (self.0.try_alloc(s, w)?, self.0.try_alloc(s, w)?) {
                (Some(a), Some(b)) => Some([a, b]),
                _ => None,
            })
        };
        let Some((to, mut front)) = first_fit(growth_sizes(state.frontier, to), pair)? else {
            state.front[1 - cur] = self.0.alloc(state.frontier, w)?;
            return Ok(None);
        };
        let words = buffer_words(n, w)
            .ok_or_else(|| SearchError::Stopped(format!("a level of {n} states")))?;
        front[cur]
            .copy_from(&state.front[cur], words)
            .map_err(drv_err)?;
        state.front = front;
        state.frontier = to;
        Ok(Some(to))
    }

    fn resume(&self, state: &mut PlainState, ctl: &BfsControl, refill: bool) -> R<()> {
        if refill {
            state
                .stats
                .upload_at(0, &[ctl.snap_gen_all, ctl.snap_gen_in])
                .map_err(drv_err)?;
            let err = state.stats.download_prefix(4).map_err(drv_err)?[3];
            state
                .stats
                .upload_at(3, &[err & !ERR_TABLE_FULL])
                .map_err(drv_err)?;
        }
        state.ctl.upload_at(CTL_STOPPED, &[0]).map_err(drv_err)
    }

    fn eval_init(&self, init: &[u64]) -> R<(Vec<u64>, Vec<u32>)> {
        self.0.eval_init(init)
    }

    fn sym_cand_cap(&self, state: &PlainState) -> u64 {
        state.sym.as_ref().map_or(0, |s| s.cap)
    }

    fn sym_expand_span(
        &self,
        state: &mut PlainState,
        cur: usize,
        offset: u64,
        n: u64,
    ) -> R<SymExpandResult> {
        let sym = state.sym.as_mut().ok_or_else(|| {
            SearchError::Stopped("ordered staging buffers were not allocated".into())
        })?;
        sym.cand_len.zero().map_err(drv_err)?;
        sym.span_stats.zero().map_err(drv_err)?;
        self.0.expand_sym(
            &state.front[cur],
            offset,
            n,
            &sym.cand,
            &sym.ranked.fp,
            &sym.ranked.rank,
            &sym.cand_len,
            sym.cap,
            SymTable::Plain(&state.table, state.slots),
            &sym.span_stats,
        )?;
        let n_cand = sym.cand_len.download_prefix(1).map_err(drv_err)?[0];
        let st = sym.span_stats.download_prefix(5).map_err(drv_err)?;
        Ok(SymExpandResult {
            n_cand,
            gen_all: st[0],
            gen_in: st[1],
            err: st[3],
            inv: inv_code(st[4]),
            gpu_s_nanos: 0,
        })
    }

    fn sym_read_candidates(&self, state: &PlainState, n_cand: u64) -> R<(Vec<u64>, Vec<u64>)> {
        let sym = state.sym.as_ref().ok_or_else(|| {
            SearchError::Stopped("ordered staging buffers were not allocated".into())
        })?;
        sym.ranked.read(n_cand)
    }

    fn sym_commit_winners(
        &self,
        state: &mut PlainState,
        next: usize,
        base_out: u64,
        winners: &[u32],
    ) -> R<SymCommitResult> {
        let sym = state.sym.as_mut().ok_or_else(|| {
            SearchError::Stopped("ordered staging buffers were not allocated".into())
        })?;
        self.0.upload_winners(&mut sym.ranked.winners, winners)?;
        sym.span_stats.zero().map_err(drv_err)?;
        self.0.sym_commit(
            &sym.cand,
            &sym.ranked.fp,
            &sym.ranked.winners,
            winners.len() as u64,
            &state.front[next],
            base_out,
            state.frontier,
            Commit::Insert(&state.table, state.slots),
            &sym.span_stats,
        )?;
        let st = sym.span_stats.download_prefix(5).map_err(drv_err)?;
        Ok(SymCommitResult {
            added: st[2],
            err: st[3],
            inv: inv_code(st[4]),
            gpu_s_nanos: 0,
        })
    }
}

pub(super) fn plain(
    admitted: Admitted<'_, Search>,
    gpu: &Gpu,
    opts: &Options,
    frontier: u64,
    t_setup: Instant,
) -> R<(PlainOutcome, Option<warpspec_gpu::dense::DenseKey>)> {
    // a dense bitmap is a fixed table of its words, which no state the model reaches fills
    let dense = warpspec_gpu::dense::plain_key(
        admitted.meta(),
        opts.dense,
        opts.max_slots.saturating_mul(8),
    );
    let (slots, max_slots, visited) = match dense {
        Some(key) => (key.words(), key.words(), Visited::Dense),
        None => (opts.slots, opts.max_slots, Visited::Hashed),
    };
    let cfg = PlainConfig {
        slots,
        max_slots,
        frontier,
        max_frontier: opts.max_frontier,
        batch: opts.batch,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: opts.levels,
        progress: opts.progress,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&CudaBfs(gpu, visited), admitted, &cfg, t_setup)?;
    Ok((out, dense))
}

pub(super) fn summarize(
    out: PlainOutcome,
    dense: Option<warpspec_gpu::dense::DenseKey>,
) -> Searched {
    let mut extra = json!({
        "slots": out.slots,
        "dense": dense.map(|k| json!({"bits": k.bits(), "bytes": k.bytes()})),
        "frontier": out.frontier,
        "table_grows": out.table_grows,
        "frontier_grows": out.frontier_grows,
        "frontier_restarts": out.frontier_restarts,
    });
    extra["levels"] = json!(out.per_level);
    Searched {
        totals: out.totals,
        stop: out.stop,
        device: out.device,
        setup_s: out.setup_s,
        seconds: out.seconds,
        extra,
    }
}
