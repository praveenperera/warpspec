//! `--compact`: buffers and launches behind `warpspec_gpu::compact::run_device_compact`

use std::time::Instant;

use serde_json::json;
use warpspec_gpu::compact::{CompactDevice, DeviceCompactConfig, run_device_compact};
use warpspec_gpu::launch::buffer_words;
use warpspec_gpu::{SearchError, init_pruned_stats};
use warpspec_lir::admission::{Admitted, Compact};

use crate::driver::Buffer;
use crate::search::kernels::{Commit, Gpu, Level, Ranked, SymTable};
use crate::search::{Options, R, Searched, drv_err};
use crate::{ModelMeta, cset};

/// Device-resident compact-set adapter for `warpspec_gpu::compact::run_device_compact`.
struct CudaCompact<'g> {
    gpu: &'g Gpu,
    set: Buffer,
    table: Buffer,
    cur: Buffer,
    cand: Buffer,
    next: Buffer,
    cand_len: Buffer,
    next_len: Buffer,
    stats: Buffer,
    fstats: Buffer,
    slots: u64,
    frontier: u64,
    cands: u64,
    nb: u64,
    sym: Option<Ranked>,
}

impl<'g> CudaCompact<'g> {
    fn new(
        gpu: &'g Gpu,
        slots: u64,
        frontier: u64,
        cands: u64,
        nb: u64,
        symmetry: bool,
    ) -> R<Self> {
        let w = gpu.w;
        let sym = if symmetry {
            Some(Ranked::alloc(gpu, cands)?)
        } else {
            None
        };
        let mut c = Self {
            gpu,
            set: gpu.alloc(nb, cset::WORDS)?,
            table: gpu.alloc(slots, 1)?,
            cur: gpu.alloc(frontier, w)?,
            cand: gpu.alloc(cands, w)?,
            next: gpu.alloc(frontier, w)?,
            cand_len: gpu.alloc(1, 1)?,
            next_len: gpu.alloc(1, 1)?,
            stats: gpu.alloc(5, 1)?,
            fstats: gpu.alloc(4, 1)?,
            slots,
            frontier,
            cands,
            nb,
            sym,
        };
        for b in [
            &mut c.set,
            &mut c.table,
            &mut c.cur,
            &mut c.cand,
            &mut c.next,
            &mut c.cand_len,
            &mut c.next_len,
            &mut c.stats,
            &mut c.fstats,
        ] {
            b.zero().map_err(drv_err)?;
        }
        gpu.dev.synchronize().map_err(drv_err)?;
        Ok(c)
    }
}

impl CompactDevice for CudaCompact<'_> {
    type Error = SearchError;

    fn device_name(&self) -> String {
        self.gpu.dev.name().to_string()
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn capacity_limit_error(kind: warpspec_gpu::CapacityKind, message: String) -> SearchError {
        SearchError::CapacityLimit { kind, message }
    }

    fn seed_init(&mut self, meta: &ModelMeta) -> R<()> {
        self.cur.upload(&meta.init).map_err(drv_err)?;
        self.stats
            .upload_at(3, &init_pruned_stats(meta)?)
            .map_err(drv_err)
    }

    fn expand(&mut self, seed: bool, n: u64) -> R<()> {
        self.gpu.expand(
            Level::Candidates { seed },
            &self.cur,
            n,
            &self.cand,
            &self.cand_len,
            self.cands,
            &self.table,
            self.slots,
            &self.stats,
        )
    }

    fn read_expand_header(&self) -> R<(u64, u64)> {
        let n_cand = self.cand_len.download_prefix(1).map_err(drv_err)?[0];
        let err = self.stats.download_prefix(5).map_err(drv_err)?[3];
        Ok((n_cand, err))
    }

    fn zero_next_len(&mut self) -> R<()> {
        self.next_len.zero().map_err(drv_err)
    }

    fn filter(&mut self, n_cand: u64) -> R<u64> {
        self.gpu.filter(
            &self.cand,
            n_cand,
            &self.next,
            &self.next_len,
            self.frontier,
            &self.set,
            self.nb,
            &self.fstats,
        )?;
        Ok(self.next_len.download_prefix(1).map_err(drv_err)?[0])
    }

    fn check(&mut self, n_next: u64) -> R<()> {
        self.gpu.check(&self.next, n_next, &self.stats)
    }

    fn read_stats_pair(&self) -> R<([u64; 5], [u64; 4])> {
        let st = self.stats.download_prefix(5).map_err(drv_err)?;
        let f = self.fstats.download_prefix(4).map_err(drv_err)?;
        Ok((
            [st[0], st[1], st[2], st[3], st[4]],
            [f[0], f[1], f[2], f[3]],
        ))
    }

    fn vinsert(&mut self, n_next: u64) -> R<[u64; 4]> {
        self.gpu
            .vinsert(&self.next, n_next, &self.set, self.nb, &self.fstats)?;
        let f = self.fstats.download_prefix(4).map_err(drv_err)?;
        Ok([f[0], f[1], f[2], f[3]])
    }

    fn zero_table(&mut self) -> R<()> {
        self.table.zero().map_err(drv_err)
    }

    fn synchronize(&self) -> R<()> {
        self.gpu.dev.synchronize().map_err(drv_err)
    }

    fn swap_frontiers(&mut self) -> R<()> {
        std::mem::swap(&mut self.cur, &mut self.next);
        self.cand_len.zero().map_err(drv_err)
    }

    fn eval_init(&self, init: &[u64]) -> R<(Vec<u64>, Vec<u32>)> {
        self.gpu.eval_init(init)
    }

    fn sym_seed_to_next(&mut self, n_cand: u64) -> R<()> {
        if n_cand == 0 {
            return Ok(());
        }
        let words = buffer_words(n_cand, self.gpu.w)
            .ok_or_else(|| SearchError::Stopped(format!("seed state count overflow: {n_cand}")))?;
        self.next.copy_from(&self.cand, words).map_err(drv_err)
    }

    fn sym_expand(&mut self, n: u64) -> R<()> {
        let sym = self.sym.as_ref().ok_or_else(|| {
            SearchError::Stopped("compact SYMMETRY buffers were not allocated".into())
        })?;
        self.gpu.expand_sym(
            &self.cur,
            0,
            n,
            &self.cand,
            &sym.fp,
            &sym.rank,
            &self.cand_len,
            self.cands,
            SymTable::Compact(&self.set, self.nb),
            &self.stats,
        )
    }

    fn sym_read_candidates(&self, n_cand: u64) -> R<(Vec<u64>, Vec<u64>)> {
        let sym = self.sym.as_ref().ok_or_else(|| {
            SearchError::Stopped("compact SYMMETRY buffers were not allocated".into())
        })?;
        sym.read(n_cand)
    }

    fn sym_gather_and_check(&mut self, winners: &[u32]) -> R<()> {
        let sym = self.sym.as_mut().ok_or_else(|| {
            SearchError::Stopped("compact SYMMETRY buffers were not allocated".into())
        })?;
        self.gpu.upload_winners(&mut sym.winners, winners)?;
        self.gpu.sym_commit(
            &self.cand,
            &sym.fp,
            &sym.winners,
            winners.len() as u64,
            &self.next,
            0,
            self.frontier,
            Commit::Gather,
            &self.stats,
        )
    }
}

pub(super) fn compact(
    admitted: Admitted<'_, Compact>,
    gpu: &Gpu,
    opts: &Options,
    frontier: u64,
    nb: u64,
    t_setup: Instant,
) -> R<Searched> {
    let meta = admitted.meta();
    let cands = frontier;
    if (meta.init_states() as u64) > frontier.min(cands) {
        return Err(SearchError::CapacityLimit {
            kind: warpspec_gpu::CapacityKind::FrontierOverflow,
            message: "frontier or candidate buffer smaller than Init".into(),
        });
    }
    let mut dev = CudaCompact::new(gpu, opts.slots, frontier, cands, nb, meta.symmetry)?;
    let cfg = DeviceCompactConfig {
        slots: opts.slots,
        frontier,
        cands,
        buckets: nb,
        levels: opts.levels,
        progress: opts.progress,
    };
    let out = run_device_compact(&mut dev, admitted, &cfg, t_setup)?;
    let mut extra = out.extra;
    extra["levels"] = json!(out.per_level);
    Ok(Searched {
        totals: out.totals,
        stop: out.stop,
        device: out.device,
        setup_s: out.setup_s,
        seconds: out.seconds,
        extra,
    })
}
