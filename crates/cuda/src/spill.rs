//! `--spill` on NVIDIA GPUs: thin CUDA `SpillDevice` adapter delegating the level loop and
//! spill engine to `warpspec-gpu::spill`.

use std::time::Instant;

use eyre::{Result, bail};
use serde_json::json;
use warpspec_gpu::abi::{ERR_SET_FULL, ERR_TABLE_FULL, inv_code};
use warpspec_gpu::spill::{SpanExpand, SpillAdapter, SpillDevice, SpillOutcome, run_spill};
use warpspec_store::spill::{Config, Faults, Misses, decode};

use crate::cset;
use crate::driver::Buffer;
use crate::search::{
    Defer, Gpu, Options, Progress, R, SearchError, Searched, SpillConfig, Totals, Visited, drv_err,
    finish, pack_u32s,
};
use crate::{Model, ModelMeta, Stop};

/// Extra staging buffers for deterministic SYMMETRY expansion in CUDA `--spill`.
struct SpillSymBufs {
    cand_key: Buffer,
    winners: Buffer,
    /// Tracks fingerprints already inserted into the hot tier during multi-batch `seed` levels.
    seed_seen: std::collections::HashSet<u64>,
    in_seed: bool,
}

/// CUDA buffers implementing `warpspec_gpu::spill::SpillDevice`.
struct CudaSpill<'a> {
    gpu: &'a Gpu,
    meta: &'a ModelMeta,
    g: cset::Geo,
    set: Buffer,
    table: Buffer,
    cur: Buffer,
    cand: Buffer,
    miss: Buffer,
    fps: Buffer,
    cand_len: Buffer,
    miss_len: Buffer,
    stats: Buffer,
    fstats: Buffer,
    slots: u64,
    frontier: u64,
    cands: u64,
    threads: usize,
    progress: Option<Progress>,
    sym: Option<SpillSymBufs>,
}

impl CudaSpill<'_> {
    fn check(&self, err: u64) -> Result<()> {
        if err != 0 {
            bail!("{}", self.meta.stop_message(&Stop::new(err, 0)));
        }
        Ok(())
    }
}

impl SpillDevice for CudaSpill<'_> {
    type Error = eyre::Report;

    fn words(&self) -> usize {
        self.meta.words
    }

    fn chunk(&self) -> usize {
        self.frontier as usize
    }

    fn cands(&self) -> u64 {
        self.cands
    }

    fn level_slots(&self) -> u64 {
        self.slots
    }

    fn geo(&self) -> cset::Geo {
        self.g
    }

    fn insert_batch_limit(&self) -> usize {
        self.frontier as usize
    }

    fn clear_level_table(&mut self) -> Result<()> {
        self.table.zero()?;
        Ok(())
    }

    fn expand_span(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<SpanExpand> {
        let w = self.meta.words;
        let n = (words.len() / w) as u64;
        self.cur.upload(words)?;
        self.stats.zero()?;
        self.cand_len.zero()?;

        if !seed && let Some(sym) = self.sym.as_mut() {
            if sym.in_seed {
                sym.in_seed = false;
                sym.seed_seen.clear();
                sym.seed_seen.shrink_to_fit();
            }
            self.gpu.expand_sym(
                &self.cur,
                0,
                n,
                &self.cand,
                &self.fps,
                &sym.cand_key,
                &self.cand_len,
                self.cands,
                Some((&self.set, self.g.nb)),
                true,
                &self.stats,
            )?;
            let st = self.stats.download_prefix(5)?;
            let n_cand = self.cand_len.download_prefix(1)?[0];
            let overflowed = n_cand > self.cands
                || st[3] & (warpspec_gpu::abi::ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0;
            if !overflowed && n_cand > 0 {
                let k = usize::try_from(n_cand)?;
                let fps = self.fps.download_prefix(k)?;
                let keys = sym.cand_key.download_prefix(k)?;
                let winners = warpspec_gpu::symmetry::select_winners(&fps, &keys);
                let n_win = winners.len();
                if n_win > 0 {
                    let packed = pack_u32s(&winners);
                    if packed.len() > sym.winners.len() {
                        sym.winners = self.gpu.alloc(packed.len() as u64, 1)?;
                    }
                    sym.winners.upload(&packed)?;
                    self.gpu.sym_commit(
                        &self.cand,
                        &self.fps,
                        &sym.winners,
                        n_win as u64,
                        &self.miss,
                        0,
                        self.cands,
                        None,
                        &self.stats,
                        Defer::Invariants,
                    )?;
                    let at = out.words.len();
                    out.words.resize(at + n_win * w, 0);
                    self.miss.download(&mut out.words[at..])?;
                    out.fps.reserve(n_win);
                    for &idx in &winners {
                        out.fps.push(fps[idx as usize]);
                    }
                }
            }
            return Ok(SpanExpand {
                n_cand,
                gen_all: st[0],
                gen_in: st[1],
                added: 0,
                err: st[3],
                inv: inv_code(st[4]),
                misses_collected: !overflowed,
            });
        }

        self.gpu.expand(
            seed,
            &self.cur,
            n,
            &self.cand,
            &self.cand_len,
            self.cands,
            &self.table,
            self.slots,
            &self.stats,
            None,
            Defer::Invariants,
            Visited::Hashed,
        )?;
        let st = self.stats.download_prefix(5)?;
        let n_cand = self.cand_len.download_prefix(1)?[0];
        if seed && let Some(sym) = self.sym.as_mut() {
            sym.in_seed = true;
            let overflowed = n_cand > self.cands
                || st[3] & (warpspec_gpu::abi::ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0;
            if !overflowed && n_cand > 0 {
                // `ws_seed` wrote candidates in exact Init order; preserve that order instead
                // of scrambling via parallel `ws_filter`.
                self.gpu.fingerprints(&self.cand, n_cand, &self.fps)?;
                let k = usize::try_from(n_cand)?;
                let cand_words = self.cand.download_prefix(k * w)?;
                let cand_fps = self.fps.download_prefix(k)?;
                for (i, &fp) in cand_fps.iter().enumerate() {
                    if !sym.seed_seen.contains(&fp) {
                        out.words.extend_from_slice(&cand_words[i * w..(i + 1) * w]);
                        out.fps.push(fp);
                    }
                }
            }
            return Ok(SpanExpand {
                n_cand,
                gen_all: st[0],
                gen_in: st[1],
                added: st[2],
                err: st[3],
                inv: inv_code(st[4]),
                misses_collected: !overflowed,
            });
        }
        Ok(SpanExpand {
            n_cand,
            gen_all: st[0],
            gen_in: st[1],
            added: st[2],
            err: st[3],
            inv: inv_code(st[4]),
            misses_collected: false,
        })
    }

    fn filter_misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<()> {
        if n_cand == 0 {
            return Ok(());
        }
        let w = self.meta.words;
        self.miss_len.zero()?;
        self.fstats.zero()?;
        self.gpu.filter(
            &self.cand,
            n_cand,
            &self.miss,
            &self.miss_len,
            self.cands,
            &self.set,
            self.g.nb,
            &self.fstats,
        )?;
        let n_miss = self.miss_len.download_prefix(1)?[0];
        self.check(self.fstats.download_prefix(4)?[3])?;
        self.gpu.fingerprints(&self.miss, n_miss, &self.fps)?;
        let (at, k) = (out.words.len(), n_miss as usize);
        out.words.resize(at + k * w, 0);
        self.miss.download(&mut out.words[at..])?;
        let at = out.fps.len();
        out.fps.resize(at + k, 0);
        self.fps.download(&mut out.fps[at..])?;
        Ok(())
    }

    fn check_chunk(&mut self, words: &[u64]) -> Result<Faults> {
        let w = self.meta.words;
        self.cur.upload(words)?;
        self.stats.zero()?;
        self.gpu
            .check(&self.cur, (words.len() / w) as u64, &self.stats)?;
        let st = self.stats.download_prefix(5)?;
        Ok(Faults {
            err: st[3],
            inv: inv_code(st[4]),
        })
    }

    fn insert_batch(&mut self, words: &[u64], fps: &[u64]) -> Result<u64> {
        let w = self.meta.words;
        let n = (words.len() / w) as u64;
        if let Some(sym) = self.sym.as_mut()
            && sym.in_seed
        {
            sym.seed_seen.extend(fps.iter().copied());
        }
        self.cur.upload(words)?;
        self.fstats.zero()?;
        self.gpu
            .vinsert(&self.cur, n, &self.set, self.g.nb, &self.fstats)?;
        let f = self.fstats.download_prefix(4)?;
        self.check(f[3] & !ERR_SET_FULL)?;
        Ok(f[0])
    }

    fn flush_hot_buckets(
        &mut self,
        piece: u64,
        f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
    ) -> Result<()> {
        let g = self.g;
        let step = (piece / g.per as u64).max(1);
        let mut buf = Vec::new();
        let mut j = 0;
        while j < g.nb {
            let n = step.min(g.nb - j);
            buf.resize(n as usize * cset::WORDS, 0);
            self.set.download_at(j as usize * cset::WORDS, &mut buf)?;
            let words = &buf;
            let keys = decode(
                &g,
                j,
                n,
                |k| std::array::from_fn(|i| words[(k - j) as usize * cset::WORDS + i]),
                self.threads,
            );
            f(keys)?;
            j += n;
        }
        self.set.zero()?;
        Ok(())
    }

    fn progress(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        if let Some(p) = self.progress {
            p(depth, generated, distinct, queue);
        }
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>)> {
        Ok(self.gpu.eval_init(init)?)
    }
}

/// The compact search with the spill tier `cfg` behind its compact set of `nb` buckets.
pub(crate) fn run(
    model: &Model,
    gpu: Gpu,
    opts: &Options,
    frontier: u64,
    tier: (u64, &SpillConfig),
    t_setup: Instant,
    device: String,
) -> R<Searched> {
    let (nb, cfg) = tier;
    let (w, m) = (model.meta().words, model.meta());
    let slots = opts.slots;
    let cands = frontier;
    let threads = opts.threads.max(1);
    let sym = if m.symmetry {
        Some(SpillSymBufs {
            cand_key: gpu.alloc(cands, 1)?,
            winners: gpu.alloc(cands.div_ceil(2), 1)?,
            seed_seen: std::collections::HashSet::new(),
            in_seed: false,
        })
    } else {
        None
    };
    let mut dev = CudaSpill {
        gpu: &gpu,
        meta: m,
        g: cset::Geo::new(nb),
        set: gpu.alloc(nb, cset::WORDS)?,
        table: gpu.alloc(slots, 1)?,
        cur: gpu.alloc(frontier, w)?,
        cand: gpu.alloc(cands, w)?,
        miss: gpu.alloc(cands, w)?,
        fps: gpu.alloc(cands, 1)?,
        cand_len: gpu.alloc(1, 1)?,
        miss_len: gpu.alloc(1, 1)?,
        stats: gpu.alloc(5, 1)?,
        fstats: gpu.alloc(4, 1)?,
        slots,
        frontier,
        cands,
        threads,
        progress: opts.progress,
        sym,
    };
    for b in [
        &mut dev.set,
        &mut dev.table,
        &mut dev.cand_len,
        &mut dev.miss_len,
        &mut dev.stats,
        &mut dev.fstats,
    ] {
        b.zero().map_err(drv_err)?;
    }
    gpu.dev.synchronize().map_err(drv_err)?;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let g = dev.g;
    let compact = warpspec_gpu::compact::compact_report(g, None);
    let config = Config {
        dir: cfg.dir.clone(),
        ram: cfg.ram,
    };
    let mut adapter = SpillAdapter::new(dev);
    let start = Instant::now();
    match run_spill(&mut adapter, m, &config, threads, opts.levels) {
        Ok(SpillOutcome::Done { totals, spill }) => {
            let extra = json!({
                "level_slots": slots,
                "candidates": cands,
                "compact": compact,
                "spill": spill,
            });
            Ok(finish(
                totals,
                None,
                device,
                setup_s,
                start,
                Vec::new(),
                extra,
            ))
        }
        Ok(SpillOutcome::Stopped(stop)) => {
            let extra = json!({"level_slots": slots, "candidates": cands, "compact": compact});
            Ok(finish(
                Totals::default(),
                Some(stop),
                device,
                setup_s,
                start,
                Vec::new(),
                extra,
            ))
        }
        Ok(SpillOutcome::SpanLimit(limit)) => {
            let err = match limit {
                warpspec_gpu::Limit::Span(warpspec_gpu::Full::LevelTable) => ERR_TABLE_FULL,
                warpspec_gpu::Limit::Span(warpspec_gpu::Full::Candidates) => {
                    warpspec_gpu::abi::ERR_FRONTIER_FULL
                }
                warpspec_gpu::Limit::SetFull { .. } => warpspec_gpu::abi::ERR_SET_FULL,
            };
            let extra = json!({"level_slots": slots, "candidates": cands, "compact": compact});
            Ok(finish(
                Totals::default(),
                Some(Stop::new(err, 0)),
                device,
                setup_s,
                start,
                Vec::new(),
                extra,
            ))
        }
        Err(e) => {
            if let Some(limit) = e.downcast_ref::<warpspec_gpu::Limit>() {
                let raw = limit.to_string();
                return Err(SearchError::CapacityLimit {
                    kind: limit.capacity_kind(),
                    message: raw
                        .strip_prefix("checker error: ")
                        .unwrap_or(&raw)
                        .to_string(),
                });
            }
            if let Some(limit) = e.downcast_ref::<warpspec_gpu::CapacityLimit>() {
                return Err(SearchError::CapacityLimit {
                    kind: limit.kind,
                    message: limit.message.clone(),
                });
            }
            Err(SearchError::Stopped(format!("{e:#}")))
        }
    }
}
