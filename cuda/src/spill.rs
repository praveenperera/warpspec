//! `--spill` on the GPU: the spill tier shared with the per-spec runner (model/spill.rs), whose
//! level loop drives the compact search's kernels through this engine. The tier keys runs by
//! fingerprint, which this crate cannot compute on the host (it has no Rust model), so the
//! misses' fingerprints come from the `ws_fingerprints` kernel beside their states. Device
//! memory is fixed by `--compact`, `--slots` and `--frontier`, whatever the level width

use std::cell::Cell;
use std::time::Instant;

use serde_json::json;

use crate::cset;
use crate::driver::Buffer;
use crate::eyre::{Result, bail};
use crate::search::{
    Defer, ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL,
    ERR_TABLE_FULL, Gpu, Options, R, SearchError, Searched, SpillConfig, Totals, finish, inv_code,
};
use crate::{Model, ModelMeta, Stop};

// the tier's checkpoint traits serve the per-spec runner's --checkpoint, which this backend
// does not offer
// host/'s formatting, which rustfmt leaves to it
#[rustfmt::skip]
#[path = "../../model/spill.rs"]
#[allow(dead_code)]
mod tier;

use tier::{
    Config, Counts, Engine, Expanded, Faults, Misses, Overflowed, SeedChecks, Shape, decode,
};

/// The device side of the tier: the hot tier (the compact set), the level table, and the
/// chunk, candidate and miss buffers
struct Cuda<'a> {
    gpu: &'a Gpu,
    meta: &'a ModelMeta,
    g: cset::Geo,
    set: Buffer,
    table: Buffer,
    /// A frontier chunk going in, or a batch of new states for the insert kernel
    cur: Buffer,
    cand: Buffer,
    /// The candidates the hot tier lacks, and their fingerprints
    miss: Buffer,
    fps: Buffer,
    cand_len: Buffer,
    miss_len: Buffer,
    /// [generated, generated in model, level-table keys added, error bits, failed invariant]
    stats: Buffer,
    fstats: Buffer,
    slots: u64,
    frontier: u64,
    cands: u64,
    /// Level-table keys added since it was last cleared
    fill: u64,
    /// Current level depth (0 for Init)
    depth: u64,
    threads: usize,
    progress: Option<crate::search::Progress>,
}

impl Cuda<'_> {
    fn clear_table(&mut self) -> Result<()> {
        self.table.zero()?;
        self.fill = 0;
        Ok(())
    }

    /// Appends to `out` those of the first `n_cand` candidates the hot tier lacks, with their
    /// fingerprints
    fn misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<()> {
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

    /// Stops on error bits a kernel set that no state's verdict explains, such as a full
    /// buffer
    fn check(&self, err: u64) -> Result<()> {
        if err != 0 {
            bail!("{}", self.meta.stop_message(&Stop::new(err, 0)));
        }
        Ok(())
    }
}

impl Engine for Cuda<'_> {
    fn chunk(&self) -> usize {
        self.frontier as usize
    }

    fn progress(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        if let Some(p) = self.progress {
            p(depth, generated, distinct, queue);
        }
    }

    fn geo(&self) -> cset::Geo {
        self.g
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
        let w = self.meta.words;
        let n = (words.len() / w) as u64;
        if n > self.frontier {
            bail!("a chunk of {n} states is over --frontier {}", self.frontier);
        }
        self.cur.upload(words)?;
        // counts are per chunk, so a chunk that overflows and runs again counts once
        self.stats.zero()?;
        self.cand_len.zero()?;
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
        )?;
        let st = self.stats.download_prefix(5)?;
        let n_cand = self.cand_len.download_prefix(1)?[0];
        if n_cand > self.cands || st[3] & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0 {
            // the kernels added keys to the level table for candidates they could not keep
            let stale = self.fill > 0;
            self.clear_table()?;
            if stale && st[3] & ERR_TABLE_FULL != 0 {
                // earlier spans' keys took the room, so the span may fit the empty table
                return self.expand(words, seed, out);
            }
            if n == 1 {
                // a state that cannot run in parts ends the run, and the successors the buffer
                // kept go to the tier as misses, whose failed invariants outrank the overflow
                self.misses(n_cand.min(self.cands), out)?;
            }
            // the kernels keep no order among a state's successors, so every error is one
            // found before the overflow
            return Ok(Expanded::Overflow(Overflowed {
                before: Faults {
                    err: st[3] & (ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT),
                    inv: inv_code(st[4]),
                },
                after: Faults::default(),
            }));
        }

        // stats[2] counts the keys the expansion added to the level table
        self.fill += st[2];
        let c = Counts {
            gen_all: st[0],
            gen_in: st[1],
            expand: Faults {
                err: st[3],
                inv: inv_code(st[4]),
            },
            reached: Faults::default(),
            late: Faults::default(),
        };
        self.misses(n_cand, out)?;

        if self.fill > self.slots / 2 {
            self.clear_table()?;
        }
        Ok(Expanded::Done(c))
    }

    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        let w = self.meta.words;
        let mut faults = Faults::default();
        for piece in words.chunks(self.frontier as usize * w) {
            self.cur.upload(piece)?;
            self.stats.zero()?;
            self.gpu
                .check(&self.cur, (piece.len() / w) as u64, &self.stats)?;
            let st = self.stats.download_prefix(5)?;
            faults.add(Faults {
                err: st[3],
                inv: inv_code(st[4]),
            });
        }
        Ok(faults)
    }

    fn checks_new(&self) -> bool {
        true
    }

    fn begin_level(&mut self, depth: u64) {
        self.depth = depth;
    }

    fn end_level(&mut self) -> Result<()> {
        self.clear_table()
    }

    fn insert(&mut self, words: &[u64], _fps: &[u64]) -> Result<u64> {
        let w = self.meta.words;
        let mut lost = 0;
        for piece in words.chunks(self.frontier as usize * w) {
            let n = (piece.len() / w) as u64;
            self.cur.upload(piece)?;
            self.fstats.zero()?;
            self.gpu
                .vinsert(&self.cur, n, &self.set, self.g.nb, &self.fstats)?;
            let f = self.fstats.download_prefix(4)?;
            self.check(f[3] & !ERR_SET_FULL)?;
            lost += f[0];
        }
        Ok(lost)
    }

    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
        let g = self.g;
        let step = (piece / g.per as u64).max(1);
        let mut buf = Vec::new();
        let mut j = 0;
        while j < g.nb {
            let n = step.min(g.nb - j);
            buf.resize(n as usize * cset::WORDS, 0);
            // whole buckets in one sequential copy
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
}

/// The compact search with the spill tier `cfg` behind its compact set of `nb` buckets
/// (`tier`), and frontier buffers of `frontier` states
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
    let (w, m) = (model.meta.words, &model.meta);
    let slots = opts.slots;
    // the runner sizes the candidate and miss buffers as the frontier unless told otherwise
    let cands = frontier;
    // host threads the tier sorts, decodes and merges with
    let threads = opts.threads.max(1);
    let mut eng = Cuda {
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
        fill: 0,
        depth: 0,
        threads,
        progress: opts.progress,
    };
    for b in [
        &mut eng.set,
        &mut eng.table,
        &mut eng.cand_len,
        &mut eng.miss_len,
        &mut eng.stats,
        &mut eng.fstats,
    ] {
        b.zero()?;
    }
    gpu.dev.synchronize()?;
    let setup_s = t_setup.elapsed().as_secs_f64();

    // the tier reports a level's failures through check, as an error; the stop is kept so it
    // becomes the search's verdict rather than a failure of the search
    let stop = Cell::new(None);
    let check = |err: u64, inv: u32| -> Result<()> {
        if err == 0 {
            return Ok(());
        }
        let s = Stop::new(err, inv);
        let msg = m.stop_message(&s);
        stop.set(Some(s));
        bail!("{msg}")
    };
    let shape = Shape {
        w,
        init: &m.init,
        init_generated: m.init_generated,
        check: &check,
        table_full: ERR_TABLE_FULL,
        orbits: m.symmetry,
        // the kernels check Init's states as they seed them
        seed_checks: SeedChecks::Check,
        // what Init's pruned states fail, which no kernel sees, folded into the seed level so
        // they count even when the CONSTRAINT keeps no initial state
        init_faults: {
            let [err, key] = crate::search::init_pruned_stats(m);
            Faults {
                err,
                inv: inv_code(key),
            }
        },
    };
    let config = Config {
        dir: cfg.dir.clone(),
        ram: cfg.ram,
    };
    let start = Instant::now();
    let searched = tier::search(&mut eng, &shape, &config, threads, opts.levels, None);
    let g = eng.g;
    let compact =
        json!({"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()});
    match searched {
        Ok((t, spill, _)) => {
            let tot = Totals {
                init: t.init,
                gen_all: t.gen_all,
                gen_in: t.gen_in,
                distinct: t.distinct,
                depth: t.depth,
                widest: t.widest,
            };
            let extra = json!({"level_slots": slots, "candidates": cands, "compact": compact, "spill": spill});
            Ok(finish(tot, None, device, setup_s, start, Vec::new(), extra))
        }
        Err(e) => match stop.take() {
            Some(s) => {
                let s = if eng.depth == 0 {
                    crate::search::resolve_init_stop(&gpu, m, s)?
                } else {
                    s
                };
                let extra = json!({"level_slots": slots, "candidates": cands, "compact": compact});
                Ok(finish(
                    Totals::default(),
                    Some(s),
                    device,
                    setup_s,
                    start,
                    Vec::new(),
                    extra,
                ))
            }
            None => Err(SearchError::Stopped(format!("{e:#}"))),
        },
    }
}
