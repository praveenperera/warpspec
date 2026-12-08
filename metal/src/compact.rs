//! The compact search on Metal (`--compact`, and `--spill` on top of it): the visited set is
//! the compact set of store/src/cset.rs in a GPU buffer, and the level loop of `spill.rs` drives
//! the kernels chunk by chunk. A span of a chunk runs in one command buffer: the plain
//! search's `ws_seed` or `ws_expand` put its successors through a level table into the
//! candidate buffer, and msl/compact.metal's `ws_cfilter` keeps those the compact set lacks.
//! The host sorts out duplicates (and with `--spill` the states the runs hold), and
//! `ws_cinsert` adds the rest. Memory is unified, so the host reads the misses and, to flush
//! the set, its buckets in place
//!
//! Device memory is fixed by the options whatever the level width; without `--spill` the
//! frontier chunks live in host memory, unbounded, and a full compact set stops the search

use std::path::PathBuf;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use serde_json::Value;

use crate::bfs::{
    Args, CTL_N, CTL_WORDS, ERR_FRONTIER_FULL, ERR_TABLE_FULL, MAX_SLOTS_LOG2, MIN_SLOTS_LOG2,
    STATS_WORDS, Totals, bytes_of, checks_pruned, init_pruned_stop, read_stats, state_bytes,
};
use crate::runtime::{Arg, Buffer, Gpu, Kernel, Library};
use crate::spill::{
    self, Counts, Engine, Expanded, Faults, Misses, SPEC_ERRS, Searched, Shape, decode,
};
pub use crate::spill::{Full, Limit};
use crate::{Model, Stop, cset};
use warpspec_lir::meta::ViewMode;

/// Where `--spill` keeps what the GPU cannot, and the host memory it may fill first
#[derive(Clone, Debug)]
pub struct SpillOptions {
    pub dir: PathBuf,
    /// Bytes of runs and frontier chunks host memory may hold before they go to files; by
    /// default half the memory available once the GPU's buffers are taken
    pub ram: Option<u64>,
}

/// How to size and run a compact search
#[derive(Clone, Debug)]
pub struct Options {
    /// Buckets of the compact set, 64 bytes each
    pub buckets: u64,
    /// The level table, which removes duplicates within a level, holds 2^level_slots_log2
    /// fingerprints
    pub level_slots_log2: u32,
    /// States a frontier chunk holds, the most one dispatch expands
    pub chunk: u64,
    /// States the candidate buffer holds, and the miss buffer beside it
    pub cands: u64,
    /// Threads per threadgroup
    pub group: usize,
    /// Print each level's size and time on stderr
    pub levels: bool,
    pub spill: Option<SpillOptions>,
}

impl Options {
    /// Bytes of GPU buffers a search of states of `words` words allocates
    pub fn device_bytes(&self, words: usize) -> u64 {
        let state = 8 * words as u64;
        self.buckets
            .saturating_mul(cset::WORDS as u64 * 8)
            .saturating_add(8u64 << self.level_slots_log2.min(60))
            .saturating_add(self.chunk.saturating_mul(state))
            .saturating_add(self.cands.saturating_mul(2 * state + 16))
    }
}

/// A finished compact search
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub device: String,
    /// Search time, from the seed dispatch to the last level's result
    pub seconds: f64,
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    pub geo: cset::Geo,
    /// With `--spill`, the tier's report: its memory budget, flushes, runs, bytes moved
    pub spill: Option<Value>,
    /// `[depth, states, new states, ms]` per level when `levels` was asked for
    pub per_level: Vec<Value>,
    pub stop: Option<Stop>,
    pub opts: Options,
}

/// msl/compact.metal's `CGeo`
#[repr(C)]
#[derive(Clone, Copy)]
struct CGeo {
    nb: u64,
    rbits: u32,
    wbits: u32,
    per: u32,
    pad: u32,
}

/// The kernels and buffers of one compact search, the engine `spill::search` drives
struct Metal<'g> {
    gpu: &'g Gpu,
    seed: Kernel,
    seed_ordered: Kernel,
    expand: Kernel,
    zero: Kernel,
    grid_k: Kernel,
    filter: Kernel,
    insert: Kernel,
    check: Kernel,
    g: cset::Geo,
    cgeo: CGeo,
    set: Buffer,
    level: Buffer,
    /// A span going in
    cur: Buffer,
    cand: Buffer,
    /// The candidates the filter found missing from the set, and their fingerprints
    miss: Buffer,
    miss_fp: Buffer,
    /// Fingerprints going into the set
    ins: Buffer,
    cand_len: Buffer,
    miss_len: Buffer,
    lost: Buffer,
    stats: Buffer,
    ctl: Buffer,
    grid: Buffer,
    words: usize,
    k: u32,
    chunk: u64,
    cands: u64,
    group: usize,
    /// Seed Init's states on one thread, in order, as under SYMMETRY
    ordered: bool,
    /// A state with no successor is a deadlock: the model's `check_deadlock`
    deadlock: bool,
    /// Level-table keys added since it was last cleared
    fill: u64,
    threads: usize,
    gpu_s: f64,
}

/// Most states the candidate buffer holds: the kernels count candidates in uints, and a
/// span's count may pass the buffer by up to its size before the overflow is seen
pub const MAX_CANDS: u64 = (u32::MAX / 2) as u64;

/// 16-byte blocks one ws_czero dispatch clears: 16 GiB, well inside a uint thread index
const ZERO_PIECE: u64 = 1 << 30;

/// `blocks` split into runs of at most `piece` (at least one), as (first block, length)
fn pieces(blocks: u64, piece: u64) -> impl Iterator<Item = (u64, u64)> {
    let piece = piece.max(1);
    (0..blocks.div_ceil(piece)).map(move |i| {
        let base = i * piece;
        (base, piece.min(blocks - base))
    })
}

impl<'g> Metal<'g> {
    /// The kernels of `lib`, compiled from `model.compact_source()`, and the buffers `opts`
    /// sizes, cleared
    fn new(
        gpu: &'g Gpu,
        lib: &Library,
        model: &Model,
        opts: &Options,
        threads: usize,
    ) -> Result<Self> {
        let kernel = |name: &str| gpu.kernel(lib, name);
        let (seed, seed_ordered, expand, zero) = (
            kernel("ws_seed")?,
            kernel("ws_seed_ordered")?,
            kernel("ws_expand")?,
            kernel("ws_czero")?,
        );
        let (grid_k, filter, insert, check) = (
            kernel("ws_cgrid")?,
            kernel("ws_cfilter")?,
            kernel("ws_cinsert")?,
            kernel("ws_ccheck")?,
        );
        let group = [&seed, &expand, &filter, &insert, &check]
            .iter()
            .fold(opts.group, |g, k| g.min(k.max_threads()));
        let words = model.meta.words;
        let g = cset::Geo::new(opts.buckets);
        let cands_fp = usize::try_from(opts.cands)? * 8;
        let mut eng = Metal {
            g,
            cgeo: CGeo {
                nb: g.nb,
                rbits: g.rbits,
                wbits: g.wbits,
                per: g.per,
                pad: 0,
            },
            set: gpu.buffer(usize::try_from(g.bytes())?, "compact set")?,
            level: gpu.buffer(8usize << opts.level_slots_log2, "level table")?,
            cur: gpu.buffer(state_bytes(opts.chunk, words)?, "frontier chunk")?,
            cand: gpu.buffer(state_bytes(opts.cands, words)?, "candidate buffer")?,
            miss: gpu.buffer(state_bytes(opts.cands, words)?, "miss buffer")?,
            miss_fp: gpu.buffer(cands_fp, "miss fingerprints")?,
            ins: gpu.buffer(cands_fp, "insert fingerprints")?,
            cand_len: gpu.buffer(4, "candidate count")?,
            miss_len: gpu.buffer(4, "miss count")?,
            lost: gpu.buffer(4, "lost count")?,
            stats: gpu.buffer(STATS_WORDS * 4, "stats")?,
            ctl: gpu.buffer(CTL_WORDS * 4, "level control")?,
            grid: gpu.buffer(12, "filter grid")?,
            gpu,
            seed,
            seed_ordered,
            expand,
            zero,
            grid_k,
            filter,
            insert,
            check,
            words,
            k: opts.level_slots_log2,
            chunk: opts.chunk,
            cands: opts.cands,
            group,
            ordered: model.meta.symmetry,
            deadlock: model.meta.check_deadlock,
            fill: 0,
            threads,
            gpu_s: 0.0,
        };
        // cleared on the GPU, which maps their pages before the search; a new buffer's
        // contents are not relied on
        eng.zero(|m| &m.set)?;
        eng.zero(|m| &m.level)?;
        // SAFETY: nothing is queued
        unsafe { eng.ctl.slice_mut::<u32>(CTL_WORDS).fill(0) };
        Ok(eng)
    }

    /// Zeroes `b` on the GPU
    fn zero(&mut self, which: fn(&Self) -> &Buffer) -> Result<()> {
        self.zero_in(which, ZERO_PIECE)
    }

    /// Zeroes `b` on the GPU in dispatches of at most `piece` 16-byte blocks
    fn zero_in(&mut self, which: fn(&Self) -> &Buffer, piece: u64) -> Result<()> {
        let b = which(self);
        let mut batch = self.gpu.batch()?;
        for (base, n) in pieces((b.bytes / 16) as u64, piece) {
            batch.dispatch(
                &self.zero,
                &[Arg::Buf(b), Arg::Bytes(bytes_of(&[base, n]))],
                n,
                self.zero.max_threads().min(1024),
            );
        }
        self.gpu_s += batch.finish()?.gpu_s;
        Ok(())
    }

    fn clear_level(&mut self) -> Result<()> {
        self.zero(|m| &m.level)?;
        self.fill = 0;
        Ok(())
    }
}

impl Engine for Metal<'_> {
    fn words(&self) -> usize {
        self.words
    }

    fn chunk(&self) -> usize {
        self.chunk as usize
    }

    fn geo(&self) -> cset::Geo {
        self.g
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
        let w = self.words;
        let n = (words.len() / w) as u64;
        if n > self.chunk {
            bail!("a span of {n} states is over the chunk of {}", self.chunk);
        }
        // SAFETY: no command buffer is queued, and each buffer holds what is written: cur a
        // chunk of states, ctl CTL_WORDS uints, stats STATS_WORDS, the lengths one uint each
        unsafe {
            self.cur
                .slice_mut::<u64>(words.len())
                .copy_from_slice(words);
            self.stats.slice_mut::<u32>(STATS_WORDS).fill(0);
            self.cand_len.slice_mut::<u32>(1)[0] = 0;
            self.miss_len.slice_mut::<u32>(1)[0] = 0;
            self.ctl.slice_mut::<u32>(CTL_WORDS)[CTL_N] = n as u32;
        }
        let args = Args {
            n,
            next_cap: self.cands,
            k: self.k,
            deadlock: u32::from(self.deadlock),
        };
        let cap_group = [self.cands as u32, self.group as u32];
        let mut b = self.gpu.batch()?;
        let level_args = [
            Arg::Buf(&self.cur),
            Arg::Buf(&self.cand),
            Arg::Buf(&self.cand_len),
            Arg::Buf(&self.level),
            Arg::Buf(&self.stats),
            Arg::Bytes(args.bytes()),
            Arg::Buf(&self.ctl),
        ];
        if seed && self.ordered {
            b.dispatch(&self.seed_ordered, &level_args[..6], 1, 1);
        } else if seed {
            b.dispatch(&self.seed, &level_args[..6], n, self.group);
        } else {
            b.dispatch(&self.expand, &level_args, n, self.group);
        }
        b.dispatch(
            &self.grid_k,
            &[
                Arg::Buf(&self.cand_len),
                Arg::Buf(&self.stats),
                Arg::Buf(&self.grid),
                Arg::Bytes(bytes_of(&cap_group)),
            ],
            1,
            1,
        );
        b.dispatch_indirect(
            &self.filter,
            &[
                Arg::Buf(&self.cand),
                Arg::Buf(&self.cand_len),
                Arg::Buf(&self.miss),
                Arg::Buf(&self.miss_fp),
                Arg::Buf(&self.miss_len),
                Arg::Buf(&self.set),
                Arg::Bytes(bytes_of(&self.cgeo)),
            ],
            &self.grid,
            0,
            self.group,
        );
        self.gpu_s += b.finish()?.gpu_s;

        let st = read_stats(&self.stats);
        // SAFETY: the command buffer finished
        let n_cand = u64::from(unsafe { self.cand_len.slice::<u32>(1)[0] });
        if n_cand > self.cands || st.err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0 {
            // the expansion added keys to the level table for candidates it could not keep
            let stale = self.fill > 0;
            self.clear_level()?;
            if stale && st.err & ERR_TABLE_FULL != 0 {
                // earlier spans' keys took the room, so the span may fit the empty table
                return self.expand(words, seed, out);
            }
            // a state that cannot run in parts ends the run, and the successors the buffer kept
            // that the hot tier lacks go to the tier as misses, whose failed invariants outrank
            // the overflow
            if n == 1 {
                let keep = n_cand.min(self.cands) as u32;
                if keep > 0 {
                    // SAFETY: no command buffer is queued
                    unsafe {
                        self.cand_len.slice_mut::<u32>(1)[0] = keep;
                        self.miss_len.slice_mut::<u32>(1)[0] = 0;
                    }
                    let mut fb = self.gpu.batch()?;
                    fb.dispatch(
                        &self.filter,
                        &[
                            Arg::Buf(&self.cand),
                            Arg::Buf(&self.cand_len),
                            Arg::Buf(&self.miss),
                            Arg::Buf(&self.miss_fp),
                            Arg::Buf(&self.miss_len),
                            Arg::Buf(&self.set),
                            Arg::Bytes(bytes_of(&self.cgeo)),
                        ],
                        u64::from(keep),
                        self.group,
                    );
                    self.gpu_s += fb.finish()?.gpu_s;
                    // SAFETY: the filter batch finished and wrote at most `keep <= cands` misses
                    unsafe {
                        let n_miss = self.miss_len.slice::<u32>(1)[0] as usize;
                        out.words
                            .extend_from_slice(self.miss.slice::<u64>(n_miss * w));
                        out.fps.extend_from_slice(self.miss_fp.slice::<u64>(n_miss));
                    }
                }
            }
            // the candidate counter runs past the buffer when it fills, so a span whose
            // candidates fit filled the level table
            let full = if n_cand > self.cands {
                Full::Candidates
            } else {
                Full::LevelTable
            };
            return Ok(Expanded::Overflow(
                Faults {
                    err: st.err & SPEC_ERRS,
                    inv: st.inv,
                },
                full,
            ));
        }

        self.fill += st.added;
        let c = Counts {
            gen_all: st.gen_all,
            gen_in: st.gen_in,
            expand: Faults {
                err: st.err,
                inv: st.inv,
            },
        };
        // SAFETY: the command buffer finished, and the filter wrote at most one miss a
        // candidate into buffers that hold `cands`
        unsafe {
            let n_miss = self.miss_len.slice::<u32>(1)[0] as usize;
            out.words
                .extend_from_slice(self.miss.slice::<u64>(n_miss * w));
            out.fps.extend_from_slice(self.miss_fp.slice::<u64>(n_miss));
        }
        if self.fill > (1u64 << self.k) / 2 {
            self.clear_level()?;
        }

        Ok(Expanded::Done(c))
    }

    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        let w = self.words;
        let mut faults = Faults::default();
        for piece in words.chunks(self.chunk as usize * w) {
            let n = (piece.len() / w) as u32;
            if n == 0 {
                continue;
            }
            // SAFETY: no command buffer is queued; `cur` holds `chunk` states
            unsafe {
                self.cur
                    .slice_mut::<u64>(piece.len())
                    .copy_from_slice(piece);
                self.stats.slice_mut::<u32>(STATS_WORDS).fill(0);
            }
            let mut b = self.gpu.batch()?;
            b.dispatch(
                &self.check,
                &[
                    Arg::Buf(&self.cur),
                    Arg::Bytes(bytes_of(&n)),
                    Arg::Buf(&self.stats),
                ],
                u64::from(n),
                self.group,
            );
            self.gpu_s += b.finish()?.gpu_s;
            let st = read_stats(&self.stats);
            faults.add(Faults {
                err: st.err,
                inv: st.inv,
            });
        }
        Ok(faults)
    }

    fn end_level(&mut self) -> Result<()> {
        if self.fill > 0 {
            self.clear_level()?;
        }
        Ok(())
    }

    fn insert(&mut self, fps: &[u64]) -> Result<u64> {
        let mut lost = 0;
        for piece in fps.chunks(self.cands as usize) {
            let n = piece.len() as u32;
            // SAFETY: no command buffer is queued; `ins` holds `cands` fingerprints
            unsafe {
                self.ins
                    .slice_mut::<u64>(piece.len())
                    .copy_from_slice(piece);
                self.lost.slice_mut::<u32>(1)[0] = 0;
            }
            let mut b = self.gpu.batch()?;
            b.dispatch(
                &self.insert,
                &[
                    Arg::Buf(&self.ins),
                    Arg::Bytes(bytes_of(&n)),
                    Arg::Buf(&self.set),
                    Arg::Bytes(bytes_of(&self.cgeo)),
                    Arg::Buf(&self.lost),
                ],
                u64::from(n),
                self.group,
            );
            self.gpu_s += b.finish()?.gpu_s;
            // SAFETY: the command buffer finished
            lost += u64::from(unsafe { self.lost.slice::<u32>(1)[0] });
        }
        Ok(lost)
    }

    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
        let g = self.g;
        let step = (piece / g.per as u64).max(1);
        {
            // SAFETY: no command buffer is queued, and the set holds nb buckets of WORDS words
            let words = unsafe { self.set.slice::<u64>(g.nb as usize * cset::WORDS) };
            let mut j = 0;
            while j < g.nb {
                let n = step.min(g.nb - j);
                let load = |k: u64| {
                    let at = k as usize * cset::WORDS;
                    std::array::from_fn(|i| words[at + i])
                };
                f(decode(&g, j, n, load, self.threads))?;
                j += n;
            }
        }
        self.zero(|m| &m.set)
    }
}

/// Compiles `model` with the compact kernels and searches it
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    checks_pruned(&model.meta)?;
    model
        .meta
        .refuse_under_view(ViewMode::Compact)
        .map_err(|why| eyre!(why))?;
    if !(cset::MIN_NB..=1 << 32).contains(&opts.buckets) {
        bail!("--compact takes {}..=2^32 buckets", cset::MIN_NB);
    }
    if !(MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2).contains(&opts.level_slots_log2) {
        bail!(
            "the Metal level table needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{}",
            opts.level_slots_log2
        );
    }
    // the kernels count states in uints, and a candidate counter past 2^32 would wrap
    if opts.chunk == 0 || opts.chunk > u64::from(u32::MAX) {
        bail!(
            "a Metal frontier chunk holds 1 to 2^32 - 1 states, not {}",
            opts.chunk
        );
    }
    if opts.cands == 0 || opts.cands > MAX_CANDS {
        bail!(
            "the Metal candidate buffer holds 1 to 2^31 - 1 states, not {}",
            opts.cands
        );
    }
    let words = model.meta.words;
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    // the budget is read before the buffers take their share of the unified memory
    let avail = crate::memory::available();
    let spill = match &opts.spill {
        None => None,
        Some(s) => {
            let ram = match s.ram {
                Some(r) => r,
                None => avail
                    .map(|a| a.saturating_sub(opts.device_bytes(words)) / 2)
                    .ok_or_else(|| {
                        eyre!("cannot read the memory available on this system; pass --spill-ram")
                    })?,
            };
            Some(spill::Config {
                dir: s.dir.clone(),
                ram,
            })
        }
    };

    let gpu = Gpu::new()?;
    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.compact_source(), model.pipeline_cache.as_ref())?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let t_setup = Instant::now();
    let mut eng = Metal::new(&gpu, &lib, model, opts, threads)?;
    let group = eng.group;
    let g = eng.g;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    let init_pruned = init_pruned_stop(&model.meta);
    let shape = Shape {
        init: &model.meta.init,
        init_generated: model.meta.init_generated,
        init_faults: Faults {
            err: init_pruned.err,
            inv: init_pruned.inv,
        },
        orbits: model.meta.symmetry,
    };
    let searched = spill::search(&mut eng, &shape, spill.as_ref(), threads, opts.levels)?;
    let seconds = start.elapsed().as_secs_f64();
    let (totals, spill, per_level, stop) = match searched {
        Searched::Done {
            totals,
            spill,
            levels,
        } => (totals, spill, levels, None),
        Searched::Stopped { stop, initial } => {
            let stop = if initial {
                crate::bfs::resolve_init_stop(&gpu, &lib, &model.meta, stop)?
            } else {
                stop
            };
            (Totals::default(), None, Vec::new(), Some(stop))
        }
    };
    Ok(Outcome {
        totals,
        device: gpu.name(),
        seconds,
        compile_s,
        setup_s,
        gpu_s: eng.gpu_s,
        geo: g,
        spill,
        per_level,
        stop,
        opts: Options {
            group,
            ..opts.clone()
        },
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::{GOLDEN_EWD998, ModelMeta};

    /// Any model compiles the compact kernels; the set's kernels read only fingerprints
    fn model() -> Model {
        Model {
            meta: ModelMeta {
                name: "golden".into(),
                words: 1,
                init: vec![0],
                init_generated: 1,
                check_deadlock: false,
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
            msl: GOLDEN_EWD998.to_string(),
            defines: vec![("EWD_N".into(), "3".into())],
            pipeline_cache: None,
        }
    }

    /// Pieces cover every block once, in order, with none past the end
    #[test]
    fn zero_pieces_cover_each_block_once() {
        assert_eq!(pieces(0, 4).count(), 0);
        assert_eq!(pieces(4, 4).collect::<Vec<_>>(), [(0, 4)]);
        assert_eq!(pieces(10, 4).collect::<Vec<_>>(), [(0, 4), (4, 4), (8, 2)]);
        // a 256 GiB set, the largest --compact takes, in 16 GiB dispatches
        let big: Vec<_> = pieces(1 << 34, ZERO_PIECE).collect();
        assert_eq!(big.len(), 16);
        assert_eq!(big[15], (15 << 30, 1 << 30));
        assert!(big.iter().all(|&(_, n)| n <= u64::from(u32::MAX)));
    }

    /// A clear in pieces offsets each dispatch by its first block, so it zeroes the whole
    /// buffer, as a set past 64 GiB needs
    #[test]
    fn metal_clears_every_piece() {
        let gpu = Gpu::new().expect("a Metal device");
        let m = model();
        let lib = gpu.compile(&m.compact_source()).expect("compile");
        let opts = Options {
            buckets: 1000,
            level_slots_log2: MIN_SLOTS_LOG2,
            chunk: 1,
            cands: 64,
            group: 256,
            levels: false,
            spill: None,
        };
        let mut eng = Metal::new(&gpu, &lib, &m, &opts, 1).expect("engine");
        let words = eng.set.bytes / 8;
        // SAFETY: nothing is queued
        unsafe { eng.set.slice_mut::<u64>(words).fill(u64::MAX) };
        // 4,000 blocks in pieces of 7, the last one short
        eng.zero_in(|m| &m.set, 7).expect("clear");
        // SAFETY: the clear finished
        let set = unsafe { eng.set.slice::<u64>(words) };
        assert!(set.iter().all(|&w| w == 0));
    }

    /// The GPU's inserts decode on the host to exactly the keys that went in, in exact and
    /// non-power-of-two layouts, and a full set reports the keys it lost
    #[test]
    fn metal_inserts_decode_to_the_keys_inserted() {
        let gpu = Gpu::new().expect("a Metal device");
        let m = model();
        let lib = gpu.compile(&m.compact_source()).expect("compile");
        let mut x = 7u64;
        let mut next = || {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        for nb in [16, 64, 1000, 1 << 16] {
            let opts = Options {
                buckets: nb,
                level_slots_log2: MIN_SLOTS_LOG2,
                chunk: 1,
                cands: 4096,
                group: 256,
                levels: false,
                spill: None,
            };
            let mut eng = Metal::new(&gpu, &lib, &m, &opts, 4).expect("engine");
            let g = eng.g;
            let cap = g.nb * g.per as u64;
            // to 0.8 load, in batches the size of the insert buffer and smaller
            let keys: Vec<u64> = (0..cap * 4 / 5)
                .map(|_| next())
                .chain([0, 1, u64::MAX])
                .collect();
            let lost: u64 = keys
                .chunks(1000)
                .map(|c| eng.insert(c).expect("insert"))
                .sum();
            assert_eq!(lost, 0, "nb {nb}");
            let mut back = Vec::new();
            eng.flush_hot(cap / 3 + 1, &mut |k| {
                back.extend(k);
                Ok(())
            })
            .expect("flush");
            back.sort_unstable();
            let want: BTreeSet<u64> = keys.iter().copied().collect();
            assert_eq!(back.len(), want.len(), "nb {nb}: a key decoded twice");
            assert!(back.iter().copied().eq(want.iter().copied()), "nb {nb}");

            // the flush emptied the set, which then fills past its capacity
            let more: Vec<u64> = (0..cap + 50).map(|_| next()).collect();
            let lost = eng.insert(&more).expect("insert");
            assert!(lost >= 50, "nb {nb}: lost {lost}");
            let mut held = 0;
            eng.flush_hot(cap, &mut |k| {
                held += k.len() as u64;
                Ok(())
            })
            .expect("flush");
            assert_eq!(held + lost, cap + 50, "nb {nb}");
        }
    }
}
