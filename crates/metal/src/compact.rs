//! The compact search on Apple silicon (`--compact`, and `--spill` on top of it): thin Metal
//! `SpillDevice` adapter delegating the level loop and spill engine to `warpspec-gpu::spill`
//! and `warpspec-gpu::compact`.

use std::num::NonZeroUsize;
use std::path::PathBuf;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use serde_json::Value;
use warpspec_gpu::compact::{HostCompactOutcome, run_host_compact};
use warpspec_gpu::spill::{SpanExpand, SpillAdapter, SpillDevice, SpillOutcome, run_spill};
use warpspec_lir::meta::ViewMode;
use warpspec_store::spill::{Config as SpillConfig, Faults, Misses, decode};

pub use warpspec_gpu::{Full, Limit};

use crate::bfs::{
    Args, CTL_N, CTL_WORDS, ERR_FRONTIER_FULL, ERR_TABLE_FULL, MAX_SLOTS_LOG2, MIN_SLOTS_LOG2,
    STATS_WORDS, Totals, bytes_of, eval_init_states, read_stats, state_bytes,
};
use crate::runtime::{Arg, Buffer, Gpu, Kernel, Library};
use crate::{Model, Stop, cset};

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
    pub group: NonZeroUsize,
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

/// msl/compact.metal's `CSymExpandArgs`
#[repr(C)]
#[derive(Clone, Copy)]
struct CSymExpandArgs {
    n: u64,
    cand_cap: u64,
    deadlock: u32,
    pad: u32,
}

/// Extra staging buffers for deterministic SYMMETRY expansion in Metal compact/spill
struct MetalCompactSym {
    cand_key: Buffer,
    init_code: Buffer,
    seed_seen: std::collections::HashSet<u64>,
    in_seed: bool,
}

/// Metal buffers and kernels implementing `warpspec_gpu::spill::SpillDevice`.
struct Metal<'g> {
    gpu: &'g Gpu,
    lib: &'g Library,
    seed: Kernel,
    seed_ordered: Kernel,
    expand: Kernel,
    expand_sym: Kernel,
    init_eval: Kernel,
    zero: Kernel,
    grid_k: Kernel,
    filter: Kernel,
    insert: Kernel,
    check: Kernel,
    g: cset::Geo,
    cgeo: CGeo,
    set: Buffer,
    level: Buffer,
    cur: Buffer,
    cand: Buffer,
    miss: Buffer,
    miss_fp: Buffer,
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
    group: NonZeroUsize,
    ordered: bool,
    deadlock: bool,
    threads: usize,
    gpu_s: f64,
    sym: Option<MetalCompactSym>,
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
    fn new(
        gpu: &'g Gpu,
        lib: &'g Library,
        model: &Model,
        opts: &Options,
        threads: usize,
    ) -> Result<Self> {
        let kernel = |name: &str| gpu.kernel(lib, name);
        let (seed, seed_ordered, expand, expand_sym, init_eval, zero) = (
            kernel("ws_seed")?,
            kernel("ws_seed_ordered")?,
            kernel("ws_expand")?,
            kernel("ws_cexpand_sym")?,
            kernel("ws_init_eval")?,
            kernel("ws_czero")?,
        );
        let (grid_k, filter, insert, check) = (
            kernel("ws_cgrid")?,
            kernel("ws_cfilter")?,
            kernel("ws_cinsert")?,
            kernel("ws_ccheck")?,
        );
        let group = [&seed, &expand, &expand_sym, &filter, &insert, &check]
            .iter()
            .fold(opts.group, |g, k| g.min(k.max_threads()));
        let words = model.meta().words;
        let g = cset::Geo::new(opts.buckets);
        let cands_fp = usize::try_from(opts.cands)? * 8;
        let sym = if model.meta().symmetry {
            Some(MetalCompactSym {
                cand_key: gpu.buffer(cands_fp, "symmetry candidate keys")?,
                init_code: gpu
                    .buffer(usize::try_from(opts.cands)? * 4, "seed invariant scratch")?,
                seed_seen: std::collections::HashSet::new(),
                in_seed: false,
            })
        } else {
            None
        };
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
            lib,
            seed,
            seed_ordered,
            expand,
            expand_sym,
            init_eval,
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
            ordered: model.meta().symmetry,
            deadlock: model.meta().check_deadlock,
            threads,
            gpu_s: 0.0,
            sym,
        };
        eng.zero(|m| &m.set)?;
        eng.zero(|m| &m.level)?;
        // SAFETY: nothing is queued
        unsafe { eng.ctl.slice_mut::<u32>(CTL_WORDS).fill(0) };
        Ok(eng)
    }

    fn zero(&mut self, which: fn(&Self) -> &Buffer) -> Result<()> {
        self.zero_in(which, ZERO_PIECE)
    }

    fn zero_in(&mut self, which: fn(&Self) -> &Buffer, piece: u64) -> Result<()> {
        let b = which(self);
        let mut batch = self.gpu.batch()?;
        for (base, n) in pieces((b.bytes / 16) as u64, piece) {
            batch.dispatch(
                &self.zero,
                &[Arg::Buf(b), Arg::Bytes(bytes_of(&[base, n]))],
                n,
                self.zero
                    .max_threads()
                    .min(NonZeroUsize::new(1024).unwrap()),
            );
        }
        self.gpu_s += batch.finish()?.gpu_s;
        Ok(())
    }
}

impl SpillDevice for Metal<'_> {
    type Error = eyre::Report;

    fn words(&self) -> usize {
        self.words
    }

    fn chunk(&self) -> usize {
        self.chunk as usize
    }

    fn cands(&self) -> u64 {
        self.cands
    }

    fn level_slots(&self) -> u64 {
        1u64 << self.k
    }

    fn geo(&self) -> cset::Geo {
        self.g
    }

    fn insert_batch_limit(&self) -> usize {
        self.cands as usize
    }

    fn clear_level_table(&mut self) -> Result<()> {
        self.zero(|m| &m.level)
    }

    fn expand_span(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<SpanExpand> {
        let w = self.words;
        let n = (words.len() / w) as u64;
        // SAFETY: no command buffer is queued and each buffer fits what is written
        unsafe {
            self.cur
                .slice_mut::<u64>(words.len())
                .copy_from_slice(words);
            self.stats.slice_mut::<u32>(STATS_WORDS).fill(0);
            self.cand_len.slice_mut::<u32>(1)[0] = 0;
            self.miss_len.slice_mut::<u32>(1)[0] = 0;
            self.ctl.slice_mut::<u32>(CTL_WORDS)[CTL_N] = n as u32;
        }
        if self.ordered && !seed {
            let sym = self
                .sym
                .as_mut()
                .ok_or_else(|| eyre!("compact SYMMETRY buffers were not allocated"))?;
            if sym.in_seed {
                sym.in_seed = false;
                sym.seed_seen.clear();
                sym.seed_seen.shrink_to_fit();
            }
            let sym_args = CSymExpandArgs {
                n,
                cand_cap: self.cands,
                deadlock: u32::from(self.deadlock),
                pad: 0,
            };
            let mut b = self.gpu.batch()?;
            b.dispatch(
                &self.expand_sym,
                &[
                    Arg::Buf(&self.cur),
                    Arg::Buf(&self.cand),
                    Arg::Buf(&self.miss_fp),
                    Arg::Buf(&sym.cand_key),
                    Arg::Buf(&self.cand_len),
                    Arg::Buf(&self.set),
                    Arg::Bytes(bytes_of(&self.cgeo)),
                    Arg::Buf(&self.stats),
                    Arg::Bytes(bytes_of(&sym_args)),
                ],
                n,
                self.group,
            );
            self.gpu_s += b.finish()?.gpu_s;

            let st = read_stats(&self.stats);
            // SAFETY: the command buffer finished
            let n_cand = u64::from(unsafe { self.cand_len.slice::<u32>(1)[0] });
            let overflowed =
                n_cand > self.cands || st.err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0;
            if !overflowed && n_cand > 0 {
                let k = usize::try_from(n_cand)?;
                // SAFETY: the command buffer finished and wrote `k` entries in unified memory
                unsafe {
                    let fps = self.miss_fp.slice::<u64>(k);
                    let keys = sym.cand_key.slice::<u64>(k);
                    let cand_words = self.cand.slice::<u64>(k * w);
                    let winners = warpspec_gpu::symmetry::select_winners(fps, keys);
                    out.words.reserve(winners.len() * w);
                    out.fps.reserve(winners.len());
                    for idx in winners {
                        let i = idx as usize;
                        out.words.extend_from_slice(&cand_words[i * w..(i + 1) * w]);
                        out.fps.push(fps[i]);
                    }
                }
            }
            return Ok(SpanExpand {
                n_cand,
                gen_all: st.gen_all,
                gen_in: st.gen_in,
                added: 0,
                err: st.err,
                inv: st.inv,
                misses_collected: !overflowed,
            });
        }
        if self.ordered && seed {
            let sym = self
                .sym
                .as_mut()
                .ok_or_else(|| eyre!("compact SYMMETRY buffers were not allocated"))?;
            sym.in_seed = true;
            let args = Args {
                n,
                next_cap: self.cands,
                k: self.k,
                deadlock: u32::from(self.deadlock),
                dense: 0,
                pad: 0,
            };
            let mut b = self.gpu.batch()?;
            b.dispatch(
                &self.seed_ordered,
                &[
                    Arg::Buf(&self.cur),
                    Arg::Buf(&self.cand),
                    Arg::Buf(&self.cand_len),
                    Arg::Buf(&self.level),
                    Arg::Buf(&self.stats),
                    Arg::Bytes(args.bytes()),
                ],
                1,
                NonZeroUsize::MIN,
            );
            self.gpu_s += b.finish()?.gpu_s;

            let st = read_stats(&self.stats);
            // SAFETY: the command buffer finished
            let n_cand = u64::from(unsafe { self.cand_len.slice::<u32>(1)[0] });
            let overflowed =
                n_cand > self.cands || st.err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0;
            if !overflowed && n_cand > 0 {
                // Compute fingerprints in exact Init order via `ws_init_eval` instead of
                // scrambling via parallel `ws_cfilter`.
                let mut fb = self.gpu.batch()?;
                fb.dispatch(
                    &self.init_eval,
                    &[
                        Arg::Buf(&self.cand),
                        Arg::Buf(&self.miss_fp),
                        Arg::Buf(&sym.init_code),
                        Arg::Bytes(bytes_of(&n_cand)),
                    ],
                    n_cand,
                    self.group.min(self.init_eval.max_threads()),
                );
                self.gpu_s += fb.finish()?.gpu_s;
                let k = usize::try_from(n_cand)?;
                // SAFETY: the command buffer finished and wrote `k` entries in unified memory
                unsafe {
                    let cand_words = self.cand.slice::<u64>(k * w);
                    let cand_fps = self.miss_fp.slice::<u64>(k);
                    for (i, &fp) in cand_fps.iter().enumerate() {
                        if !sym.seed_seen.contains(&fp) {
                            out.words.extend_from_slice(&cand_words[i * w..(i + 1) * w]);
                            out.fps.push(fp);
                        }
                    }
                }
            }
            return Ok(SpanExpand {
                n_cand,
                gen_all: st.gen_all,
                gen_in: st.gen_in,
                added: st.added,
                err: st.err,
                inv: st.inv,
                misses_collected: !overflowed,
            });
        }
        let args = Args {
            n,
            next_cap: self.cands,
            k: self.k,
            deadlock: u32::from(self.deadlock),
            dense: 0,
            pad: 0,
        };
        let cap_group = [self.cands as u32, u32::try_from(self.group.get())?];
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
        if seed {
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
            NonZeroUsize::MIN,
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
                Arg::Buf(&self.stats),
            ],
            &self.grid,
            0,
            self.group,
        );
        self.gpu_s += b.finish()?.gpu_s;

        let st = read_stats(&self.stats);
        // SAFETY: the command buffer finished
        let n_cand = u64::from(unsafe { self.cand_len.slice::<u32>(1)[0] });
        let overflowed = n_cand > self.cands || st.err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0;
        if !overflowed {
            // SAFETY: the command buffer finished and wrote at most `cands` misses
            unsafe {
                let n_miss = self.miss_len.slice::<u32>(1)[0] as usize;
                out.words
                    .extend_from_slice(self.miss.slice::<u64>(n_miss * w));
                out.fps.extend_from_slice(self.miss_fp.slice::<u64>(n_miss));
            }
        }
        Ok(SpanExpand {
            n_cand,
            gen_all: st.gen_all,
            gen_in: st.gen_in,
            added: st.added,
            err: st.err,
            inv: st.inv,
            misses_collected: !overflowed,
        })
    }

    fn filter_misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<()> {
        let keep = n_cand as u32;
        if keep == 0 {
            return Ok(());
        }
        let w = self.words;
        // SAFETY: no command buffer is queued
        unsafe {
            self.cand_len.slice_mut::<u32>(1)[0] = keep;
            self.miss_len.slice_mut::<u32>(1)[0] = 0;
            self.stats.slice_mut::<u32>(STATS_WORDS).fill(0);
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
                Arg::Buf(&self.stats),
            ],
            u64::from(keep),
            self.group,
        );
        self.gpu_s += fb.finish()?.gpu_s;
        let err = read_stats(&self.stats).err;
        if err != 0 {
            bail!("fingerprinting a kept candidate failed (error bits {err:#x})");
        }
        // SAFETY: the filter batch finished and wrote at most `keep <= cands` misses
        unsafe {
            let n_miss = self.miss_len.slice::<u32>(1)[0] as usize;
            out.words
                .extend_from_slice(self.miss.slice::<u64>(n_miss * w));
            out.fps.extend_from_slice(self.miss_fp.slice::<u64>(n_miss));
        }
        Ok(())
    }

    fn check_chunk(&mut self, words: &[u64]) -> Result<Faults> {
        let w = self.words;
        let n = (words.len() / w) as u32;
        if n == 0 {
            return Ok(Faults::default());
        }
        // SAFETY: no command buffer is queued; `cur` holds `chunk` states
        unsafe {
            self.cur
                .slice_mut::<u64>(words.len())
                .copy_from_slice(words);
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
        Ok(Faults {
            err: st.err,
            inv: st.inv,
        })
    }

    fn insert_batch(&mut self, _words: &[u64], fps: &[u64]) -> Result<u64> {
        if let Some(sym) = self.sym.as_mut()
            && sym.in_seed
        {
            sym.seed_seen.extend(fps.iter().copied());
        }
        if fps.len() > self.cands as usize {
            bail!(
                "insert batch of {} fingerprints exceeds buffer capacity {}",
                fps.len(),
                self.cands
            );
        }
        let n = fps.len() as u32;
        if n == 0 {
            return Ok(0);
        }
        // SAFETY: no command buffer is queued; `ins` holds `cands` fingerprints
        unsafe {
            self.ins.slice_mut::<u64>(fps.len()).copy_from_slice(fps);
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
        Ok(u64::from(unsafe { self.lost.slice::<u32>(1)[0] }))
    }

    fn flush_hot_buckets(
        &mut self,
        piece: u64,
        f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
    ) -> Result<()> {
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

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>)> {
        eval_init_states(self.gpu, self.lib, self.words, init)
    }
}

/// Compiles `model` with the compact kernels and searches it
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(eyre::Report::new)?;
    model
        .meta()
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
    let words = model.meta().words;
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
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
            Some(SpillConfig {
                dir: s.dir.clone(),
                ram,
            })
        }
    };

    let gpu = Gpu::new()?;
    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.compact_source(), model.pipeline_cache())?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let t_setup = Instant::now();
    let eng = Metal::new(&gpu, &lib, model, opts, threads)?;
    let group = eng.group;
    let g = eng.g;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let mut adapter = SpillAdapter::new(eng);
    let start = Instant::now();
    let (totals, spill_report, per_level, stop) = match &spill {
        Some(cfg) => match run_spill(&mut adapter, model.meta(), cfg, threads, opts.levels)? {
            SpillOutcome::Done { totals, mut spill } => {
                let levels = spill
                    .as_object_mut()
                    .and_then(|o| o.remove("levels"))
                    .and_then(|v| v.as_array().cloned())
                    .unwrap_or_default();
                (totals, Some(spill), levels, None)
            }
            SpillOutcome::Stopped(stop) => (Totals::default(), None, Vec::new(), Some(stop)),
            SpillOutcome::SpanLimit(limit) => return Err(limit.into()),
        },
        None => match run_host_compact(&mut adapter, model.meta(), threads, opts.levels)? {
            HostCompactOutcome::Done { totals, levels } => (totals, None, levels, None),
            HostCompactOutcome::Stopped { stop } => {
                (Totals::default(), None, Vec::new(), Some(stop))
            }
        },
    };
    let seconds = start.elapsed().as_secs_f64();
    Ok(Outcome {
        totals,
        device: gpu.name(),
        seconds,
        compile_s,
        setup_s,
        gpu_s: adapter.dev().gpu_s,
        geo: g,
        spill: spill_report,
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

    /// The golden EWD998 at three nodes, whose program defines the `EWD_N` its source reads
    fn model() -> Model {
        Model::golden_ewd998(3).expect("three nodes fit the golden layout")
    }

    /// Metadata alone, for checks that refuse a model before its program compiles
    fn raw_model() -> Model {
        Model::raw_for_test(
            ModelMeta {
                dropped_checks: false,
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
            GOLDEN_EWD998.to_string(),
        )
    }

    #[test]
    fn zero_pieces_cover_each_block_once() {
        assert_eq!(pieces(0, 4).count(), 0);
        assert_eq!(pieces(4, 4).collect::<Vec<_>>(), [(0, 4)]);
        assert_eq!(pieces(10, 4).collect::<Vec<_>>(), [(0, 4), (4, 4), (8, 2)]);
        let big: Vec<_> = pieces(1 << 34, ZERO_PIECE).collect();
        assert_eq!(big.len(), 16);
        assert_eq!(big[15], (15 << 30, 1 << 30));
        assert!(big.iter().all(|&(_, n)| n <= u64::from(u32::MAX)));
    }

    #[test]
    fn a_model_that_left_out_a_check_never_reaches_the_compact_search() {
        let mut m = raw_model();
        m.meta_mut_for_test().dropped_checks = true;
        let opts = Options {
            buckets: 1000,
            level_slots_log2: MIN_SLOTS_LOG2,
            chunk: 1,
            cands: 64,
            group: crate::DEFAULT_GROUP,
            levels: false,
            spill: None,
        };
        let Err(err) = run(&m, &opts) else {
            panic!("a verdict search of a probe's model");
        };
        assert_eq!(
            err.to_string(),
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
        );
    }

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
            group: crate::DEFAULT_GROUP,
            levels: false,
            spill: None,
        };
        let mut eng = Metal::new(&gpu, &lib, &m, &opts, 1).expect("engine");
        let words = eng.set.bytes / 8;
        // SAFETY: nothing is queued
        unsafe { eng.set.slice_mut::<u64>(words).fill(u64::MAX) };
        eng.zero_in(|m| &m.set, 7).expect("clear");
        // SAFETY: the clear finished
        let set = unsafe { eng.set.slice::<u64>(words) };
        assert!(set.iter().all(|&w| w == 0));
    }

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
                group: crate::DEFAULT_GROUP,
                levels: false,
                spill: None,
            };
            let mut eng = Metal::new(&gpu, &lib, &m, &opts, 4).expect("engine");
            let g = eng.g;
            let cap = g.nb * g.per as u64;
            let keys: Vec<u64> = (0..cap * 4 / 5)
                .map(|_| next())
                .chain([0, 1, u64::MAX])
                .collect();
            let lost: u64 = keys
                .chunks(1000)
                .map(|c| eng.insert_batch(&[], c).expect("insert"))
                .sum();
            assert_eq!(lost, 0, "nb {nb}");
            let mut back = Vec::new();
            eng.flush_hot_buckets(cap / 3 + 1, &mut |k| {
                back.extend(k);
                Ok(())
            })
            .expect("flush");
            back.sort_unstable();
            let want: BTreeSet<u64> = keys.iter().copied().collect();
            assert_eq!(back.len(), want.len(), "nb {nb}: a key decoded twice");
            assert!(back.iter().copied().eq(want.iter().copied()), "nb {nb}");

            let more: Vec<u64> = (0..cap + 50).map(|_| next()).collect();
            let lost: u64 = more
                .chunks(opts.cands as usize)
                .map(|c| eng.insert_batch(&[], c).expect("insert"))
                .sum();
            assert!(lost >= 50, "nb {nb}: lost {lost}");
            let mut held = 0;
            eng.flush_hot_buckets(cap, &mut |k| {
                held += k.len() as u64;
                Ok(())
            })
            .expect("flush");
            assert_eq!(held + lost, cap + 50, "nb {nb}");
        }
    }
}
