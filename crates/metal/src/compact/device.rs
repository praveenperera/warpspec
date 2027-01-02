//! The hot tier, its level table and candidate buffers, and the dispatches behind
//! `warpspec_gpu::spill::SpillDevice`

use std::num::NonZeroUsize;

use eyre::{Result, bail};
use warpspec_abi::kernel::CTL_N;
use warpspec_abi::kernel::metal::{CTL_WORDS, ST_WORDS};
use warpspec_gpu::spill::{SpanExpand, SpillDevice};
use warpspec_store::spill::{Faults, Misses, decode};

use crate::bfs::{
    Args, ERR_FRONTIER_FULL, ERR_TABLE_FULL, bytes_of, eval_init_states, read_stats, state_bytes,
};
use crate::compact::Options;
use crate::runtime::{Arg, Buffer, Gpu, Kernel, Library};
use crate::{ModelMeta, cset};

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
    /// The codes `ws_init_eval` writes beside Init's keys, which nothing reads: the seed kernel
    /// keeps only states that have a key, and `check_chunk` checks the kept ones
    init_code: Buffer,
    seed_seen: Option<std::collections::HashSet<u64>>,
}

/// Metal buffers and kernels implementing `warpspec_gpu::spill::SpillDevice`.
pub(super) struct Metal<'g> {
    pub(super) gpu: &'g Gpu,
    pub(super) lib: &'g Library,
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
    pub(super) g: cset::Geo,
    cgeo: CGeo,
    pub(super) set: Buffer,
    level: Buffer,
    cur: Buffer,
    cand: Buffer,
    miss: Buffer,
    miss_fp: Buffer,
    ins: Buffer,
    cand_len: Buffer,
    miss_len: Buffer,
    pub(super) lost: Buffer,
    stats: Buffer,
    ctl: Buffer,
    grid: Buffer,
    pub(super) words: usize,
    k: u32,
    pub(super) chunk: u64,
    pub(super) cands: u64,
    pub(super) group: NonZeroUsize,
    deadlock: bool,
    pub(super) threads: usize,
    pub(super) gpu_s: f64,
    sym: Option<MetalCompactSym>,
}

/// Most states the candidate buffer holds: the kernels count candidates in uints, and a
/// span's count may pass the buffer by up to its size before the overflow is seen
pub const MAX_CANDS: u64 = (u32::MAX / 2) as u64;

/// 16-byte blocks one ws_czero dispatch clears: 16 GiB, well inside a uint thread index
pub(super) const ZERO_PIECE: u64 = 1 << 30;

/// `blocks` split into runs of at most `piece` (at least one), as (first block, length)
pub(super) fn pieces(blocks: u64, piece: u64) -> impl Iterator<Item = (u64, u64)> {
    let piece = piece.max(1);
    (0..blocks.div_ceil(piece)).map(move |i| {
        let base = i * piece;
        (base, piece.min(blocks - base))
    })
}

impl<'g> Metal<'g> {
    pub(super) fn new(
        gpu: &'g Gpu,
        lib: &'g Library,
        meta: &ModelMeta,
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
        let words = meta.words;
        let g = cset::Geo::new(opts.buckets);
        let cands_fp = usize::try_from(opts.cands)? * 8;
        let sym = if meta.symmetry {
            Some(MetalCompactSym {
                cand_key: gpu.buffer(cands_fp, "symmetry candidate keys")?,
                init_code: gpu
                    .buffer(usize::try_from(opts.cands)? * 4, "seed invariant scratch")?,
                seed_seen: None,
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
            stats: gpu.buffer(ST_WORDS * 4, "stats")?,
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
            deadlock: meta.check_deadlock,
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

    fn filter_args(&self) -> [Arg<'_>; 8] {
        [
            Arg::Buf(&self.cand),
            Arg::Buf(&self.cand_len),
            Arg::Buf(&self.miss),
            Arg::Buf(&self.miss_fp),
            Arg::Buf(&self.miss_len),
            Arg::Buf(&self.set),
            Arg::Bytes(bytes_of(&self.cgeo)),
            Arg::Buf(&self.stats),
        ]
    }

    /// # Safety
    /// The filter batch finished and wrote at most the candidate capacity.
    unsafe fn collect_misses(&self, out: &mut Misses) {
        // SAFETY: the caller guarantees the count and both arrays are ready.
        unsafe {
            let n = self.miss_len.slice::<u32>(1)[0] as usize;
            out.words
                .extend_from_slice(self.miss.slice::<u64>(n * self.words));
            out.fps.extend_from_slice(self.miss_fp.slice::<u64>(n));
        }
    }

    fn zero(&mut self, which: fn(&Self) -> &Buffer) -> Result<()> {
        self.zero_in(which, ZERO_PIECE)
    }

    pub(super) fn zero_in(&mut self, which: fn(&Self) -> &Buffer, piece: u64) -> Result<()> {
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
            self.stats.slice_mut::<u32>(ST_WORDS).fill(0);
            self.cand_len.slice_mut::<u32>(1)[0] = 0;
            self.miss_len.slice_mut::<u32>(1)[0] = 0;
            self.ctl.slice_mut::<u32>(CTL_WORDS)[CTL_N] = n as u32;
        }
        let args = Args {
            n,
            next_cap: self.cands,
            k: self.k,
            deadlock: u32::from(self.deadlock),
            dense: 0,
            pad: 0,
        };
        let level_args = [
            Arg::Buf(&self.cur),
            Arg::Buf(&self.cand),
            Arg::Buf(&self.cand_len),
            Arg::Buf(&self.level),
            Arg::Buf(&self.stats),
            Arg::Bytes(args.bytes()),
            Arg::Buf(&self.ctl),
        ];
        let mut b = self.gpu.batch()?;
        match (&mut self.sym, seed) {
            (Some(sym), false) => {
                sym.seed_seen = None;
                let sym_args = CSymExpandArgs {
                    n,
                    cand_cap: self.cands,
                    deadlock: u32::from(self.deadlock),
                    pad: 0,
                };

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
            }
            (Some(sym), true) => {
                sym.seed_seen.get_or_insert_default();
                b.dispatch(&self.seed_ordered, &level_args[..6], 1, NonZeroUsize::MIN);
            }
            (None, _) => {
                let cap_group = [self.cands as u32, u32::try_from(self.group.get())?];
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
                b.dispatch_indirect(&self.filter, &self.filter_args(), &self.grid, 0, self.group);
            }
        }
        self.gpu_s += b.finish()?.gpu_s;
        let st = read_stats(&self.stats);
        // SAFETY: the command buffer finished
        let n_cand = u64::from(unsafe { self.cand_len.slice::<u32>(1)[0] });
        let collected = n_cand <= self.cands && st.err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) == 0;
        let span = SpanExpand {
            n_cand,
            gen_all: st.gen_all,
            gen_in: st.gen_in,
            added: if self.sym.is_some() && !seed {
                0
            } else {
                st.added
            },
            err: st.err,
            inv: st.inv,
            misses_collected: collected,
        };
        if !collected {
            return Ok(span);
        }
        let Some(sym) = &self.sym else {
            // SAFETY: the indirect filter finished without overflow.
            unsafe { self.collect_misses(out) };
            return Ok(span);
        };
        if n_cand == 0 {
            return Ok(span);
        }
        if seed {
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
        }
        let k = usize::try_from(n_cand)?;
        // SAFETY: the producing batches finished and the candidate count fits.
        let (fps, states) =
            unsafe { (self.miss_fp.slice::<u64>(k), self.cand.slice::<u64>(k * w)) };
        let append = |out: &mut Misses, i: usize| {
            out.words.extend_from_slice(&states[i * w..(i + 1) * w]);
            out.fps.push(fps[i]);
        };
        if let Some(seen) = &sym.seed_seen {
            for (i, fp) in fps.iter().enumerate() {
                if !seen.contains(fp) {
                    append(out, i);
                }
            }
        } else {
            // SAFETY: the expansion wrote a key for every candidate.
            let keys = unsafe { sym.cand_key.slice::<u64>(k) };
            let winners = warpspec_gpu::symmetry::select_winners(fps, keys);
            out.words.reserve(winners.len() * w);
            out.fps.reserve(winners.len());
            for i in winners {
                append(out, i as usize);
            }
        }
        Ok(span)
    }

    fn filter_misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<()> {
        let keep = n_cand as u32;
        if keep == 0 {
            return Ok(());
        }
        // SAFETY: no command buffer is queued
        unsafe {
            self.cand_len.slice_mut::<u32>(1)[0] = keep;
            self.miss_len.slice_mut::<u32>(1)[0] = 0;
            self.stats.slice_mut::<u32>(ST_WORDS).fill(0);
        }
        let mut fb = self.gpu.batch()?;
        fb.dispatch(
            &self.filter,
            &self.filter_args(),
            u64::from(keep),
            self.group,
        );
        self.gpu_s += fb.finish()?.gpu_s;
        let err = read_stats(&self.stats).err;
        if err != 0 {
            bail!("fingerprinting a kept candidate failed (error bits {err:#x})");
        }
        // SAFETY: the filter batch finished and wrote at most `keep <= cands` misses.
        unsafe { self.collect_misses(out) };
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
            self.stats.slice_mut::<u32>(ST_WORDS).fill(0);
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
        if let Some(seen) = self.sym.as_mut().and_then(|sym| sym.seed_seen.as_mut()) {
            seen.extend(fps.iter().copied());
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
