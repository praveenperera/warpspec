//! The GPU engine: the hot tier, the level table and the chunk, candidate and miss buffers in
//! device memory, run by the kernels the compact search uses (`<model>_seed`, `_expand`,
//! `_filter` and `_vinsert`), so the spill tier needs no kernels of its own. Device memory is
//! fixed by `--compact`, `--slots`, `--frontier` and `--candidates`, whatever the level width

use std::marker::PhantomData;
use std::sync::Arc;
use std::time::Instant;

use color_eyre::eyre::{Result, bail};
use cudarc::driver::{CudaContext, CudaFunction, CudaSlice, CudaStream, PushKernelArg};
use cudarc::nvrtc::Ptx;
use serde_json::{Value, json};

use super::{Config, Counts, Engine, Expanded, Faults, Misses, Overflowed, decode, fingerprints, search};
use crate::cset;
use crate::generated::gpu::{PRUNED_CHECKS, cfg, inv_code};
use crate::generated::{Spec, summary};
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL, buf_len, check_err};

pub(crate) struct Gpu<P: Spec<Fp = u64>> {
    stream: Arc<CudaStream>,
    seed_fn: CudaFunction,
    expand_fn: CudaFunction,
    filter_fn: CudaFunction,
    insert_fn: CudaFunction,
    g: cset::Geo,
    set: CudaSlice<u64>,
    table: CudaSlice<u64>,
    /// A frontier chunk going in, and a batch of new states for the insert kernel
    cur: CudaSlice<u64>,
    cand: CudaSlice<u64>,
    /// The candidates the filter found missing from the hot tier
    miss: CudaSlice<u64>,
    cand_len: CudaSlice<u64>,
    miss_len: CudaSlice<u64>,
    stats: CudaSlice<u64>,
    fstats: CudaSlice<u64>,
    slots: u64,
    frontier: u64,
    cands: u64,
    /// Level-table keys added since it was last cleared
    fill: u64,
    threads: usize,
    _p: PhantomData<P>,
}

impl<P: Spec<Fp = u64>> Gpu<P> {
    fn clear_table(&mut self) -> Result<()> {
        self.stream.memset_zeros(&mut self.table)?;
        self.fill = 0;
        Ok(())
    }
}

impl<P: Spec<Fp = u64>> Engine for Gpu<P> {
    fn chunk(&self) -> usize {
        self.frontier as usize
    }

    fn geo(&self) -> cset::Geo {
        self.g
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
        let w = P::W;
        let n = (words.len() / w) as u64;
        if n > self.frontier {
            bail!("a chunk of {n} states is over --frontier {}", self.frontier);
        }

        self.stream.memcpy_htod(words, &mut self.cur.slice_mut(0..words.len()))?;
        // counts are per chunk, so a chunk that overflows and runs again counts once
        self.stream.memset_zeros(&mut self.stats)?;
        self.stream.memset_zeros(&mut self.cand_len)?;
        {
            let f = if seed { &self.seed_fn } else { &self.expand_fn };
            let mut l = self.stream.launch_builder(f);
            l.arg(&self.cur).arg(&n).arg(&mut self.cand).arg(&mut self.cand_len).arg(&self.cands).arg(&mut self.table).arg(&self.slots).arg(&mut self.stats);
            // SAFETY: argument list matches <name>_seed and <name>_expand; cur holds n states of
            // W words, cand cands states and table slots keys
            unsafe { l.launch(cfg(n)) }?;
        }

        let st = self.stream.clone_dtoh(&self.stats)?;
        let n_cand = self.stream.clone_dtoh(&self.cand_len)?[0];
        if n_cand > self.cands || st[3] & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0 {
            // the kernels added keys to the level table for candidates they could not keep
            let stale = self.fill > 0;
            self.clear_table()?;
            if stale && st[3] & ERR_TABLE_FULL != 0 {
                // earlier spans' keys took the room, so the span may fit the empty table
                return self.expand(words, seed, out);
            }

            // the kernels keep no order among a state's successors, so every error is one
            // found before the overflow
            return Ok(Expanded::Overflow(Overflowed { before: Faults { err: st[3] & (ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT), inv: inv_code(st[4]) }, after: Faults::default() }));
        }

        // stats[2] counts the keys the expand added to the level table
        self.fill += st[2];
        let c = Counts { gen_all: st[0], gen_in: st[1], expand: Faults { err: st[3], inv: inv_code(st[4]) }, reached: Faults::default(), late: Faults::default() };
        if n_cand > 0 {
            self.stream.memset_zeros(&mut self.miss_len)?;
            self.stream.memset_zeros(&mut self.fstats)?;
            {
                let mut l = self.stream.launch_builder(&self.filter_fn);
                l.arg(&self.cand).arg(&n_cand).arg(&mut self.miss).arg(&mut self.miss_len).arg(&self.cands).arg(&self.set).arg(&self.g.nb).arg(&mut self.fstats);
                // SAFETY: argument list matches <name>_filter; cand holds n_cand states and miss
                // room for cands
                unsafe { l.launch(cfg(n_cand)) }?;
            }

            let n_miss = self.stream.clone_dtoh(&self.miss_len)?[0];
            check_err(self.stream.clone_dtoh(&self.fstats)?[3])?;
            let at = out.words.len();
            out.words.resize(at + n_miss as usize * w, 0);
            self.stream.memcpy_dtoh(&self.miss.slice(0..n_miss as usize * w), &mut out.words[at..])?;
            out.fps.extend(fingerprints::<P>(&out.words[at..], self.threads));
        }

        if self.fill > self.slots / 2 {
            self.clear_table()?;
        }

        Ok(Expanded::Done(c))
    }

    fn end_level(&mut self) -> Result<()> {
        self.clear_table()
    }

    fn insert(&mut self, words: &[u64], _fps: &[u64]) -> Result<u64> {
        let w = P::W;
        let mut lost = 0;
        for piece in words.chunks(self.frontier as usize * w) {
            let n = (piece.len() / w) as u64;
            self.stream.memcpy_htod(piece, &mut self.cur.slice_mut(0..piece.len()))?;
            self.stream.memset_zeros(&mut self.fstats)?;
            {
                let mut l = self.stream.launch_builder(&self.insert_fn);
                l.arg(&self.cur).arg(&n).arg(&mut self.set).arg(&self.g.nb).arg(&mut self.fstats);
                // SAFETY: argument list matches <name>_vinsert; cur holds n states
                unsafe { l.launch(cfg(n)) }?;
            }

            let f = self.stream.clone_dtoh(&self.fstats)?;
            check_err(f[3] & !ERR_SET_FULL)?;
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
            let (a, b) = (j as usize * cset::WORDS, (j + n) as usize * cset::WORDS);
            buf.resize(b - a, 0);
            // whole buckets in one sequential copy
            self.stream.memcpy_dtoh(&self.set.slice(a..b), &mut buf[..])?;
            let words = &buf;
            f(decode(&g, j, n, |k| std::array::from_fn(|i| words[(k - j) as usize * cset::WORDS + i]), self.threads))?;
            j += n;
        }

        self.stream.memset_zeros(&mut self.set)?;
        Ok(())
    }
}

/// `gen-gpu-bfs --compact <nb> --spill`
#[allow(clippy::too_many_arguments)]
pub(crate) fn run<P: Spec<Fp = u64>>(ptx: Ptx, inline: bool, slots: u64, frontier: u64, cands: u64, levels: bool, nb: u64, cfg: &Config, deadlock: bool) -> Result<Value> {
    if P::meta().symmetry {
        return Err(crate::HostStop::unsupported("--compact under SYMMETRY is not supported by cuda-oxide; use the default direct PTX or NVRTC CUDA backend").into());
    }
    let w = P::W;
    let t_setup = Instant::now();
    let ctx = CudaContext::new(0)?;
    let stream = ctx.default_stream();
    let module = ctx.load_module(ptx)?;
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut eng = Gpu::<P> {
        seed_fn: module.load_function(&format!("{}_seed", P::meta().name))?,
        expand_fn: module.load_function(&format!("{}_expand{}", P::meta().name, if inline { "_inline" } else { "" }))?,
        filter_fn: module.load_function(&format!("{}_filter", P::meta().name))?,
        insert_fn: module.load_function(&format!("{}_vinsert", P::meta().name))?,
        // main's validate has checked nb against cset::MIN_NB..=2^32
        g: cset::Geo::new(nb),
        set: stream.alloc_zeros::<u64>(buf_len(nb, cset::WORDS)?)?,
        table: stream.alloc_zeros::<u64>(buf_len(slots, 1)?)?,
        cur: stream.alloc_zeros::<u64>(buf_len(frontier, w)?)?,
        cand: stream.alloc_zeros::<u64>(buf_len(cands, w)?)?,
        miss: stream.alloc_zeros::<u64>(buf_len(cands, w)?)?,
        cand_len: stream.alloc_zeros::<u64>(1)?,
        miss_len: stream.alloc_zeros::<u64>(1)?,
        // [generated, generated in model, level-table keys added, error bits, failed invariant]
        stats: stream.alloc_zeros::<u64>(5)?,
        fstats: stream.alloc_zeros::<u64>(4)?,
        stream: stream.clone(),
        slots,
        frontier,
        cands,
        fill: 0,
        threads,
        _p: PhantomData,
    };
    stream.synchronize()?;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    let (tot, spill, _) = search::<P, _>(&mut eng, cfg, threads, levels, None, deadlock, crate::init_order::Gate::Muted(if PRUNED_CHECKS { crate::trace::PrunedChecks::Checked } else { crate::trace::PrunedChecks::Unchecked }))?;
    let secs = start.elapsed().as_secs_f64();
    let g = eng.g;
    let dev = ctx.name()?;
    Ok(summary::<P>(
        "gpu",
        &tot,
        secs,
        json!({"device": dev, "inline": inline, "level_slots": slots, "frontier": frontier, "candidates": cands, "setup_s": setup_s, "compact": {"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()}, "spill": spill}),
    ))
}
