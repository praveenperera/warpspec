//! The search's kernels on one device: each method binds one kernel's arguments in the order
//! cu/bfs.cuh and warpspec-ptx declare them, refuses a buffer too small for the launch and
//! sizes the grid

use warpspec_abi::kernel::cuda::{
    CTL_WORDS, FLAG_CSET, FLAG_DEADLOCK, FLAG_DEFER_INV, FLAG_DENSE, REHASH_MOVED, REHASH_SEEN,
    SET_LOST, SET_WORDS, ST_ADDED, ST_ERR, ST_GEN_ALL, ST_GEN_IN, ST_INV, ST_WORDS,
};
use warpspec_gpu::abi::inv_code;
use warpspec_gpu::bfs::BfsStats;
use warpspec_gpu::compact::SetStats;
use warpspec_gpu::launch::{BLOCK, buffer_words, grid};
use warpspec_gpu::{SearchError, init_pruned_stats};
use warpspec_lir::admission::{Admitted, KernelMode};

use crate::ModelMeta;
use crate::compile::Kernels;
use crate::cset;
use crate::driver::{Arg, Buffer, Device, DriverError, Function};
use crate::search::{Options, R, drv_err, load_functions};

/// Blocks a multiprocessor gets in a grid-stride launch whose size the host does not know
const BLOCKS_PER_SM: u32 = 16;

struct Ordered {
    expand: Function,
    commit: Function,
}

/// The kernels of one loaded model
struct Fns {
    seed: Function,
    expand: Function,
    ordered: Option<Ordered>,
    step: Function,
    rehash: Function,
    check: Function,
    filter: Function,
    vinsert: Function,
    fingerprints: Function,
    tr_eval: Function,
}

/// One CUDA device and the model's loaded kernels on it
pub(crate) struct Gpu {
    pub(crate) dev: Device,
    fns: Fns,
    /// Words a state
    pub(crate) w: usize,
    /// The level kernels' flags (`FLAG_DEADLOCK`)
    flags: u64,
    /// Blocks of a grid-stride launch that fill the device
    wide: u32,
}

/// Refuses a launch through a buffer smaller than the kernel reads or writes
fn fits(kernel: &str, bufs: &[(&Buffer, u64, usize)]) -> R<()> {
    for &(b, n, words) in bufs {
        let need = buffer_words(n, words);
        if need.is_none_or(|need| b.len() < need) {
            return Err(SearchError::Stopped(format!(
                "{kernel}: a buffer of {} words is too small for {n} entries of {words} words",
                b.len()
            )));
        }
    }
    Ok(())
}

/// The counters a level kernel, `ws_check` or a commit adds to
pub(crate) fn read_stats(stats: &Buffer) -> Result<BfsStats, DriverError> {
    let st = &stats.download_prefix(ST_WORDS)?[..];
    Ok(BfsStats {
        gen_all: st[ST_GEN_ALL],
        gen_in: st[ST_GEN_IN],
        added: st[ST_ADDED],
        err: st[ST_ERR],
        inv: inv_code(st[ST_INV]),
    })
}

/// The counters `ws_filter` and `ws_vinsert` add to
pub(crate) fn read_set_stats(stats: &Buffer) -> Result<SetStats, DriverError> {
    let st = &stats.download_prefix(SET_WORDS)?[..];
    Ok(SetStats {
        lost: st[SET_LOST],
        added: st[ST_ADDED],
        err: st[ST_ERR],
    })
}

/// What `ws_rehash` counted
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Rehashed {
    pub(super) moved: u64,
    /// Fingerprints the grown table already held
    pub(super) seen: u64,
    pub(super) err: u64,
}

/// Writes the seed level's error bits and invariant key for what Init's pruned states fail
pub(super) fn seed_stats(stats: &mut Buffer, meta: &ModelMeta) -> R<()> {
    const { assert!(ST_INV.at() == ST_ERR.after(1).at()) };
    stats
        .upload_at(ST_ERR.at(), &init_pruned_stats(meta)?)
        .map_err(drv_err)
}

/// Plain levels check invariants immediately. Compact and spill filter first.
pub(crate) enum Level<'a> {
    Seed(Visited),
    Next(Visited, &'a Buffer),
    Candidates { seed: bool },
}

pub(crate) enum SymTable<'a> {
    Plain(&'a Buffer, u64),
    Compact(&'a Buffer, u64),
}

pub(crate) enum Commit<'a> {
    Insert(&'a Buffer, u64),
    Gather,
    DeferInvariants,
}

/// What a level kernel's table is
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Visited {
    /// Open addressing over fingerprints, as every search but the dense plain one keeps
    Hashed,
    /// A bitmap of one bit per word of a one-word model whose word is its own key, `slots`
    /// words long ([`warpspec_gpu::dense`])
    Dense,
}

impl Visited {
    fn flag(self) -> u64 {
        match self {
            Visited::Hashed => 0,
            Visited::Dense => FLAG_DENSE,
        }
    }
}

impl Gpu {
    pub(crate) fn upload_winners(&self, buf: &mut Buffer, winners: &[u32]) -> R<()> {
        let packed = pack_u32s(winners);
        if packed.len() > buf.len() {
            *buf = self.alloc(packed.len() as u64, 1)?;
        }
        buf.upload(&packed).map_err(drv_err)
    }

    /// Whether `ws_seed` was compiled to keep the first state of each key in Init's order
    pub(super) fn seeds_in_order(&self) -> bool {
        self.fns.ordered.is_some()
    }

    pub(super) fn open<M: KernelMode>(
        admitted: Admitted<'_, M, Kernels>,
        opts: &Options,
    ) -> R<Self> {
        let meta = admitted.meta();
        let (dev, f) = load_functions(admitted, opts.device)?;
        let ordered = meta.needs_ordered_representatives();
        let fns = Fns {
            seed: f("ws_seed")?,
            expand: f("ws_expand")?,
            ordered: if ordered {
                Some(Ordered {
                    expand: f("ws_expand_sym")?,
                    commit: f("ws_sym_commit")?,
                })
            } else {
                None
            },
            step: f("ws_step")?,
            rehash: f("ws_rehash")?,
            check: f("ws_check")?,
            filter: f("ws_filter")?,
            vinsert: f("ws_vinsert")?,
            fingerprints: f("ws_fingerprints")?,
            tr_eval: f("ws_tr_eval")?,
        };
        let sms = u32::try_from(dev.multiprocessors()).unwrap_or(1).max(1);
        Ok(Self {
            dev,
            fns,
            w: meta.words,
            flags: if opts.deadlock { FLAG_DEADLOCK } else { 0 },
            wide: sms.saturating_mul(BLOCKS_PER_SM),
        })
    }

    /// Evaluates `fingerprint` and `invariants_hold` on each state of `init` via `ws_tr_eval`
    pub(crate) fn eval_init(&self, init: &[u64]) -> R<(Vec<u64>, Vec<u32>)> {
        let n = init.len() / self.w.max(1);
        crate::trace::eval_states(&self.dev, &self.fns.tr_eval, init, n, self.w)
    }

    pub(crate) fn alloc(&self, n: u64, words: usize) -> R<Buffer> {
        let len = buffer_words(n, words).ok_or_else(|| {
            SearchError::Capacity(format!(
                "buffer of {n} entries of {words} words doesn't fit in memory"
            ))
        })?;
        self.dev.alloc(len).map_err(drv_err)
    }

    pub(super) fn try_alloc(&self, n: u64, words: usize) -> R<Option<Buffer>> {
        match self.alloc(n, words) {
            Ok(b) => Ok(Some(b)),
            Err(SearchError::Capacity(_)) => Ok(None),
            Err(e) => Err(e),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn expand(
        &self,
        level: Level<'_>,
        cur: &Buffer,
        n: u64,
        next: &Buffer,
        next_len: &Buffer,
        next_cap: u64,
        table: &Buffer,
        slots: u64,
        stats: &Buffer,
    ) -> R<()> {
        let (seed, ctl, flags) = match level {
            Level::Seed(table) => (true, None, table.flag()),
            Level::Next(table, ctl) => (false, Some(ctl), table.flag()),
            Level::Candidates { seed } => (seed, None, FLAG_DEFER_INV),
        };
        let f = if seed {
            &self.fns.seed
        } else {
            &self.fns.expand
        };
        let w = self.w;
        fits(
            f.name(),
            &[
                (cur, n, w),
                (next, next_cap, w),
                (next_len, 1, 1),
                (table, slots, 1),
                (stats, 1, ST_WORDS),
            ],
        )?;
        let blocks = if let Some(c) = ctl {
            fits(f.name(), &[(c, 1, CTL_WORDS)])?;
            grid(n).min(self.wide)
        } else {
            grid(n)
        };
        // SAFETY: arguments match cu/bfs.cuh parameters and every buffer passed `fits`
        unsafe {
            self.dev.launch(
                f,
                blocks,
                BLOCK,
                &[
                    Arg::Buf(cur),
                    Arg::U64(n),
                    Arg::Buf(next),
                    Arg::Buf(next_len),
                    Arg::U64(next_cap),
                    Arg::Buf(table),
                    Arg::U64(slots),
                    Arg::Buf(stats),
                    ctl.map_or(Arg::U64(0), Arg::Buf),
                    Arg::U64(self.flags | flags),
                ],
            )
        }
        .map_err(drv_err)
    }

    pub(super) fn step(
        &self,
        next_len: &Buffer,
        stats: &Buffer,
        ctl: &Buffer,
        grow_at: u64,
        front_at: u64,
    ) -> R<()> {
        fits(
            "ws_step",
            &[(next_len, 1, 1), (stats, 1, ST_WORDS), (ctl, 1, CTL_WORDS)],
        )?;
        // SAFETY: arguments match ws_step and passed `fits`
        unsafe {
            self.dev.launch(
                &self.fns.step,
                1,
                1,
                &[
                    Arg::Buf(next_len),
                    Arg::Buf(stats),
                    Arg::Buf(ctl),
                    Arg::U64(grow_at),
                    Arg::U64(front_at),
                ],
            )
        }
        .map_err(drv_err)
    }

    pub(crate) fn check(&self, states: &Buffer, n: u64, stats: &Buffer) -> R<()> {
        if n == 0 {
            return Ok(());
        }
        fits("ws_check", &[(states, n, self.w), (stats, 1, ST_WORDS)])?;
        // SAFETY: arguments match ws_check and passed `fits`
        unsafe {
            self.dev.launch(
                &self.fns.check,
                grid(n).min(self.wide),
                BLOCK,
                &[Arg::Buf(states), Arg::U64(n), Arg::Buf(stats)],
            )
        }
        .map_err(drv_err)
    }

    pub(super) fn rehash(
        &self,
        old: &Buffer,
        old_cap: u64,
        table: &Buffer,
        cap: u64,
        stats: &mut Buffer,
    ) -> R<Rehashed> {
        stats.zero().map_err(drv_err)?;
        fits(
            "ws_rehash",
            &[(old, old_cap, 1), (table, cap, 1), (stats, 1, SET_WORDS)],
        )?;
        // SAFETY: arguments match ws_rehash and passed `fits`
        unsafe {
            self.dev.launch(
                &self.fns.rehash,
                grid(old_cap).min(self.wide),
                BLOCK,
                &[
                    Arg::Buf(old),
                    Arg::U64(old_cap),
                    Arg::Buf(table),
                    Arg::U64(cap),
                    Arg::Buf(stats),
                ],
            )
        }
        .map_err(drv_err)?;
        let st = &stats.download_prefix(SET_WORDS).map_err(drv_err)?[..];
        Ok(Rehashed {
            moved: st[REHASH_MOVED],
            seen: st[REHASH_SEEN],
            err: st[ST_ERR],
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn filter(
        &self,
        cand: &Buffer,
        n: u64,
        next: &Buffer,
        next_len: &Buffer,
        next_cap: u64,
        set: &Buffer,
        nb: u64,
        fstats: &Buffer,
    ) -> R<()> {
        let w = self.w;
        fits(
            "ws_filter",
            &[
                (cand, n, w),
                (next, next_cap, w),
                (next_len, 1, 1),
                (set, nb, cset::WORDS),
                (fstats, 1, SET_WORDS),
            ],
        )?;
        // SAFETY: arguments match ws_filter and passed `fits`
        unsafe {
            self.dev.launch(
                &self.fns.filter,
                grid(n),
                BLOCK,
                &[
                    Arg::Buf(cand),
                    Arg::U64(n),
                    Arg::Buf(next),
                    Arg::Buf(next_len),
                    Arg::U64(next_cap),
                    Arg::Buf(set),
                    Arg::U64(nb),
                    Arg::Buf(fstats),
                ],
            )
        }
        .map_err(drv_err)
    }

    pub(crate) fn vinsert(
        &self,
        cur: &Buffer,
        n: u64,
        set: &Buffer,
        nb: u64,
        fstats: &Buffer,
    ) -> R<()> {
        fits(
            "ws_vinsert",
            &[
                (cur, n, self.w),
                (set, nb, cset::WORDS),
                (fstats, 1, SET_WORDS),
            ],
        )?;
        // SAFETY: arguments match ws_vinsert and passed `fits`
        unsafe {
            self.dev.launch(
                &self.fns.vinsert,
                grid(n),
                BLOCK,
                &[
                    Arg::Buf(cur),
                    Arg::U64(n),
                    Arg::Buf(set),
                    Arg::U64(nb),
                    Arg::Buf(fstats),
                ],
            )
        }
        .map_err(drv_err)
    }

    /// Writes each state's fingerprint to `out`, and sets [`warpspec_gpu::abi::ERR_ENCODING`] in `stats` for one
    /// whose key trapped
    pub(crate) fn fingerprints(
        &self,
        states: &Buffer,
        n: u64,
        out: &Buffer,
        stats: &Buffer,
    ) -> R<()> {
        fits(
            "ws_fingerprints",
            &[(states, n, self.w), (out, n, 1), (stats, 1, SET_WORDS)],
        )?;
        // SAFETY: arguments match ws_fingerprints and passed `fits`
        unsafe {
            self.dev.launch(
                &self.fns.fingerprints,
                grid(n),
                BLOCK,
                &[
                    Arg::Buf(states),
                    Arg::U64(n),
                    Arg::Buf(out),
                    Arg::Buf(stats),
                ],
            )
        }
        .map_err(drv_err)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn expand_sym(
        &self,
        cur: &Buffer,
        base_in: u64,
        n: u64,
        cand: &Buffer,
        cand_fp: &Buffer,
        cand_key: &Buffer,
        cand_len: &Buffer,
        cand_cap: u64,
        visited: SymTable<'_>,
        stats: &Buffer,
    ) -> R<()> {
        let f = &self
            .fns
            .ordered
            .as_ref()
            .ok_or_else(|| {
                SearchError::Load("ws_expand_sym kernel missing for SYMMETRY/VIEW model".into())
            })?
            .expand;
        let w = self.w;
        fits(
            f.name(),
            &[
                (cur, base_in.saturating_add(n), w),
                (cand, cand_cap, w),
                (cand_fp, cand_cap, 1),
                (cand_key, cand_cap, 1),
                (cand_len, 1, 1),
                (stats, 1, ST_WORDS),
            ],
        )?;
        let (buf, cap_or_nb, words, flags) = match visited {
            SymTable::Plain(buf, slots) => (buf, slots, 1, self.flags),
            SymTable::Compact(buf, buckets) => (buf, buckets, cset::WORDS, self.flags | FLAG_CSET),
        };
        fits(f.name(), &[(buf, cap_or_nb, words)])?;
        // SAFETY: arguments match ws_expand_sym in bfs.cuh / warpspec-ptx and passed `fits`
        unsafe {
            self.dev.launch(
                f,
                grid(n).min(self.wide),
                BLOCK,
                &[
                    Arg::Buf(cur),
                    Arg::U64(base_in),
                    Arg::U64(n),
                    Arg::Buf(cand),
                    Arg::Buf(cand_fp),
                    Arg::Buf(cand_key),
                    Arg::Buf(cand_len),
                    Arg::U64(cand_cap),
                    Arg::Buf(buf),
                    Arg::U64(cap_or_nb),
                    Arg::Buf(stats),
                    Arg::U64(flags),
                ],
            )
        }
        .map_err(drv_err)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn sym_commit(
        &self,
        cand: &Buffer,
        cand_fp: &Buffer,
        winners: &Buffer,
        n_win: u64,
        next: &Buffer,
        base_out: u64,
        next_cap: u64,
        commit: Commit<'_>,
        stats: &Buffer,
    ) -> R<()> {
        if n_win == 0 {
            return Ok(());
        }
        let f = &self
            .fns
            .ordered
            .as_ref()
            .ok_or_else(|| {
                SearchError::Load("ws_sym_commit kernel missing for SYMMETRY/VIEW model".into())
            })?
            .commit;
        let w = self.w;
        fits(
            f.name(),
            &[
                (winners, n_win.div_ceil(2), 1),
                (next, next_cap, w),
                (stats, 1, ST_WORDS),
            ],
        )?;
        let (tab_arg, cap, flags) = match commit {
            Commit::Insert(buf, slots) => {
                fits(f.name(), &[(buf, slots, 1)])?;
                (Arg::Buf(buf), slots, 0)
            }
            Commit::Gather => (Arg::U64(0), 0, 0),
            Commit::DeferInvariants => (Arg::U64(0), 0, FLAG_DEFER_INV),
        };
        // SAFETY: arguments match ws_sym_commit in bfs.cuh / warpspec-ptx and passed `fits`
        unsafe {
            self.dev.launch(
                f,
                grid(n_win).min(self.wide),
                BLOCK,
                &[
                    Arg::Buf(cand),
                    Arg::Buf(cand_fp),
                    Arg::Buf(winners),
                    Arg::U64(n_win),
                    Arg::Buf(next),
                    Arg::U64(base_out),
                    Arg::U64(next_cap),
                    tab_arg,
                    Arg::U64(cap),
                    Arg::Buf(stats),
                    Arg::U64(flags),
                ],
            )
        }
        .map_err(drv_err)
    }
}

/// Packs `u32` candidate indices into little-endian `u64` words for upload into a CUDA `Buffer`.
fn pack_u32s(vals: &[u32]) -> Vec<u64> {
    vals.chunks(2)
        .map(|c| {
            let lo = u64::from(c[0]);
            let hi = c.get(1).map_or(0, |&x| u64::from(x));
            lo | (hi << 32)
        })
        .collect()
}

/// What an ordered expansion writes beside each candidate, its key and its rank `(parent,
/// successor)`, and room for the winners the host picks from them
pub(super) struct Ranked {
    pub(super) fp: Buffer,
    pub(super) rank: Buffer,
    pub(super) winners: Buffer,
}

impl Ranked {
    pub(super) fn alloc(gpu: &Gpu, cap: u64) -> R<Self> {
        Ok(Self {
            fp: gpu.alloc(cap, 1)?,
            rank: gpu.alloc(cap, 1)?,
            winners: gpu.alloc(cap.div_ceil(2), 1)?,
        })
    }

    /// The keys and ranks of the first `n` candidates
    pub(super) fn read(&self, n: u64) -> R<(Vec<u64>, Vec<u64>)> {
        let n = usize::try_from(n)
            .map_err(|_| SearchError::Stopped(format!("candidate count overflow: {n}")))?;
        let fps = self.fp.download_prefix(n).map_err(drv_err)?;
        let ranks = self.rank.download_prefix(n).map_err(drv_err)?;
        Ok((fps, ranks))
    }
}
