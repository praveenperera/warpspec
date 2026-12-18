//! Shared GPU spill engine (`--spill`) built directly on `warpspec_store::spill`.
//!
//! Both `warpspec-cuda` and `warpspec-metal` implement [`SpillDevice`] for their GPU compact
//! buffers and kernels; [`SpillAdapter`] implements [`warpspec_store::spill::Engine`] once
//! for both, including level-table clearing/retry on `ERR_TABLE_FULL`, single-state overflow
//! miss extraction, deferred invariant checking, batched hot-tier insertion, and parallel
//! bucket decoding during flushes.

use std::fmt;

use eyre::{Result, bail};
use serde_json::Value;
use warpspec_lir::meta::{ModelMeta, Stop, ViewMode};
use warpspec_store::cset;
use warpspec_store::spill::{
    self as tier, Config, Counts, Engine, Expanded, Faults, Misses, Overflowed, SeedChecks, Shape,
};

use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL, SPEC_ERRS};
use crate::error::{Full, Limit};
use crate::{Totals, init_pruned_stop, resolve_init_stop};

/// Result of expanding one span of states through the GPU level table.
#[derive(Clone, Copy, Debug, Default)]
pub struct SpanExpand {
    pub n_cand: u64,
    pub gen_all: u64,
    pub gen_in: u64,
    pub added: u64,
    pub err: u64,
    pub inv: u32,
    /// True when the backend fused the compact-set filter into the expand batch and already
    /// appended the span's misses to `out` (Metal); false when the shared adapter must call
    /// [`SpillDevice::filter_misses`] (CUDA).
    pub misses_collected: bool,
}

/// Backend operations for a GPU compact-set + level-table engine used by [`run_spill`] and
/// [`crate::compact::run_host_compact`].
pub trait SpillDevice {
    type Error: Into<eyre::Report>;

    /// Words per packed state.
    fn words(&self) -> usize;
    /// Maximum states in one frontier chunk.
    fn chunk(&self) -> usize;
    /// Maximum states in the candidate buffer.
    fn cands(&self) -> u64;
    /// Total slots in the per-level deduplication table.
    fn level_slots(&self) -> u64;
    /// Compact-set geometry (hot tier).
    fn geo(&self) -> cset::Geo;
    /// Maximum states/fingerprints per [`Self::insert_batch`] call.
    fn insert_batch_limit(&self) -> usize;

    /// Zeroes the per-level deduplication table.
    fn clear_level_table(&mut self) -> Result<(), Self::Error>;

    /// Expands `words` (`n = words.len() / words()`) through the level table.
    ///
    /// If the backend fuses the compact-set filter into the expand command buffer (Metal), it
    /// appends misses to `out` when the span did not overflow and sets
    /// `SpanExpand::misses_collected = true`.
    fn expand_span(
        &mut self,
        words: &[u64],
        seed: bool,
        out: &mut Misses,
    ) -> Result<SpanExpand, Self::Error>;

    /// Filters the first `n_cand` candidates against the hot tier, appending missing states
    /// and their fingerprints to `out`.
    fn filter_misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<(), Self::Error>;

    /// Checks deferred invariants on one chunk of new states (`words.len() / words() <= chunk()`).
    fn check_chunk(&mut self, words: &[u64]) -> Result<Faults, Self::Error>;

    /// Inserts one batch of distinct new states/fingerprints into the hot tier; returns the
    /// number of keys that found no entry.
    fn insert_batch(&mut self, words: &[u64], fps: &[u64]) -> Result<u64, Self::Error>;

    /// Decodes every key in the hot tier in pieces of at most `piece` keys, passes each piece
    /// to `f`, and empties the hot tier.
    fn flush_hot_buckets(
        &mut self,
        piece: u64,
        f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
    ) -> Result<()>;

    /// Optional live progress callback.
    fn progress(&self, _depth: u64, _generated: u64, _distinct: u64, _queue: u64) {}

    /// Evaluates fingerprints and invariant codes on `init` states (for `resolve_init_stop`).
    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;
}

/// Shared [`warpspec_store::spill::Engine`] adapter over any [`SpillDevice`].
pub struct SpillAdapter<D> {
    dev: D,
    fill: u64,
    depth: u64,
    last_overflow: Option<Full>,
    /// Spec faults observed across all committed spans and `check_new` batches of the current
    /// level. Because GPU frontier order is not TLC's order, every span's faults (including
    /// deadlocks/overflows/invariants found after a single-state capacity overflow) must be
    /// merged into the level's final stop so ambiguous levels still route to the CPU.
    level_faults: Faults,
    /// True once a single-state capacity overflow happened in the current level.
    single_overflow_seen: bool,
    /// Exact capacity bits (`ERR_TABLE_FULL` / `ERR_FRONTIER_FULL`) recorded on single-state
    /// overflows in the current level.
    overflow_bits: u64,
    /// True once a spec fault was observed *after* `single_overflow_seen` (which causes
    /// `warpspec_store::spill::past_overflow` to skip sifting subsequent spans).
    late_fault_seen: bool,
    /// Whether `meta.symmetry` is enabled (set when a search claims this adapter).
    orbits: bool,
    /// True when driven by `warpspec_store::spill::search`, whose `past_overflow` skips
    /// sifting after a prior late fault; false for `run_host_compact`, which always drains.
    check_late_misses: bool,
    used: bool,
}

impl<D: SpillDevice> SpillAdapter<D> {
    pub fn new(dev: D) -> Self {
        Self {
            dev,
            fill: 0,
            depth: 0,
            last_overflow: None,
            level_faults: Faults::default(),
            single_overflow_seen: false,
            overflow_bits: 0,
            late_fault_seen: false,
            orbits: false,
            check_late_misses: false,
            used: false,
        }
    }

    /// Marks this adapter as consumed by one search run, refusing reuse against a dirty hot set.
    pub(crate) fn claim_run(&mut self, orbits: bool, check_late_misses: bool) -> Result<()> {
        if self.used {
            bail!("SpillAdapter cannot be reused across searches; construct a fresh adapter");
        }
        self.used = true;
        self.orbits = orbits;
        self.check_late_misses = check_late_misses;
        Ok(())
    }

    pub fn dev(&self) -> &D {
        &self.dev
    }

    pub fn depth(&self) -> u64 {
        self.depth
    }

    pub fn last_overflow(&self) -> Option<Full> {
        self.last_overflow
    }

    pub(crate) fn overflow_bits(&self) -> u64 {
        self.overflow_bits
    }

    pub(crate) fn begin_level(&mut self, depth: u64) {
        self.depth = depth;
        self.level_faults = Faults::default();
        self.single_overflow_seen = false;
        self.overflow_bits = 0;
        self.late_fault_seen = false;
    }

    pub(crate) fn end_level(&mut self) -> Result<()> {
        if self.fill > 0 {
            self.clear_level()?;
        }
        Ok(())
    }

    pub(crate) fn expand(
        &mut self,
        words: &[u64],
        seed: bool,
        out: &mut Misses,
    ) -> Result<Expanded> {
        let w = self.dev.words();
        let n = (words.len() / w) as u64;
        if n > self.dev.chunk() as u64 {
            bail!(
                "a chunk of {n} states is over --frontier {}",
                self.dev.chunk()
            );
        }
        if self.orbits && self.single_overflow_seen {
            // Under SYMMETRY, an earlier single-state overflow already dropped candidates
            // unchecked and settled the level; do not expand later parents whose faults
            // (such as a deadlock) could mask an invariant violation among the dropped states.
            return Ok(Expanded::Done(Counts::default()));
        }
        let cands = self.dev.cands();
        let before_words = out.words.len();
        let res = self.dev.expand_span(words, seed, out).map_err(Into::into)?;

        if res.n_cand > cands || res.err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL) != 0 {
            // The kernels may have added keys to the level table for candidates they could
            // not keep.
            let stale = self.fill > 0;
            self.clear_level()?;
            if stale && res.err & ERR_TABLE_FULL != 0 {
                // Earlier spans' keys took the room, so this span may fit the empty table.
                return self.expand(words, seed, out);
            }
            if n == 1 {
                // A single state that cannot run in parts ends the run. Without SYMMETRY,
                // keep the successors the buffer fit so a failed invariant still outranks
                // the overflow; under SYMMETRY, dropped orbits forbid checking partial misses.
                let keep = res.n_cand.min(cands);
                if keep > 0 && !self.orbits {
                    self.dev.filter_misses(keep, out).map_err(Into::into)?;
                }
                let cand_over = res.n_cand > cands || res.err & ERR_FRONTIER_FULL != 0;
                let table_over = res.err & ERR_TABLE_FULL != 0;
                if cand_over {
                    self.overflow_bits |= ERR_FRONTIER_FULL;
                }
                if table_over {
                    self.overflow_bits |= ERR_TABLE_FULL;
                }
                let which = if cand_over {
                    Full::Candidates
                } else {
                    Full::LevelTable
                };
                self.last_overflow.get_or_insert(which);
                let skip_sift = self.check_late_misses
                    && self.single_overflow_seen
                    && !self.orbits
                    && self.late_fault_seen;
                let was_overflowed = self.single_overflow_seen;
                self.single_overflow_seen = true;
                let span_err = if self.orbits { 0 } else { res.err & SPEC_ERRS };
                let span_inv = if self.orbits { 0 } else { res.inv };
                self.level_faults.add(Faults {
                    err: span_err,
                    inv: span_inv,
                });
                if was_overflowed && span_err != 0 {
                    self.late_fault_seen = true;
                }
                // When a prior overflow and a late spec fault have already been recorded without
                // SYMMETRY, `tier::search::past_overflow` skips sifting; check this span's
                // kept misses directly so no invariant violation is hidden behind an unordered
                // GPU deadlock.
                if skip_sift && out.words.len() > before_words {
                    let span_words = out.words[before_words..].to_vec();
                    self.check_new(&span_words)?;
                }
                return Ok(Expanded::Overflow(Overflowed {
                    before: Faults {
                        err: span_err,
                        inv: span_inv,
                    },
                    after: Faults::default(),
                }));
            }
            return Ok(Expanded::Overflow(Overflowed {
                before: Faults {
                    err: res.err & SPEC_ERRS,
                    inv: res.inv,
                },
                after: Faults::default(),
            }));
        }

        self.fill += res.added;
        let expand_faults = Faults {
            err: res.err,
            inv: res.inv,
        };
        let skip_sift = self.check_late_misses
            && self.single_overflow_seen
            && !self.orbits
            && self.late_fault_seen;
        let span_err = res.err & SPEC_ERRS;
        self.level_faults.add(Faults {
            err: span_err,
            inv: res.inv,
        });
        if self.single_overflow_seen && span_err != 0 {
            self.late_fault_seen = true;
        }
        let c = Counts {
            gen_all: res.gen_all,
            gen_in: res.gen_in,
            expand: expand_faults,
            reached: Faults::default(),
            late: Faults::default(),
        };
        if !res.misses_collected {
            self.dev
                .filter_misses(res.n_cand, out)
                .map_err(Into::into)?;
        }
        if skip_sift && out.words.len() > before_words {
            let span_words = out.words[before_words..].to_vec();
            self.check_new(&span_words)?;
        }
        if self.fill > self.dev.level_slots() / 2 {
            self.clear_level()?;
        }
        Ok(Expanded::Done(c))
    }

    pub(crate) fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        let w = self.dev.words();
        let chunk_words = self.dev.chunk().max(1) * w;
        let mut faults = Faults::default();
        for piece in words.chunks(chunk_words) {
            if piece.is_empty() {
                continue;
            }
            faults.add(self.dev.check_chunk(piece).map_err(Into::into)?);
        }
        let err = faults.err & SPEC_ERRS;
        self.level_faults.add(Faults {
            err,
            inv: faults.inv,
        });
        if self.single_overflow_seen && err != 0 {
            self.late_fault_seen = true;
        }
        Ok(faults)
    }

    /// Inserts `fps` (and optional `words`) into the hot tier in chunks bounded by
    /// `insert_batch_limit()`; returns the number of keys that found no entry.
    pub(crate) fn insert_all(&mut self, words: &[u64], fps: &[u64]) -> Result<u64> {
        let w = self.dev.words();
        let limit = self.dev.insert_batch_limit().max(1);
        let mut lost = 0u64;
        let mut i = 0;
        while i < fps.len() {
            let take = (fps.len() - i).min(limit);
            let w_slice = if words.is_empty() {
                &[]
            } else {
                &words[i * w..(i + take) * w]
            };
            lost += self
                .dev
                .insert_batch(w_slice, &fps[i..i + take])
                .map_err(Into::into)?;
            i += take;
        }
        Ok(lost)
    }

    /// Decodes every key in the hot tier in pieces of at most `piece` keys, passes each to
    /// `f`, and empties the hot tier.
    pub(crate) fn flush_all(
        &mut self,
        piece: u64,
        f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
    ) -> Result<()> {
        self.dev.flush_hot_buckets(piece, f)
    }

    fn clear_level(&mut self) -> Result<()> {
        self.dev.clear_level_table().map_err(Into::into)?;
        self.fill = 0;
        Ok(())
    }
}

/// Private `warpspec_store::spill::Engine` wrapper so external callers cannot bypass
/// `SpillAdapter::claim_run` by passing an adapter directly to `warpspec_store::spill::search`.
struct TierEngine<'a, D>(&'a mut SpillAdapter<D>);

impl<D: SpillDevice> Engine for TierEngine<'_, D> {
    fn chunk(&self) -> usize {
        self.0.dev.chunk()
    }

    fn geo(&self) -> cset::Geo {
        self.0.dev.geo()
    }

    fn progress(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        self.0.dev.progress(depth, generated, distinct, queue);
    }

    fn begin_level(&mut self, depth: u64) {
        self.0.begin_level(depth);
    }

    fn end_level(&mut self) -> Result<()> {
        self.0.end_level()
    }

    fn checks_new(&self) -> bool {
        true
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
        self.0.expand(words, seed, out)
    }

    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        self.0.check_new(words)
    }

    fn insert(&mut self, words: &[u64], fps: &[u64]) -> Result<u64> {
        self.0.insert_all(words, fps)
    }

    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
        self.0.flush_all(piece, f)
    }
}

/// How [`run_spill`] ended.
pub enum SpillOutcome {
    Done {
        totals: Totals,
        spill: Value,
    },
    /// A spec fault (invariant, deadlock, encoding overflow), with Init resolved if at depth 0.
    Stopped(Stop),
    /// A single state overflowed the candidate buffer or level table with no spec fault.
    SpanLimit(Limit),
}

/// Typed verdict error returned by `Shape::check` so `run_spill` classifies the error that
/// actually ended `tier::search` rather than mistaking a later I/O or GPU failure for an
/// earlier intermediate check.
#[derive(Debug)]
struct SpillStop {
    stop: Stop,
    msg: String,
}

impl fmt::Display for SpillStop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.msg)
    }
}

impl std::error::Error for SpillStop {}

/// Runs the spilling compact search (`--spill`) on `adapter` via `warpspec_store::spill::search`.
pub fn run_spill<D: SpillDevice>(
    adapter: &mut SpillAdapter<D>,
    meta: &ModelMeta,
    cfg: &Config,
    threads: usize,
    levels: bool,
) -> Result<SpillOutcome> {
    crate::checks_pruned(meta).map_err(|e| eyre::eyre!("{e}"))?;
    meta.refuse_under_view(ViewMode::Compact)
        .map_err(|why| eyre::eyre!(why))?;
    adapter.claim_run(meta.symmetry, true)?;
    let threads = threads.max(1);
    let check = |err: u64, inv: u32| -> Result<()> {
        if err == 0 {
            return Ok(());
        }
        let stop = Stop::new(err, inv);
        let msg = meta.stop_message(&stop);
        Err(SpillStop { stop, msg }.into())
    };
    let init_pruned = init_pruned_stop(meta)?;
    let shape = Shape {
        w: meta.words,
        init: &meta.init,
        init_generated: meta.init_generated,
        check: &check,
        table_full: ERR_TABLE_FULL,
        orbits: meta.symmetry,
        seed_checks: SeedChecks::Check,
        init_faults: Faults {
            err: init_pruned.err,
            inv: init_pruned.inv,
        },
    };
    let mut eng = TierEngine(adapter);
    match tier::search(&mut eng, &shape, cfg, threads, levels, None) {
        Ok((t, spill, _)) => {
            let totals = Totals {
                init: t.init,
                gen_all: t.gen_all,
                gen_in: t.gen_in,
                distinct: t.distinct,
                depth: t.depth,
                widest: t.widest,
            };
            Ok(SpillOutcome::Done { totals, spill })
        }
        Err(e) => match e.downcast_ref::<SpillStop>() {
            Some(SpillStop { stop: s, .. })
                if (s.err == ERR_TABLE_FULL && adapter.level_faults.err == 0)
                    || (adapter.orbits && adapter.single_overflow_seen) =>
            {
                let which = adapter.last_overflow().unwrap_or(Full::LevelTable);
                Ok(SpillOutcome::SpanLimit(Limit::Span(which)))
            }
            Some(SpillStop { stop: s, .. }) => {
                // Merge every spec fault observed across all spans of the unordered GPU level
                // (including deadlocks/overflows found after a single-state capacity overflow)
                // so ambiguous multi-failure levels route to the CPU for TLC ordering.
                let mut merged = Faults {
                    err: s.err,
                    inv: s.inv,
                };
                merged.add(adapter.level_faults);
                // `tier::search` sets `shape.table_full` (`ERR_TABLE_FULL`) as a generic marker
                // for any single-state overflow; replace that placeholder with the exact
                // capacity bit(s) recorded by the adapter.
                if adapter.overflow_bits != 0 {
                    merged.err = (merged.err & !ERR_TABLE_FULL) | adapter.overflow_bits;
                }
                let stop = Stop::new(merged.err, merged.inv);
                let stop = if adapter.depth() == 0 {
                    resolve_init_stop(meta, stop, |init| {
                        adapter.dev().eval_init(init).map_err(Into::into)
                    })?
                } else {
                    stop
                };
                Ok(SpillOutcome::Stopped(stop))
            }
            None => Err(e),
        },
    }
}
