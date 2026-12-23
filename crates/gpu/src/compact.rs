//! Shared compact-set breadth-first search orchestration (`--compact` without `--spill`).
//!
//! Two execution layouts share this module:
//! - [`run_device_compact`]: device-resident frontiers (`cur`, `cand`, `next` stay in discrete
//!   GPU memory — used by CUDA `--compact`).
//! - [`run_host_compact`]: host-chunked frontiers over a [`crate::spill::SpillDevice`] (used by
//!   Metal `--compact` on unified memory, where fixed GPU buffers expand arbitrary frontier widths).

use std::collections::VecDeque;
use std::time::Instant;

use eyre::{Result, bail};
use serde_json::{Value, json};
use warpspec_lir::meta::{ModelMeta, Stop, ViewMode};
use warpspec_store::cset;
use warpspec_store::spill::{Counts, Expanded, Faults, Misses, batch_len, grow_span, par_sort};

use crate::abi::{ERR_SET_FULL, inv_code, span_full};
use crate::error::{Limit, SearchError};
use crate::spill::{SpillAdapter, SpillDevice};
use crate::{Progress, Totals, level_stop};

/// Configuration for [`run_device_compact`].
#[derive(Clone, Copy, Debug)]
pub struct DeviceCompactConfig {
    pub slots: u64,
    pub frontier: u64,
    pub cands: u64,
    pub buckets: u64,
    pub levels: bool,
    pub progress: Option<Progress>,
}

impl DeviceCompactConfig {
    fn level_errors(&self, full: u64, reported: u64, next: u64, sym_overflowed: bool) -> u64 {
        let lost = full | span_full(reported, next, self.frontier);
        if sym_overflowed {
            lost | (reported & ERR_SET_FULL)
        } else {
            reported | lost
        }
    }

    /// The capacity errors of an expansion that needed `needed` candidates. The device counts
    /// the ones its buffer had no room for too, in 64 bits, so the count neither wraps nor
    /// stops at the buffer's size, and a level that lost one never looks complete
    fn candidate_errors(&self, symmetry: bool, err: u64, needed: u64) -> u64 {
        // winner indices must fit in a device word
        let available = if symmetry {
            self.cands.min(u64::from(u32::MAX))
        } else {
            self.cands
        };
        span_full(err, needed, available)
    }
}

/// Outcome of [`run_device_compact`].
#[derive(Clone, Debug)]
pub struct DeviceCompactOutcome {
    pub totals: Totals,
    pub stop: Option<Stop>,
    pub device: String,
    pub setup_s: f64,
    pub seconds: f64,
    pub per_level: Vec<Value>,
    pub extra: Value,
}

/// Backend operations for [`run_device_compact`] (all frontiers resident in GPU VRAM).
pub trait CompactDevice {
    type Error: From<warpspec_lir::meta::InitError>;

    fn device_name(&self) -> String;
    fn stopped_error(msg: String) -> Self::Error;

    fn capacity_limit_error(_kind: warpspec_abi::CapacityKind, msg: String) -> Self::Error {
        Self::stopped_error(msg)
    }

    /// Upload `meta.init` into `cur` and seed `init_pruned_stats(meta)` into `stats`.
    fn seed_init(&mut self, meta: &ModelMeta) -> Result<(), Self::Error>;

    /// Launch `seed` or `expand` from `cur` (`n` states) into `cand` through the level table
    /// with deferred invariant checking.
    fn expand(&mut self, seed: bool, n: u64) -> Result<(), Self::Error>;

    /// Read `(n_cand, err_bits)` after `expand`, `n_cand` counting the candidates past the
    /// buffer's end too.
    fn read_expand_header(&self) -> Result<(u64, u64), Self::Error>;

    /// Zero `next_len`.
    fn zero_next_len(&mut self) -> Result<(), Self::Error>;

    /// Launch `filter` on `cand[..n_cand]` into `next` against the compact set, then return `n_next`.
    fn filter(&mut self, n_cand: u64) -> Result<u64, Self::Error>;

    /// Launch deferred invariant check `ws_check` on `next[..n_next]`.
    fn check(&mut self, n_next: u64) -> Result<(), Self::Error>;

    /// Read full `[gen_all, gen_in, added, err, inv_key]` from `stats` and `[lost, _, distinct, err]` from `fstats`.
    fn read_stats_pair(&self) -> Result<([u64; 5], [u64; 4]), Self::Error>;

    /// Insert `next[..n_next]` into the compact set and return `fstats` `[lost, _, distinct, err]`.
    fn vinsert(&mut self, n_next: u64) -> Result<[u64; 4], Self::Error>;

    /// Zero the per-level deduplication table.
    fn zero_table(&mut self) -> Result<(), Self::Error>;

    /// Synchronize the device (used for accurate `--levels` timing).
    fn synchronize(&self) -> Result<(), Self::Error>;

    /// Swap `cur` and `next` buffers and zero `cand_len` for the next level.
    fn swap_frontiers(&mut self) -> Result<(), Self::Error>;

    /// Evaluate Init fingerprints and invariant codes (for `resolve_init_stop`).
    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;

    /// Copy `n_cand` ordered seed states from `cand` into `next` (used at depth 0 under
    /// `SYMMETRY` when the compact set is empty so `ws_filter` does not scramble Init order).
    fn sym_seed_to_next(&mut self, n_cand: u64) -> Result<(), Self::Error>;

    /// Expand `n` parents from `cur` against the read-only compact set into `cand`, `cand_fp`,
    /// `cand_key` (used at levels >= 1 under `SYMMETRY`).
    fn sym_expand(&mut self, n: u64) -> Result<(), Self::Error>;

    /// Read `(cand_fp[0..n_cand], cand_key[0..n_cand])` produced by `sym_expand`.
    fn sym_read_candidates(&self, n_cand: u64) -> Result<(Vec<u64>, Vec<u64>), Self::Error>;

    /// Gather winning candidate indices `winners` from `cand` into `next[0..winners.len()]` in
    /// exact `(parent, succ)` order (writing only entries `< frontier` and setting
    /// `ERR_FRONTIER_FULL` if `winners.len() > frontier`) and check their invariants into `stats`.
    fn sym_gather_and_check(&mut self, winners: &[u32]) -> Result<(), Self::Error>;
}

/// Runs the three-phase device-resident compact search: per level, expand `cur` into `cand`
/// through the level table, filter `cand` into `next` against the compact set, check deferred
/// invariants, and insert `next` into the compact set.
pub fn run_device_compact<D: CompactDevice>(
    dev: &mut D,
    meta: &ModelMeta,
    cfg: &DeviceCompactConfig,
    t_setup: Instant,
) -> Result<DeviceCompactOutcome, D::Error> {
    crate::search_checks(meta).map_err(|e| D::stopped_error(e.to_string()))?;
    meta.refuse_under_view(ViewMode::Compact)
        .map_err(|why| D::stopped_error(why.into()))?;
    let g = cset::Geo::new(cfg.buckets);
    let n_init = meta.init_states() as u64;
    if n_init > cfg.frontier.min(cfg.cands) {
        return Err(D::capacity_limit_error(
            warpspec_abi::CapacityKind::FrontierOverflow,
            "frontier or candidate buffer smaller than Init".into(),
        ));
    }
    let device = dev.device_name();
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    dev.seed_init(meta)?;
    dev.expand(true, n_init)?;

    let mut tot = Totals::default();
    let mut per_level = Vec::new();
    let report = |tot: &Totals| {
        json!({
            "level_slots": cfg.slots,
            "candidates": cfg.cands,
            "compact": {
                "buckets": g.nb,
                "entry_bits": g.wbits,
                "per_bucket": g.per,
                "bytes": g.bytes(),
                "bytes_per_state": g.bytes() as f64 / tot.distinct.max(1) as f64,
                "load": tot.distinct as f64 / (g.nb * g.per as u64) as f64,
            }
        })
    };
    let mut distinct = 0u64;

    loop {
        let t_level = Instant::now();
        let (n_cand, expand_err) = dev.read_expand_header()?;
        let full = cfg.candidate_errors(meta.symmetry, expand_err, n_cand);
        // a missing candidate might have won its orbit, so checking another copy could
        // report a failure that the ordered search never sees
        dev.zero_next_len()?;
        let sym_overflowed = meta.symmetry && full != 0;
        let n_next = if sym_overflowed {
            0
        } else if meta.symmetry && tot.depth == 0 {
            let keep = n_cand.min(cfg.frontier);
            dev.sym_seed_to_next(keep)?;
            dev.check(keep)?;
            n_cand
        } else if meta.symmetry {
            let (fps, keys) = dev.sym_read_candidates(n_cand)?;
            let winners =
                crate::symmetry::read_winners(n_cand, &fps, &keys).map_err(D::stopped_error)?;
            let n_win = winners.len() as u64;
            if n_win > 0 {
                dev.sym_gather_and_check(&winners)?;
            }
            n_win
        } else {
            let n_next = dev.filter(n_cand.min(cfg.cands))?;
            dev.check(n_next.min(cfg.frontier))?;
            n_next
        };

        let (st, f) = dev.read_stats_pair()?;
        let reported = expand_err | st[3] | f[3];
        let err = cfg.level_errors(full, reported, n_next, sym_overflowed);
        if err != 0 {
            let inv = if sym_overflowed { 0 } else { inv_code(st[4]) };
            let stop = level_stop(meta, tot.depth, Stop::new(err, inv), |init| {
                dev.eval_init(init)
            })?;
            tot.gen_all = st[0].saturating_add(meta.init_generated);
            tot.gen_in = st[1];
            tot.distinct = distinct;
            let extra = report(&tot);
            return Ok(DeviceCompactOutcome {
                totals: tot,
                stop: Some(stop),
                device,
                setup_s,
                seconds: start.elapsed().as_secs_f64(),
                per_level,
                extra,
            });
        }
        let f = dev.vinsert(n_next)?;
        if f[3] & ERR_SET_FULL != 0 {
            // In non-symmetry mode f[2] tracks cumulative distinct states across filter calls;
            // in symmetry mode we track `distinct` directly on the host.
            let lost = f[0];
            let held = if meta.symmetry {
                distinct + n_next - lost
            } else {
                f[2] - lost
            };
            let cap = g.nb * g.per as u64;
            return Err(D::capacity_limit_error(
                warpspec_abi::CapacityKind::CompactSetFull,
                format!(
                    "compact set full at depth {}: {lost} states found no entry with {held} of {cap} held (load {:.4}, {} buckets of {})",
                    tot.depth,
                    held as f64 / cap as f64,
                    g.nb,
                    g.per
                ),
            ));
        }
        distinct = if meta.symmetry {
            distinct + n_next
        } else {
            f[2]
        };

        // The level table only deduplicates within a level (unused past depth 0 under SYMMETRY).
        if !meta.symmetry || tot.depth == 0 {
            dev.zero_table()?;
        }
        if cfg.levels {
            dev.synchronize()?;
            let ms = t_level.elapsed().as_secs_f64() * 1e3;
            eprintln!(
                "level {} candidates {n_cand} new {n_next} ms {ms:.3}",
                tot.depth
            );
            per_level.push(json!([tot.depth, n_cand, n_next, ms]));
        }

        if tot.depth == 0 {
            tot.init = n_next;
        }
        if n_next == 0 {
            let (st, _) = dev.read_stats_pair()?;
            tot.gen_all = st[0].saturating_add(meta.init_generated);
            tot.gen_in = st[1];
            tot.distinct = distinct;
            break;
        }
        tot.depth += 1;
        tot.widest = tot.widest.max(n_next);
        if let Some(p) = cfg.progress {
            p(
                tot.depth,
                st[0].saturating_add(meta.init_generated),
                distinct,
                n_next,
            );
        }
        dev.swap_frontiers()?;
        if meta.symmetry {
            dev.sym_expand(n_next)?;
        } else {
            dev.expand(false, n_next)?;
        }
    }

    let extra = report(&tot);
    Ok(DeviceCompactOutcome {
        totals: tot,
        stop: None,
        device,
        setup_s,
        seconds: start.elapsed().as_secs_f64(),
        per_level,
        extra,
    })
}

/// How [`run_host_compact`] ended.
pub enum HostCompactOutcome {
    Done { totals: Totals, levels: Vec<Value> },
    Stopped { stop: Stop },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DrainKind {
    More,
    Last,
}

enum Halt {
    Stop(Stop),
    Fail(eyre::Report),
}

impl<E: Into<eyre::Report>> From<E> for Halt {
    fn from(e: E) -> Self {
        Halt::Fail(e.into())
    }
}

/// In-memory frontier of packed state chunks.
struct MemFrontier {
    w: usize,
    chunk_words: usize,
    open: Vec<u64>,
    sealed: VecDeque<Vec<u64>>,
    states: u64,
}

fn chunk_capacity(need: usize, current: usize, limit: usize) -> usize {
    need.max(current.saturating_mul(2)).min(limit)
}

impl MemFrontier {
    fn new(w: usize, chunk: usize) -> Result<Self> {
        Ok(Self {
            w,
            chunk_words: w
                .checked_mul(chunk)
                .filter(|&n| n != 0)
                .ok_or_else(|| eyre::eyre!("invalid compact chunk size"))?,
            open: Vec::new(),
            sealed: VecDeque::new(),
            states: 0,
        })
    }

    fn push(&mut self, mut words: &[u64]) -> Result<()> {
        self.states += (words.len() / self.w) as u64;
        while !words.is_empty() {
            let room = self.chunk_words - self.open.len();
            let (a, b) = words.split_at(room.min(words.len()));
            let need = self.open.len() + a.len();
            if need > self.open.capacity() {
                let cap = chunk_capacity(need, self.open.capacity(), self.chunk_words);
                self.open
                    .try_reserve_exact(cap - self.open.len())
                    .map_err(|e| {
                        eyre::eyre!("the compact queue's open chunk of {cap} words: {e}")
                    })?;
            }
            self.open.extend_from_slice(a);
            words = b;
            if self.open.len() == self.chunk_words {
                self.seal();
            }
        }
        Ok(())
    }

    fn seal(&mut self) {
        if !self.open.is_empty() {
            let mut v = std::mem::take(&mut self.open);
            v.shrink_to_fit();
            self.sealed.push_back(v);
        }
    }

    fn pop(&mut self) -> Option<Vec<u64>> {
        self.sealed.pop_front()
    }
}

struct HostCompact<'a, D: SpillDevice> {
    adapter: &'a mut SpillAdapter<D>,
    w: usize,
    chunk: usize,
    batch: usize,
    span: usize,
    streak: u32,
    threads: usize,
    depth: u64,
    held: u64,
    set_full: Option<Limit>,
    levels: Option<Vec<Value>>,
    init_faults: Faults,
    orbits: bool,
    blind: Option<eyre::Report>,
}

/// Runs a host-chunked compact search without spilling (`--compact` without `--spill`) on
/// `adapter`. Frontier chunks stay in host RAM and a full compact set stops with
/// [`Limit::SetFull`]; a single state overflowing the level table or candidate buffer stops
/// with [`Limit::Span`].
pub fn run_host_compact<D: SpillDevice>(
    adapter: &mut SpillAdapter<D>,
    meta: &ModelMeta,
    threads: usize,
    levels: bool,
) -> Result<HostCompactOutcome> {
    crate::search_checks(meta).map_err(|e| eyre::eyre!("{e}"))?;
    meta.refuse_under_view(ViewMode::Compact)
        .map_err(|why| eyre::eyre!(why))?;
    adapter.claim_run(meta.symmetry, false)?;
    let w = adapter.dev().words();
    let chunk = adapter.dev().chunk().max(1);
    let batch = batch_len(w, chunk, 0) * 4;
    let init_pruned = crate::init_pruned_stop(meta)?;
    let mut s = HostCompact {
        adapter,
        w,
        chunk,
        batch,
        span: chunk,
        streak: 0,
        threads: threads.max(1),
        depth: 0,
        held: 0,
        set_full: None,
        levels: levels.then(Vec::new),
        init_faults: Faults {
            err: init_pruned.err,
            inv: init_pruned.inv,
        },
        orbits: meta.symmetry,
        blind: None,
    };

    let mut tot = Totals::default();
    match s.run(meta, &mut tot) {
        Ok(()) => Ok(HostCompactOutcome::Done {
            totals: tot,
            levels: s.levels.unwrap_or_default(),
        }),
        Err(Halt::Stop(stop)) => {
            let stop = level_stop(meta, s.depth, stop, |init| {
                s.adapter.dev().eval_init(init).map_err(Into::into)
            })?;
            Ok(HostCompactOutcome::Stopped { stop })
        }
        Err(Halt::Fail(e)) => Err(e),
    }
}

impl<D: SpillDevice> HostCompact<'_, D> {
    fn run(&mut self, meta: &ModelMeta, tot: &mut Totals) -> Result<(), Halt> {
        let mut cur = MemFrontier::new(self.w, self.chunk)?;
        cur.push(&meta.init)?;
        cur.seal();
        let (c, mut cur) = self.level(cur, true)?;
        tot.gen_all = meta.init_generated;
        tot.gen_in = tot.gen_in.saturating_add(c.gen_in);
        tot.init = cur.states;
        tot.distinct += cur.states;
        while cur.states > 0 {
            tot.depth += 1;
            tot.widest = tot.widest.max(cur.states);
            self.depth = tot.depth;
            self.adapter
                .dev()
                .progress(tot.depth, tot.gen_all, tot.distinct, cur.states);
            let (c, next) = self.level(cur, false)?;
            tot.gen_all = tot.gen_all.saturating_add(c.gen_all);
            tot.gen_in = tot.gen_in.saturating_add(c.gen_in);
            tot.distinct += next.states;
            cur = next;
        }
        Ok(())
    }

    fn level(&mut self, mut cur: MemFrontier, seed: bool) -> Result<(Counts, MemFrontier), Halt> {
        self.adapter.begin_level(self.depth);
        let t = Instant::now();
        let width = cur.states;
        let mut next = MemFrontier::new(self.w, self.chunk)?;
        let mut acc = Counts::default();
        let mut misses = Misses::default();
        if seed {
            acc.expand.add(self.init_faults);
        }
        while let Some(words) = cur.pop() {
            if self.orbits && self.limit().is_some() {
                break;
            }
            self.expand(&words, seed, &mut misses, &mut acc, &mut next)?;
        }

        self.drain(&mut misses, &mut next, &mut acc, DrainKind::Last)?;
        let had_blind = self.blind.is_some();
        if let Some(e) = self.blind.take() {
            eprintln!(
                "warning: a compact insert failed once the level had already failed ({e:#}), so the level's later states went unchecked and TLC may report another of its failures"
            );
        }
        // Under SYMMETRY, if a single-state span overflowed and dropped unchecked misses from
        // this level, never return a spec verdict (such as a deadlock on a parent after an
        // unchecked invariant-violating successor); return the capacity stop alone.
        if self.orbits
            && let Some(l) = self.limit()
        {
            return Err(Halt::Fail(l.into()));
        }
        let mut f = acc.expand;
        f.add(acc.reached);
        if f.err != 0 {
            // Preserve any capacity overflow that dropped candidates or compact-set entries in
            // this level so the caller knows deferred invariant checks were skipped.
            f.err |= self.adapter.overflow_bits();
            if self.set_full.is_some() || had_blind {
                f.err |= ERR_SET_FULL;
            }
            return Err(Halt::Stop(Stop::new(f.err, f.inv)));
        }
        if let Some(l) = self.limit() {
            return Err(Halt::Fail(l.into()));
        }
        next.seal();
        self.adapter.end_level()?;
        if let Some(l) = &mut self.levels {
            let ms = t.elapsed().as_secs_f64() * 1e3;
            eprintln!(
                "level {} states {width} new {} ms {ms:.3}",
                self.depth, next.states
            );
            l.push(json!([self.depth, width, next.states, ms]));
        }
        Ok((acc, next))
    }

    fn expand(
        &mut self,
        words: &[u64],
        seed: bool,
        out: &mut Misses,
        acc: &mut Counts,
        next: &mut MemFrontier,
    ) -> Result<(), Halt> {
        let w = self.w;
        let n = words.len() / w;
        let mut a = 0;
        while a < n {
            if self.orbits && self.limit().is_some() {
                break;
            }
            let b = a + self.span.min(n - a);
            let kept = out.fps.len();
            match self.adapter.expand(&words[a * w..b * w], seed, out)? {
                Expanded::Done(c) => {
                    acc.add_generated(c);
                    acc.expand.add(c.expand);
                    acc.reached.add(c.reached);
                    a = b;
                    self.spanned(out, next, acc)?;
                    (self.span, self.streak) = grow_span(self.span, self.chunk, self.streak);
                }
                Expanded::Overflow(o) if b - a == 1 => {
                    self.adapter.last_overflow().ok_or_else(|| {
                        eyre::eyre!("a single-parent overflow has no device limit")
                    })?;
                    if !self.orbits {
                        acc.expand.add(o.before);
                    }
                    a = b;
                    self.spanned(out, next, acc)?;
                    if self.orbits {
                        break;
                    }
                }
                Expanded::Overflow(_) => {
                    out.truncate(kept, w);
                    self.span = (b - a) / 2;
                    self.streak = 0;
                }
            }
        }
        Ok(())
    }

    fn spanned(
        &mut self,
        out: &mut Misses,
        next: &mut MemFrontier,
        acc: &mut Counts,
    ) -> Result<()> {
        if self.blinded() {
            out.words.clear();
            out.fps.clear();
        } else if out.fps.len() >= self.batch {
            self.drain(out, next, acc, DrainKind::More)?;
        }
        Ok(())
    }

    fn drain(
        &mut self,
        m: &mut Misses,
        next: &mut MemFrontier,
        acc: &mut Counts,
        kind: DrainKind,
    ) -> Result<()> {
        let n = m.fps.len();
        if n == 0 {
            return Ok(());
        }
        if self.blinded() {
            m.words.clear();
            m.fps.clear();
            return Ok(());
        }

        let mut keep = vec![false; n];
        {
            let mut pairs: Vec<(u64, u64)> = m
                .fps
                .iter()
                .enumerate()
                .map(|(i, &f)| (f, i as u64))
                .collect();
            par_sort(&mut pairs, |p| p.0, self.threads);
            pairs.dedup_by_key(|p| p.0);
            for p in &pairs {
                keep[p.1 as usize] = true;
            }
        }

        let w = self.w;
        let mut kept = 0;
        for i in (0..n).filter(|&i| keep[i]) {
            if i != kept {
                m.words.copy_within(i * w..(i + 1) * w, kept * w);
                m.fps[kept] = m.fps[i];
            }
            kept += 1;
        }
        m.words.truncate(kept * w);
        m.fps.truncate(kept);
        let fresh = std::mem::take(m);

        acc.reached.add(self.adapter.check_new(&fresh.words)?);
        let has_err = (acc.expand.err | acc.reached.err) != 0;
        if has_err || self.limit().is_some() {
            if kind == DrainKind::Last {
                return Ok(());
            }
            if let Err(e) = self.insert(&fresh.words, &fresh.fps) {
                self.blind = Some(e);
            }
            return Ok(());
        }
        next.push(&fresh.words)?;
        self.insert(&fresh.words, &fresh.fps)
    }

    fn limit(&self) -> Option<Limit> {
        self.adapter
            .last_overflow()
            .map(Limit::Span)
            .or(self.set_full)
    }

    fn blinded(&self) -> bool {
        self.blind.is_some() || (self.orbits && self.limit().is_some())
    }

    fn insert(&mut self, words: &[u64], fps: &[u64]) -> Result<()> {
        if fps.is_empty() {
            return Ok(());
        }
        self.held += fps.len() as u64;
        let lost = self.adapter.insert_all(words, fps)?;
        if lost > 0 {
            self.held -= lost;
            if self.set_full.is_none() {
                let g = self.adapter.dev().geo();
                self.set_full = Some(Limit::SetFull {
                    depth: self.depth,
                    lost,
                    held: self.held,
                    cap: g.nb * g.per as u64,
                    buckets: g.nb,
                    per: g.per,
                });
            }
        }
        Ok(())
    }
}

/// Validates `--compact` bucket bounds before starting a compact or spill search.
pub fn validate_buckets(nb: u64) -> Result<(), SearchError> {
    if !(cset::MIN_NB..=1 << 32).contains(&nb) {
        return Err(SearchError::Stopped(format!(
            "--compact takes {}..=2^32 buckets",
            cset::MIN_NB
        )));
    }
    Ok(())
}

/// Formats a compact-set report object for JSON summaries.
pub fn compact_report(g: cset::Geo, distinct: Option<u64>) -> Value {
    let mut obj = json!({
        "buckets": g.nb,
        "entry_bits": g.wbits,
        "per_bucket": g.per,
        "bytes": g.bytes(),
    });
    if let Some(d) = distinct {
        obj["bytes_per_state"] = json!(g.bytes() as f64 / d.max(1) as f64);
        obj["load"] = json!(d as f64 / (g.nb * g.per as u64) as f64);
    }
    obj
}

/// Refuses empty chunks in `validate_chunk`.
pub fn validate_non_zero(val: u64, msg: &str) -> Result<()> {
    if val == 0 {
        bail!("{msg}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{ERR_FRONTIER_FULL, ERR_INVARIANT};

    #[test]
    fn frontier_rejects_a_wrapped_word_count() {
        assert!(MemFrontier::new(2, usize::MAX / 2 + 1).is_err());
        assert_eq!(MemFrontier::new(2, 8).unwrap().chunk_words, 16);
    }

    fn config(frontier: u64, cands: u64) -> DeviceCompactConfig {
        DeviceCompactConfig {
            slots: 64,
            frontier,
            cands,
            buckets: 16,
            levels: false,
            progress: None,
        }
    }

    #[test]
    fn a_candidate_count_past_its_buffer_or_a_device_word_is_a_full_frontier() {
        let word = u64::from(u32::MAX);
        let small = config(8, 8);
        let wide = config(8, 1 << 40);
        for symmetry in [false, true] {
            assert_eq!(small.candidate_errors(symmetry, 0, 8), 0);
            // the low word of each count would fit, so a wrapped one would pass
            for needed in [9, word + 1, word + 9, u64::MAX] {
                assert_eq!(
                    small.candidate_errors(symmetry, 0, needed),
                    ERR_FRONTIER_FULL,
                    "{symmetry} {needed}"
                );
            }
        }
        // a winner's index is one device word, so only an orbit search stops there
        assert_eq!(wide.candidate_errors(true, 0, word), 0);
        assert_eq!(wide.candidate_errors(true, 0, word + 1), ERR_FRONTIER_FULL);
        assert_eq!(wide.candidate_errors(false, 0, word + 1), 0);
        assert_eq!(
            wide.level_errors(0, 0, word + 1, false),
            ERR_FRONTIER_FULL,
            "the next frontier's count is not truncated either"
        );
    }

    #[test]
    fn incomplete_orbits_keep_all_capacity_flags() {
        let cfg = config(8, 8);
        let full = cfg.candidate_errors(true, 0, 9);
        assert_eq!(
            cfg.level_errors(full, ERR_SET_FULL | ERR_INVARIANT, 0, true),
            ERR_SET_FULL | ERR_FRONTIER_FULL
        );
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL};

    #[kani::proof]
    fn candidates() {
        let cfg = DeviceCompactConfig {
            slots: 0,
            frontier: kani::any(),
            cands: kani::any(),
            buckets: cset::MIN_NB,
            levels: false,
            progress: None,
        };
        let symmetry: bool = kani::any();
        let err: u64 = kani::any();
        let needed: u64 = kani::any();
        let full = cfg.candidate_errors(symmetry, err, needed);
        let missing = needed > cfg.cands || (symmetry && needed > u64::from(u32::MAX));
        assert!(full & ERR_TABLE_FULL == err & ERR_TABLE_FULL);
        assert!((full & ERR_FRONTIER_FULL != 0) == (missing || err & ERR_FRONTIER_FULL != 0));
        let next: u64 = kani::any();
        let reported = err | kani::any::<u64>();
        let level = cfg.level_errors(full, reported, next, symmetry && full != 0);
        let capacity = ERR_TABLE_FULL | ERR_FRONTIER_FULL | ERR_SET_FULL;
        let extra = if missing || next > cfg.frontier {
            ERR_FRONTIER_FULL
        } else {
            0
        };
        assert!(level & capacity == (reported & capacity) | extra);
        kani::cover!(symmetry && missing && reported == ERR_SET_FULL);
        kani::cover!(symmetry && needed > u64::from(u32::MAX) && needed <= cfg.cands && err == 0);
        kani::cover!(!symmetry && full == 0 && needed == u64::MAX);
        kani::cover!(needed > cfg.cands && err == ERR_TABLE_FULL);
    }

    #[kani::proof]
    fn generated() {
        let mut a = Counts {
            gen_all: kani::any(),
            gen_in: kani::any(),
            ..Counts::default()
        };
        let b = Counts {
            gen_all: kani::any(),
            gen_in: kani::any(),
            ..Counts::default()
        };
        let all = u128::from(a.gen_all) + u128::from(b.gen_all);
        let inside = u128::from(a.gen_in) + u128::from(b.gen_in);
        a.add_generated(b);
        let max = u128::from(u64::MAX);
        assert!(u128::from(a.gen_all) == all.min(max));
        assert!(u128::from(a.gen_in) == inside.min(max));
        kani::cover!(all > max && inside < max);
        kani::cover!(inside > max && all > max);
    }

    #[kani::proof]
    fn expansion_growth() {
        let span: usize = kani::any();
        let chunk: usize = kani::any();
        let streak: u32 = kani::any();
        kani::assume(0 < span && span <= chunk);
        let (width, n) = grow_span(span, chunk, streak);
        assert!(span <= width && width <= chunk);
        if streak >= 15 && span < chunk {
            assert!(width as u128 == (2 * span as u128).min(chunk as u128) && n == 0);
        } else {
            assert!(
                width == span && u64::from(n) == (u64::from(streak) + 1).min(u64::from(u32::MAX))
            );
        }
        kani::cover!(streak == u32::MAX && n == u32::MAX);
        kani::cover!(width > span && width == chunk);
    }

    #[kani::proof]
    fn frontier_growth() {
        let current: usize = kani::any();
        let need: usize = kani::any();
        let limit: usize = kani::any();
        kani::assume(current < need && need <= limit);
        let cap = chunk_capacity(need, current, limit);
        assert!(need <= cap && cap <= limit);
        kani::cover!(current > usize::MAX / 2);
        kani::cover!(cap == limit && need < limit);
    }
}
