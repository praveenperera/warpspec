//! The compact search whose frontier lives in host memory, its candidates drained in batches

use std::collections::VecDeque;
use std::time::Instant;

use eyre::Result;
use serde_json::{Value, json};
use warpspec_lir::meta::{ModelMeta, Stop, ViewMode};
use warpspec_store::spill::{Counts, Expanded, Faults, Misses, batch_len, grow_span, par_sort};

use crate::abi::ERR_SET_FULL;
use crate::error::Limit;
use crate::spill::{SpillAdapter, SpillDevice};
use crate::{Totals, level_stop};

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
pub(super) struct MemFrontier {
    w: usize,
    pub(super) chunk_words: usize,
    open: Vec<u64>,
    sealed: VecDeque<Vec<u64>>,
    states: u64,
}

pub(super) fn chunk_capacity(need: usize, current: usize, limit: usize) -> usize {
    need.max(current.saturating_mul(2)).min(limit)
}

impl MemFrontier {
    pub(super) fn new(w: usize, chunk: usize) -> Result<Self> {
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

    pub(super) fn push(&mut self, mut words: &[u64]) -> Result<()> {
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
