//! Direct parallel atomic-bitmap BFS fast path for plain passing searches
//!
//! When a quiet model runs plain BFS with a dense 1-word bitmap (`!SYMMETRY`, `!VIEW`, no
//! liveness, no checkpoints, no full graph / seen-states capture, and no frontier limit),
//! intra-level discovery order cannot affect passing totals (`generated`, `distinct`, `depth`,
//! `widest`). Workers expand chunks of the current level directly against the lock-free
//! `AtomicBitmap` using test-and-test-and-set, storing newly discovered 1-word states in
//! worker-local `Vec<P::St>` shards swapped in O(1) between levels. On any suspect condition
//! (deadlock, invariant/action-property failure, overflow, pruned failure, or key outside the
//! bitmap), the fast path aborts cleanly without mutating the caller's frontier or lineage so
//! the caller resets the bitmap and finishes through the exact one-worker-order engine

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};

use color_eyre::eyre::Result;
use warpspec_abi::search_counts::{BfsFrontier, ExpansionDelta, InitPrefix, VisitEnd, WorkerStop};
use warpspec_store::dense::{AtomicBitmap, Insert};

use super::pool::Pool;
use super::route::Quiet;
use super::span::Checks;
use crate::check_order::eval_action_props;
use crate::generated::{GenSink, Spec};

/// States a worker claims at a time during a wide level
const CHUNK: usize = 256;
/// Minimum level width to wake the worker pool; narrower levels run on the calling thread
const PARALLEL_MIN: usize = 512;

/// Completed totals from a passing fast bitmap BFS
pub(super) struct FastTotals {
    pub(super) totals: WorkerStop,
    pub(super) kept: u64,
    pub(super) widest: u64,
}

/// Padded per-worker output buffer to avoid false sharing across threads
#[repr(align(128))]
struct Shard<St> {
    next: Vec<St>,
    bits: Vec<u64>,
    generated: u64,
    kept: u64,
    inserted: u64,
}

impl<St> Shard<St> {
    fn new(step_words: usize) -> Self {
        Self {
            next: Vec::new(),
            bits: vec![0; step_words],
            generated: 0,
            kept: 0,
            inserted: 0,
        }
    }
}

struct Sink<'a, P: Spec> {
    bits: &'a AtomicBitmap,
    parent: &'a P::St,
    next: &'a mut Vec<P::St>,
    step_bits: &'a mut [u64],
    has_invariants: bool,
    check_actions: bool,
    generated: u64,
    kept: u64,
    inserted: u64,
    suspect: bool,
}

impl<P: Spec> GenSink<P::St> for Sink<'_, P> {
    #[inline(always)]
    fn generated(&mut self) {
        self.generated += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: &P::St) {
        self.kept += 1;
        if self.suspect {
            return;
        }
        if self.check_actions && eval_action_props::<P>(self.parent, s, self.step_bits).is_some() {
            self.suspect = true;
            return;
        }
        let word = s.as_ref()[0];
        // test-and-test-and-set avoids atomic write invalidations on already-visited states
        if self.bits.contains(word) {
            return;
        }
        match self.bits.insert(word) {
            Insert::Present => {}
            Insert::Added => {
                if self.has_invariants && P::invariants_hold(s) != 0 {
                    self.suspect = true;
                    return;
                }
                self.next.push(*s);
                self.inserted += 1;
            }
            Insert::Outside => {
                self.suspect = true;
            }
        }
    }

    fn overflow(&mut self) {
        self.suspect = true;
    }

    fn pruned(&mut self, _: u32) {
        self.suspect = true;
    }
}

fn expand_slice<P: Spec>(
    parents: &[P::St],
    bitmap: &AtomicBitmap,
    shard: &mut Shard<P::St>,
    checks: Checks,
    has_invariants: bool,
    aborted: &AtomicBool,
) -> bool {
    let mut gen_total = 0u64;
    let mut kept_total = 0u64;
    let mut ins_total = 0u64;
    for parent in parents {
        if aborted.load(Ordering::Relaxed) {
            return false;
        }
        let mut sink = Sink::<P> {
            bits: bitmap,
            parent,
            next: &mut shard.next,
            step_bits: &mut shard.bits,
            has_invariants,
            check_actions: checks.actions,
            generated: 0,
            kept: 0,
            inserted: 0,
            suspect: false,
        };
        let n = P::successors(parent, true, &mut sink);
        if sink.suspect || (checks.deadlock && (n == 0 || sink.generated == 0)) {
            aborted.store(true, Ordering::Relaxed);
            return false;
        }
        gen_total += sink.generated;
        kept_total += sink.kept;
        ins_total += sink.inserted;
    }
    shard.generated += gen_total;
    shard.kept += kept_total;
    shard.inserted += ins_total;
    true
}

/// Finishes a plain bitmap BFS starting right after row 0 was expanded in order.
/// Returns `Ok(None)` if any suspect condition requires falling back to exact ordered search.
#[allow(clippy::too_many_arguments)]
pub(super) fn run<P: Spec>(
    pool: &mut Pool<'_>,
    bitmap: &AtomicBitmap,
    prefix: InitPrefix,
    mut level: BfsFrontier,
    mut dequeued: u64,
    mut change: ExpansionDelta,
    mut totals: WorkerStop,
    mut kept_total: u64,
    mut widest: u64,
    remaining_in_level: Vec<P::St>,
    seeded_next_level: Vec<P::St>,
    checks: Checks,
    _: Quiet,
) -> Result<Option<FastTotals>> {
    let workers = pool.workers().get();
    let has_invariants = !P::meta().invariant_names.is_empty();
    let step_words = P::meta().live.step_atoms.div_ceil(64).max(1);
    let mut cur_shards: Vec<Vec<P::St>> = (0..workers).map(|_| Vec::new()).collect();
    let mut out_shards: Vec<Mutex<Shard<P::St>>> =
        (0..workers).map(|_| Mutex::new(Shard::new(step_words))).collect();
    let mut chunks: Vec<(usize, usize, usize)> = Vec::new();
    let aborted = AtomicBool::new(false);

    // seed level 1 remainder and level 2 states already discovered by row 0
    if !remaining_in_level.is_empty() {
        cur_shards[0] = remaining_in_level;
        out_shards[0].get_mut().unwrap_or_else(PoisonError::into_inner).next = seeded_next_level;
    } else {
        // level 1 had only row 0; advance directly into level 2
        if totals.queue == 0 {
            return Ok(Some(FastTotals { totals, kept: kept_total, widest }));
        }
        level = BfsFrontier {
            initial: totals.initial,
            generated: totals.generated,
            distinct: totals.distinct,
            width: totals.queue.try_into()?,
            level: totals.diameter.try_into()?,
        };
        dequeued = 0;
        change = ExpansionDelta::default();
        widest = widest.max(level.width.get());
        cur_shards[0] = seeded_next_level;
    }

    loop {
        let level_len: usize = cur_shards.iter().map(Vec::len).sum();
        if level_len == 0 {
            break;
        }
        if dequeued == 0 {
            crate::progress::publish(crate::progress::Snapshot::Bfs {
                depth: level.level.get(),
                generated: totals.generated,
                distinct: totals.distinct,
                queue: totals.queue,
                init: Some(prefix.inserted),
                init_generated: Some(prefix.emitted),
            });
        }
        for slot in &mut out_shards {
            let s = slot.get_mut().unwrap_or_else(PoisonError::into_inner);
            s.generated = 0;
            s.kept = 0;
            s.inserted = 0;
        }

        if workers == 1 || level_len < PARALLEL_MIN {
            let shard = out_shards[0].get_mut().unwrap_or_else(PoisonError::into_inner);
            for src in &cur_shards {
                if !src.is_empty()
                    && !expand_slice::<P>(src, bitmap, shard, checks, has_invariants, &aborted)
                {
                    return Ok(None);
                }
            }
        } else {
            chunks.clear();
            for (si, src) in cur_shards.iter().enumerate() {
                let mut at = 0;
                while at < src.len() {
                    let end = (at + CHUNK).min(src.len());
                    chunks.push((si, at, end));
                    at = end;
                }
            }
            let next_chunk = AtomicUsize::new(0);
            let cur_ref = &cur_shards;
            let out_ref = &out_shards;
            let chunks_ref = &chunks;
            let aborted_ref = &aborted;
            pool.run(workers.min(chunks.len()), &|id| {
                let mut guard = out_ref[id.index()].lock().unwrap_or_else(PoisonError::into_inner);
                loop {
                    if aborted_ref.load(Ordering::Relaxed) {
                        return;
                    }
                    let idx = next_chunk.fetch_add(1, Ordering::Relaxed);
                    let Some(&(si, start, end)) = chunks_ref.get(idx) else {
                        return;
                    };
                    if !expand_slice::<P>(
                        &cur_ref[si][start..end],
                        bitmap,
                        &mut guard,
                        checks,
                        has_invariants,
                        aborted_ref,
                    ) {
                        return;
                    }
                }
            });
            if aborted.load(Ordering::Relaxed) {
                return Ok(None);
            }
        }

        let mut lvl_gen = 0u64;
        let mut lvl_kept = 0u64;
        let mut lvl_ins = 0u64;
        for (cur, out) in cur_shards.iter_mut().zip(out_shards.iter_mut()) {
            let shard = out.get_mut().unwrap_or_else(PoisonError::into_inner);
            let (Some(g), Some(k), Some(i)) = (
                lvl_gen.checked_add(shard.generated),
                lvl_kept.checked_add(shard.kept),
                lvl_ins.checked_add(shard.inserted),
            ) else {
                return Ok(None);
            };
            lvl_gen = g;
            lvl_kept = k;
            lvl_ins = i;
            cur.clear();
            std::mem::swap(cur, &mut shard.next);
        }

        let Some(delta) = ExpansionDelta::from_visit(lvl_gen, 0, lvl_ins, VisitEnd::Settled) else {
            return Ok(None);
        };
        let (Some(next_gen), Some(next_ins), Some(next_enq), Some(next_deq), Some(next_kept)) = (
            change.generated.checked_add(delta.generated),
            change.inserted.checked_add(delta.inserted),
            change.enqueued.checked_add(delta.enqueued),
            dequeued.checked_add(level_len as u64),
            kept_total.checked_add(lvl_kept),
        ) else {
            return Ok(None);
        };
        let next_change = ExpansionDelta { generated: next_gen, inserted: next_ins, enqueued: next_enq };
        let Some(next_totals) = level.at_stop(next_deq, next_change) else {
            return Ok(None);
        };
        totals = next_totals;
        kept_total = next_kept;

        if totals.queue == 0 {
            break;
        }
        level = BfsFrontier {
            initial: totals.initial,
            generated: totals.generated,
            distinct: totals.distinct,
            width: totals.queue.try_into()?,
            level: totals.diameter.try_into()?,
        };
        dequeued = 0;
        change = ExpansionDelta::default();
        widest = widest.max(level.width.get());
    }

    Ok(Some(FastTotals { totals, kept: kept_total, widest }))
}
