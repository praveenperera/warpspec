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
use crate::Storage;
use crate::check_order::eval_action_props;
use crate::generated::{GenSink, Spec};

/// Whether a search may take the lock-free bitmap fast path. Requires plain in-memory bitmap
/// storage without spilling, frontiers, checkpoints, liveness, or full discovery retention
#[allow(clippy::too_many_arguments)]
pub(super) fn eligible(
    parallel: bool,
    has_bitmap: bool,
    plain: bool,
    no_live: bool,
    full_states: bool,
    keep_all: bool,
    checkpoint: bool,
    dfid: bool,
    custom_sizes: bool,
    storage: &Storage,
) -> bool {
    parallel
        && has_bitmap
        && plain
        && no_live
        && !full_states
        && !keep_all
        && !checkpoint
        && !dfid
        && !custom_sizes
        && storage.frontier.is_none()
        && storage.spill.is_none()
}

/// Maximum states a worker claims at a time during a wide level
const MAX_CHUNK: usize = 256;
/// Level width at or above which low-fanout levels still parallelize
const PARALLEL_MIN_ROWS: usize = 512;
/// Minimum estimated successors (`states * fanout`) to parallelize narrower levels, matching `span.rs`
const PARALLEL_WORK_MIN: usize = 1 << 11;
/// Target estimated successors per chunk so dense levels balance cleanly across workers
const CHUNK_WORK: usize = 1 << 11;

/// Per-chunk row count when a level has enough states or estimated work to parallelize, or
/// `None` when it should run serially on the calling thread
fn parallel_chunk_rows(level_len: usize, fanout: usize, workers: usize) -> Option<usize> {
    let fanout = fanout.max(1);
    let work = level_len.saturating_mul(fanout);
    if workers <= 1 || level_len <= 1 || (level_len < PARALLEL_MIN_ROWS && work < PARALLEL_WORK_MIN) {
        return None;
    }
    let by_work = (CHUNK_WORK / fanout).max(1);
    let by_workers = (level_len / workers.saturating_mul(2).max(1)).max(1);
    let floor = (level_len / workers.saturating_mul(64).max(1)).clamp(1, MAX_CHUNK);
    Some(by_work.min(by_workers).max(floor).clamp(1, MAX_CHUNK))
}

/// Completed totals from a passing fast bitmap BFS
pub(super) struct FastTotals {
    pub(super) totals: WorkerStop,
    pub(super) kept: u64,
    pub(super) widest: u64,
}

type Chunk = (usize, usize, usize);

#[derive(Clone, Copy)]
struct Limit(usize);

struct RetryOrdered;

impl Limit {
    fn push<T>(self, items: &mut Vec<T>, value: T) -> Result<(), RetryOrdered> {
        if items.len() == items.capacity() {
            let target = items.len().saturating_mul(2).max(8).min(self.0);
            if target <= items.len() {
                return Err(RetryOrdered);
            }
            items.try_reserve_exact(target - items.len()).map_err(|_| RetryOrdered)?;
        }
        items.push(value);
        Ok(())
    }
}

struct Buffers {
    shard: Limit,
    chunks: Limit,
}

impl Buffers {
    fn fit<St>(bytes: usize, workers: usize, step_words: usize) -> Option<Self> {
        let fixed = size_of::<Vec<St>>() + size_of::<Mutex<Shard<St>>>();
        let per_worker = fixed.checked_add(step_words.checked_mul(size_of::<u64>())?)?;
        let free = bytes.checked_sub(workers.checked_mul(per_worker)?)?;
        let chunks = free / 8;
        let states = (free - chunks) / workers / 2 / size_of::<St>();
        Some(Self { shard: Limit(states), chunks: Limit(chunks / size_of::<Chunk>()) })
    }
}

/// Padded per-worker output buffer to avoid false sharing across threads
#[repr(align(128))]
struct Shard<St> {
    limit: Limit,
    next: Vec<St>,
    bits: Vec<u64>,
    generated: u64,
    kept: u64,
    inserted: u64,
}

impl<St> Shard<St> {
    fn new(step_words: usize, limit: Limit) -> Result<Self, RetryOrdered> {
        let mut bits = Vec::new();
        bits.try_reserve_exact(step_words).map_err(|_| RetryOrdered)?;
        bits.resize(step_words, 0);
        Ok(Self {
            limit,
            next: Vec::new(),
            bits,
            generated: 0,
            kept: 0,
            inserted: 0,
        })
    }
}

struct Sink<'a, P: Spec> {
    bits: &'a AtomicBitmap,
    parent: &'a P::St,
    limit: Limit,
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
                if self.limit.push(self.next, *s).is_err() {
                    self.suspect = true;
                    return;
                }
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
            limit: shard.limit,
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

/// Runs a plain bitmap BFS starting from the current level's unexpanded rows (including row 0 on
/// a fresh search). Returns `Ok(None)` if any suspect condition requires falling back to exact
/// ordered search.
#[allow(clippy::too_many_arguments)]
pub(super) fn run<P: Spec>(
    pool: &mut Pool<'_, '_>,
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
    mut fanout: usize,
    checks: Checks,
    _: Quiet,
) -> Result<Option<FastTotals>> {
    let workers = pool.workers().get();
    let has_invariants = !P::meta().invariant_names.is_empty();
    let step_words = P::meta().live.step_atoms.div_ceil(64).max(1);
    let budget = crate::storage::bitmap_budget().bitmap_buffers();
    let Some(buffers) = Buffers::fit::<P::St>(budget, workers, step_words) else {
        return Ok(None);
    };
    let mut cur_shards = Vec::new();
    let mut out_shards = Vec::new();
    if remaining_in_level.capacity().max(seeded_next_level.capacity()) > buffers.shard.0
        || cur_shards.try_reserve_exact(workers).is_err()
        || out_shards.try_reserve_exact(workers).is_err()
    {
        return Ok(None);
    }
    for _ in 0..workers {
        let Ok(shard) = Shard::new(step_words, buffers.shard) else { return Ok(None) };
        cur_shards.push(Vec::new());
        out_shards.push(Mutex::new(shard));
    }
    let mut chunks = Vec::new();
    let aborted = AtomicBool::new(false);
    let mut expanded_rows = dequeued;

    // seed the current level's remaining states and any already-discovered next-level states
    if !remaining_in_level.is_empty() {
        cur_shards[0] = remaining_in_level;
        out_shards[0].get_mut().unwrap_or_else(PoisonError::into_inner).next = seeded_next_level;
    } else {
        // the current level has no remaining rows; advance directly into the next level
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

        if let Some(chunk_rows) = parallel_chunk_rows(level_len, fanout, workers) {
            chunks.clear();
            for (si, src) in cur_shards.iter().enumerate() {
                let mut at = 0;
                while at < src.len() {
                    let end = (at + chunk_rows).min(src.len());
                    if buffers.chunks.push(&mut chunks, (si, at, end)).is_err() {
                        return Ok(None);
                    }
                    at = end;
                }
            }
            let next_chunk = AtomicUsize::new(0);
            let cur_ref = &cur_shards;
            let out_ref = &out_shards;
            let chunks_ref = &chunks;
            let aborted_ref = &aborted;
            pool.share(workers.min(chunks.len()), &|id, took| {
                let mut guard = out_ref[id.index()].lock().unwrap_or_else(PoisonError::into_inner);
                loop {
                    if aborted_ref.load(Ordering::Relaxed) {
                        return;
                    }
                    let idx = next_chunk.fetch_add(1, Ordering::Relaxed);
                    let Some(&(si, start, end)) = chunks_ref.get(idx) else {
                        return;
                    };
                    took.set(true);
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
        } else {
            let shard = out_shards[0].get_mut().unwrap_or_else(PoisonError::into_inner);
            for src in &cur_shards {
                if !src.is_empty()
                    && !expand_slice::<P>(src, bitmap, shard, checks, has_invariants, &aborted)
                {
                    return Ok(None);
                }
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
        expanded_rows = expanded_rows.saturating_add(level_len as u64);
        fanout = (totals.generated.saturating_sub(prefix.emitted) / expanded_rows)
            .saturating_add(1)
            .min(usize::MAX as u64) as usize;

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

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroUsize;
    use std::path::PathBuf;

    use color_eyre::eyre::bail;
    use warpspec_abi::wire::claim::{
        BfsExit, Encoding, ExecutionId, Request, Search, SearchExit, StartupId,
    };
    use warpspec_store::dense::DenseKey;

    use crate::StorageTable;
    use crate::generated::{
        BuildOutcome, InitReplay, LiveMeta, ModelCode, OrderedBuild, OrderedWalk, OverflowAction,
        SpecMeta,
    };
    use crate::search::{Discoveries, InitEvidence, Properties, run_sized};

    const fn empty_live() -> LiveMeta {
        LiveMeta {
            on: false,
            state_atoms: 0,
            step_atoms: 0,
            atom_names: &[],
            fair: &[],
            init: &[],
            action: &[],
            checks: &[],
            tableau: None,
            solutions: &[],
            safety_sinks: &[],
        }
    }

    /// Dense 1-word fan-out graph parameterized by behavior:
    /// - `MODE = 0`: passing graph of 1,500 states (levels wide enough to exercise parallel chunks)
    /// - `MODE = 1`: invariant violation at state 700
    /// - `MODE = 2`: deadlock at state 650
    /// - `MODE = 3`: action property violation on transition `600 -> 601`
    /// - `MODE = 4`: passing dense small-row graph (levels of 100 states < 512, 50 successors each)
    /// - `MODE = 5`: dense small-row graph with invariant violation at state 275
    struct DenseModel<const MODE: u8>;

    impl<const MODE: u8> DenseModel<MODE> {
        fn next_states(x: u64) -> Vec<u64> {
            match MODE {
                0 | 1 | 3 => {
                    if x == 0 {
                        (1..=600).collect()
                    } else if x <= 600 {
                        let a = 600 + x;
                        let b = if x < 600 { x + 1 } else { 1 };
                        vec![a, b]
                    } else if x < 1499 {
                        vec![x + 1]
                    } else {
                        vec![0]
                    }
                }
                2 => {
                    if x == 0 {
                        (1..=600).collect()
                    } else if x == 650 {
                        Vec::new()
                    } else if x <= 600 {
                        vec![600 + x]
                    } else {
                        vec![0]
                    }
                }
                4 | 5 => {
                    if x == 0 {
                        (1..=100).collect()
                    } else if x <= 100 {
                        // 50 successors per row: 1 new state in level 2 (101..=200) plus 49
                        // cross-edges so level_len = 100 (< 512) has work = 5,000 >= 2,048
                        let mut out = Vec::with_capacity(50);
                        out.push(100 + x);
                        for k in 1..50 {
                            out.push(((x + k - 1) % 100) + 1);
                        }
                        out
                    } else if x <= 200 {
                        let mut out = Vec::with_capacity(50);
                        out.push(100 + x);
                        for k in 1..50 {
                            out.push(100 + ((x + k - 1) % 100) + 1);
                        }
                        out
                    } else {
                        let mut out = Vec::with_capacity(50);
                        for k in 0..50 {
                            out.push(((x + k) % 100) + 1);
                        }
                        out
                    }
                }
                _ => unreachable!(),
            }
        }
    }

    impl<const MODE: u8> Spec for DenseModel<MODE> {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static PASS: SpecMeta = SpecMeta {
                name: "dense_pass",
                code: ModelCode::Generated(b"dense_pass"),
                check_deadlock: true,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 12,
                live: empty_live(),
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            static INV: SpecMeta = SpecMeta {
                name: "dense_inv",
                code: ModelCode::Generated(b"dense_inv"),
                invariant_names: &["Safe"],
                live: empty_live(),
                ..PASS
            };
            static DEADLOCK: SpecMeta = SpecMeta {
                name: "dense_deadlock",
                code: ModelCode::Generated(b"dense_deadlock"),
                live: empty_live(),
                ..PASS
            };
            static ACT: SpecMeta = SpecMeta {
                name: "dense_act",
                code: ModelCode::Generated(b"dense_act"),
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 1,
                    atom_names: &["OkStep"],
                    fair: &[],
                    init: &[],
                    action: &[("ActProp", 0)],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                ..PASS
            };
            static SMALL_PASS: SpecMeta = SpecMeta {
                name: "dense_small_pass",
                code: ModelCode::Generated(b"dense_small_pass"),
                live: empty_live(),
                ..PASS
            };
            static SMALL_INV: SpecMeta = SpecMeta {
                name: "dense_small_inv",
                code: ModelCode::Generated(b"dense_small_inv"),
                invariant_names: &["Safe"],
                live: empty_live(),
                ..PASS
            };
            match MODE {
                0 => &PASS,
                1 => &INV,
                2 => &DEADLOCK,
                3 => &ACT,
                4 => &SMALL_PASS,
                5 => &SMALL_INV,
                _ => unreachable!(),
            }
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            let nexts = Self::next_states(s[0]);
            for &x in &nexts {
                sink.generated();
                sink.emit(&[x]);
            }
            nexts.len() as u32
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from((MODE == 1 && s[0] == 700) || (MODE == 5 && s[0] == 275))
        }

        fn fingerprint(s: &Self::St) -> u64 {
            DenseKey::fingerprint(s[0])
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(s: &Self::St, t: &Self::St, _: bool, bits: &mut [u64]) -> u32 {
            if MODE == 3 {
                // bit 0 is OkStep: false when stepping 600 -> 1200
                if !(s[0] == 600 && t[0] == 1200) {
                    bits[0] |= 1;
                }
            }
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned successors")
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned initial states")
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned successors")
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned initial states")
        }

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            bail!("no overflow successors")
        }

        fn ordered_builds(
            s: &Self::St,
            visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool,
        ) -> OrderedWalk {
            let nexts = Self::next_states(s[0]);
            for (i, &x) in nexts.iter().enumerate() {
                let cursor = [i as u64];
                let st = [x];
                if visit(OrderedBuild {
                    slot: 0,
                    cursor: &cursor,
                    copies: 1,
                    outcome: BuildOutcome::Kept,
                    state: &st,
                }) {
                    return OrderedWalk::Walked(i as u32 + 1);
                }
            }
            OrderedWalk::Walked(nexts.len() as u32)
        }
    }

    fn run_model<const MODE: u8>(storage: &Storage) -> SearchExit {
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: DenseModel::<MODE>::meta().name.to_owned().try_into().unwrap(),
            words: 1u64.try_into().unwrap(),
            deadlock: true,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let mut seen = Discoveries::<DenseModel<MODE>>::new(storage).unwrap();
        let exit = run_sized(
            &mut seen,
            &request,
            storage,
            Properties::Checked,
            InitEvidence::Strict,
            None,
        )
        .unwrap();
        if storage.table == StorageTable::Automatic && storage.spill.is_none() {
            assert_eq!(seen.index, Some(warpspec_abi::wire::VisitedIndex::Bitmap));
        }
        exit
    }

    #[test]
    fn bounded_shards_retry_in_order_without_losing_the_seed() {
        let mut rows = vec![1; 3];
        assert!(Limit(3).push(&mut rows, 4).is_err());
        assert_eq!(rows, [1, 1, 1]);
        assert!(Buffers::fit::<[u64; 1]>(usize::MAX, 2, usize::MAX).is_none());
        let storage = Storage { workers: NonZeroUsize::new(2), ..Default::default() };
        let expected = run_model::<0>(&Storage { table: StorageTable::Exact, ..Default::default() });
        let resolved = storage.resolve_with(|| crate::memory::MemorySnapshot::Available(64 << 10)).unwrap();
        assert!(eligible(true, true, true, true, false, false, false, false, false, &resolved));
        let buffers = Buffers::fit::<[u64; 1]>(crate::storage::bitmap_budget().bitmap_buffers(), 2, 1).unwrap();
        assert!(buffers.shard.0 < 512);
        assert_eq!(run_model::<0>(&resolved), expected);
    }

    #[test]
    fn bitmap_fast_path_matches_ordered_search_across_workers_and_respects_spill() {
        let dir = std::env::temp_dir().join(format!("warpspec-bitmap-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);

        // --spill must disable the bitmap fast path even when the bitmap fits in RAM
        let plain_storage = Storage::default();
        assert!(eligible(true, true, true, true, false, false, false, false, false, &plain_storage));
        let spill_storage = Storage {
            spill: Some((PathBuf::from(&dir), 64 << 20)),
            ..Default::default()
        };
        assert!(!eligible(true, true, true, true, false, false, false, false, false, &spill_storage));

        // 0: passing wide graph (> 512 states per level), 1: invariant, 2: deadlock, 3: action property
        let ref_pass = run_model::<0>(&Storage { table: StorageTable::Exact, ..Default::default() });
        assert!(matches!(ref_pass, SearchExit::Bfs(BfsExit::Finished { totals, .. }) if totals.distinct == 1500));
        let ref_inv = run_model::<1>(&Storage { table: StorageTable::Exact, ..Default::default() });
        assert!(matches!(ref_inv, SearchExit::Bfs(BfsExit::ExpansionStop(_))));
        let ref_dead = run_model::<2>(&Storage { table: StorageTable::Exact, ..Default::default() });
        assert!(matches!(ref_dead, SearchExit::Bfs(BfsExit::ExpansionStop(_))));
        let ref_act = run_model::<3>(&Storage { table: StorageTable::Exact, ..Default::default() });
        assert!(matches!(ref_act, SearchExit::Bfs(BfsExit::ExpansionStop(_))));

        for workers in [1usize, 2, 4] {
            let auto = Storage {
                table: StorageTable::Automatic,
                workers: NonZeroUsize::new(workers),
                ..Default::default()
            };
            assert_eq!(run_model::<0>(&auto), ref_pass, "pass workers={workers}");
            assert_eq!(run_model::<1>(&auto), ref_inv, "inv workers={workers}");
            assert_eq!(run_model::<2>(&auto), ref_dead, "deadlock workers={workers}");
            assert_eq!(run_model::<3>(&auto), ref_act, "act workers={workers}");
        }

        // spilled run on the passing dense model also matches exactly without using bitmap::run
        let spilled = Storage {
            table: StorageTable::Automatic,
            workers: NonZeroUsize::new(4),
            spill: Some((dir.clone(), 64 << 20)),
            ..Default::default()
        };
        assert_eq!(run_model::<0>(&spilled), ref_pass, "spilled pass");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dense_small_row_levels_parallelize_and_match_exact_bfs() {
        // sparse narrow level stays serial; dense small-row level parallelizes across all workers
        assert_eq!(parallel_chunk_rows(400, 2, 8), None);
        assert_eq!(parallel_chunk_rows(400, 50, 1), None);
        let dense_chunk = parallel_chunk_rows(400, 50, 16).expect("dense 400-row level parallelizes");
        assert!(400usize.div_ceil(dense_chunk) >= 16, "chunk={dense_chunk}");
        let mid_chunk = parallel_chunk_rows(600, 4, 8).expect("600-row level parallelizes");
        assert!(600usize.div_ceil(mid_chunk) >= 8, "chunk={mid_chunk}");
        let mid_low_fanout = parallel_chunk_rows(600, 2, 8).expect("600-row fanout=2 level still parallelizes");
        assert!(600usize.div_ceil(mid_low_fanout) >= 8, "chunk={mid_low_fanout}");
        let wide_root_chunk = parallel_chunk_rows(1_000_000, 1_000_001, 16)
            .expect("wide first-step level stays parallel without collapsing to 1-row chunks");
        assert_eq!(wide_root_chunk, MAX_CHUNK, "wide root must not collapse to 1-row chunks");
        assert_eq!(parallel_chunk_rows(100_000, 2, 8), Some(MAX_CHUNK));

        // 100 states per level (< 512) with fanout 50 triggers parallel chunks on workers > 1
        let small_chunk = parallel_chunk_rows(100, 50, 4).expect("100-row dense level parallelizes");
        assert!(100usize.div_ceil(small_chunk) >= 4, "chunk={small_chunk}");

        let ref_pass = run_model::<4>(&Storage { table: StorageTable::Exact, ..Default::default() });
        assert!(
            matches!(ref_pass, SearchExit::Bfs(BfsExit::Finished { totals, .. }) if totals.distinct == 301 && totals.diameter == 4),
            "unexpected dense small-row pass: {ref_pass:?}"
        );
        let ref_inv = run_model::<5>(&Storage { table: StorageTable::Exact, ..Default::default() });
        assert!(matches!(ref_inv, SearchExit::Bfs(BfsExit::ExpansionStop(_))));

        for workers in [1usize, 2, 4] {
            let auto = Storage {
                table: StorageTable::Automatic,
                workers: NonZeroUsize::new(workers),
                ..Default::default()
            };
            assert_eq!(run_model::<4>(&auto), ref_pass, "dense small pass workers={workers}");
            assert_eq!(run_model::<5>(&auto), ref_inv, "dense small inv workers={workers}");
        }
    }
}
