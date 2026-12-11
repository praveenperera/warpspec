//! The CPU engine: the compact search's level table and compact set in host memory, standing in
//! for the device ones, so `gen-cpu-bfs --spill` runs the level loop `gen-gpu-bfs --spill` runs

use std::marker::PhantomData;
use std::sync::atomic::Ordering;
use std::time::Instant;
use warpspec_store::executor::{Executor, Threads};
use warpspec_store::fp::FpKey;
use warpspec_store::spill::{KeyCache, decode_with};

use color_eyre::eyre::Result;
use serde_json::{Value, json};

use super::{Config, Counts, Engine, Expanded, Faults, Handed, MIN_PIECE, Misses, Overflowed, Store, par_sort, search};
use crate::checkpoint::{CheckpointArgs, Mode, Session};
use crate::cset;
use crate::generated::{
    Auto, CSet, FpTable, GenSink, Halts, Inserted, Late, LevelSink, Spec, SymChunkSink, par_over, par_over_at,
    peak_rss, summary,
};
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, MAX_PROBE};
use warpspec_store::dense::DenseKey;

/// Probes after which a level-table insert overflows the span; linear probing at half load
/// averages under three
const PROBES: u32 = 64;

/// CPU spill engine scheduled by the supplied executor
pub(crate) struct Cpu<P: Spec, X = Threads, H = CSet> {
    level: FpTable<P::Fp>,
    hot: H,
    exec: X,
    inline: bool,
    chunk: usize,
    /// Whether the level table doubles when one state's successors overflow it, as a search
    /// with an auto-sized table does, rather than stopping the run as `--slots` sets it
    grow: bool,
    /// Bytes of buckets the hot tier may grow to, rather than flush into runs, the old tier
    /// included while its keys move; 0 keeps it at its size, as `--compact` sets it
    hot_max: u64,
    /// Times the hot tier grew
    hot_grows: u32,
    _p: PhantomData<P>,
}

/// The filter's worker state: misses, packed, with their fingerprints
#[derive(Default)]
struct Fresh<K> {
    words: Vec<u64>,
    fps: Vec<K>,
}

/// Sink shared by [`Cpu::expand_by`]'s non-SYMMETRY (`LevelSink`) and ordered SYMMETRY
/// (`SymChunkSink`) paths
pub(crate) trait SpillSink<St>: GenSink<St> {
    fn deadlock(&mut self);
}

impl<P: Spec> SpillSink<P::St> for LevelSink<'_, P> {
    fn deadlock(&mut self) {
        LevelSink::deadlock(self);
    }
}

impl<P: Spec, V: Fn(P::Fp) -> bool> SpillSink<P::St> for SymChunkSink<'_, P, V> {
    fn deadlock(&mut self) {
        SymChunkSink::deadlock(self);
    }
}

/// Per-state expansion callback for [`Cpu::expand_by`], polymorphic over the sink so
/// non-SYMMETRY runs keep monomorphized `LevelSink` with zero overhead
pub(crate) trait ExpandWork<P: Spec>: Sync {
    type Extra: Default + Send;
    fn expand<S: SpillSink<P::St>>(&self, sink: &mut S, x: &mut Self::Extra, s: &P::St);
}

struct SafetyWork {
    inline: bool,
}

impl<P: Spec> ExpandWork<P> for SafetyWork {
    type Extra = ();
    fn expand<S: SpillSink<P::St>>(&self, sink: &mut S, (): &mut (), s: &P::St) {
        if P::successors(s, self.inline, sink) == 0 && P::meta().check_deadlock {
            sink.deadlock();
        }
    }
}

impl<P: Spec, X: Executor> Cpu<P, X, KeyCache<P::Fp>> {
    /// Uses full fingerprints at both widths, with a caller-owned scheduler
    pub fn new(exec: X, inline: bool, slots: u64, buckets: u64, chunk: usize) -> Result<Self> {
        if !(1..=1 << 32).contains(&slots) || chunk == 0 {
            color_eyre::eyre::bail!("invalid CPU level capacity")
        }
        Ok(Self {
            level: FpTable::new(slots)?,
            hot: KeyCache::new(buckets)?,
            exec,
            inline,
            chunk,
            grow: false,
            hot_max: 0,
            hot_grows: 0,
            _p: PhantomData,
        })
    }
}

fn over<T: Sync, S: Send>(
    exec: &impl Executor,
    items: &[T],
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, &T) + Sync,
) -> Vec<S> {
    let len = items.len().div_ceil(exec.parallelism().max(1)).max(1024);
    exec.par_chunks(items.chunks(len).collect(), |part| {
        let mut out = init();
        for t in part {
            f(&mut out, t);
        }
        out
    })
}

impl<P: Spec, X: Executor, H: Hot<P::Fp>> Cpu<P, X, H> {
    /// `Engine::expand`, with `work` expanding each state of a level past Init's into its
    /// worker's sink beside the worker's own `X`; with the workers' `X`s once the chunk ran
    /// whole, and none when it overflowed and runs again
    pub(crate) fn expand_by<W: ExpandWork<P>>(
        &mut self,
        words: &[u64],
        seed: bool,
        out: &mut Misses<P::Fp>,
        work: &W,
    ) -> Result<(Expanded, Vec<W::Extra>)> {
        let states = [words.chunks_exact(P::W).map(P::load).collect::<Vec<P::St>>()];
        // a span of one state has nowhere smaller to go, so it may probe the whole table
        let probes = if states[0].len() == 1 { MAX_PROBE } else { PROBES };
        let level = &self.level;
        let hot = &self.hot;

        if P::meta().symmetry
            && !seed
            && self.exec.parallelism() > 1
            && states[0].len() > 1
            && P::meta().runtime.is_none()
        {
            // Under SYMMETRY, expand bounded batches of indexed chunks in parallel against the
            // read-only hot set, capping each batch by both chunk count and candidate
            // memory/slots budget so high-fanout spans trigger overflow promptly without
            // exhausting host RAM.
            const CHUNK: usize = 256;
            let mut c = Counts::default();
            let mut full = false;
            let mut ordered: Vec<(P::St, P::Fp, usize)> = Vec::new();
            let mut xs = Vec::new();
            let n_chunks = states[0].len().div_ceil(CHUNK);
            let max_chunks = (self.exec.parallelism() * 4).max(16);
            let cand_bytes = std::mem::size_of::<(P::St, P::Fp)>().max(1) as u64;
            let slot_cap = level.cap() as usize;
            let cand_budget = (slot_cap as u64).min((64 << 20) / cand_bytes).max(1);
            let mut from = 0usize;
            while from < n_chunks && !full {
                let batch_end = (from + max_chunks).min(n_chunks);
                let idx = std::sync::atomic::AtomicUsize::new(from);
                let held = std::sync::atomic::AtomicU64::new(0);
                let workers = self.exec.parallelism().min(batch_end - from).max(1);
                let mut parts: Vec<(usize, crate::generated::SymChunkOf<P>, W::Extra)> = self
                    .exec
                    .par_chunks((0..workers).collect(), |_| {
                        let all = &states[0];
                        let mut seen = crate::trace::FpSet::default();
                        let mut mine = Vec::new();
                        while held.load(Ordering::Relaxed) < cand_budget {
                            let k = idx.fetch_add(1, Ordering::Relaxed);
                            if k >= batch_end {
                                break;
                            }
                            let a = k * CHUNK;
                            let slice = &all[a..(a + CHUNK).min(all.len())];
                            let mut sink = SymChunkSink::<P, _>::capped(|fp| hot.has(fp), &mut seen, slot_cap);
                            let mut x = W::Extra::default();
                            for s in slice {
                                if sink.overflowed {
                                    break;
                                }
                                work.expand(&mut sink, &mut x, s);
                            }
                            held.fetch_add(sink.chunk.cands.len() as u64, Ordering::Relaxed);
                            mine.push((k, sink.chunk, x));
                        }
                        mine
                    })
                    .into_iter()
                    .flatten()
                    .collect();
                parts.sort_by_key(|(k, _, _)| *k);
                for (k, chunk, x) in parts {
                    if full {
                        break;
                    }
                    from = k + 1;
                    xs.push(x);
                    c.gen_all += chunk.gen_all;
                    c.gen_in += chunk.gen_in;
                    if chunk.err != 0 && Late::of::<P>(c.expand.err, c.late) == Late::Open {
                        c.expand.add(Faults { err: chunk.err, inv: chunk.inv });
                    }
                    for (s, fp) in chunk.cands {
                        match level.insert_within::<P>(fp, probes.into()) {
                            Inserted::Present(_) => {}
                            Inserted::Added(slot) => ordered.push((s, fp, slot)),
                            Inserted::Full => {
                                full = true;
                                c.expand.add(Faults { err: ERR_TABLE_FULL, inv: 0 });
                                break;
                            }
                        }
                    }
                    if chunk.err & ERR_TABLE_FULL != 0 {
                        full = true;
                    }
                }
            }

            // Every candidate in `ordered` already missed `hot` and is in exact frontier order.
            for (s, fp, slot) in ordered {
                level.clear(slot);
                out.words.extend_from_slice(s.as_ref());
                out.fps.push(fp);
            }
            if full {
                let spec = ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT;
                return Ok((
                    Expanded::Overflow(Overflowed {
                        before: Faults { err: c.expand.err & spec, inv: c.expand.inv },
                        after: Faults { err: c.late.err & spec, inv: c.late.inv },
                    }),
                    Vec::new(),
                ));
            }
            return Ok((Expanded::Done(c), xs));
        }

        let expand = |(sink, x): &mut (LevelSink<'_, P>, W::Extra), s: &P::St| work.expand(sink, x, s);
        let init = || (LevelSink::<P>::bounded(level, probes, Halts::Never), W::Extra::default());
        let (sinks, xs): (Vec<LevelSink<'_, P>>, Vec<W::Extra>) = if seed {
            let mut s = LevelSink::<P>::bounded(level, probes, Halts::Never);
            for st in &states[0] {
                s.emit(st);
            }
            (vec![s], Vec::new())
        } else if P::meta().symmetry && P::meta().runtime.is_some() {
            over(&Threads(1), &states[0], init, expand).into_iter().unzip()
        } else {
            over(&self.exec, &states[0], init, expand).into_iter().unzip()
        };

        let mut c = Counts::default();
        let mut full = false;
        let mut cands = Vec::with_capacity(sinks.len());
        for s in sinks {
            full |= s.err & ERR_TABLE_FULL != 0;
            c.gen_all += s.gen_all;
            c.gen_in += s.gen_in;
            // a successor CONSTRAINT pruned failed an invariant TLC still checks on it
            c.expand.add(Faults { err: s.err, inv: s.inv });
            c.late.add(s.late);
            cands.extend(s.cand.0);
        }

        if full {
            // every key in the level table came from this chunk, so clearing their slots
            // empties it. The successors it kept that the hot tier lacks go out as misses,
            // which the tier keeps only when this state runs no more, so their invariants are
            // checked once the runs show which are new and a failed one still outranks the
            // full table
            for &(ref s, fp, slot) in cands.iter().flatten() {
                level.clear(slot);
                if !hot.has(fp) {
                    out.words.extend_from_slice(s.as_ref());
                    out.fps.push(fp);
                }
            }

            // a pruned successor is never a miss, so the invariant it failed rides along here,
            // and the first failure past the full table after every kept successor's
            let spec = ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT;
            return Ok((
                Expanded::Overflow(Overflowed {
                    before: Faults { err: c.expand.err & spec, inv: c.expand.inv },
                    after: Faults { err: c.late.err & spec, inv: c.late.inv },
                }),
                Vec::new(),
            ));
        }

        // the misses' invariants are checked once the runs show which are new, in `check_new`.
        // A chunk of candidates is freed once filtered, so one state's many wide successors
        // are held about once, not as candidates, filtered copies and misses at the same time
        for c in cands {
            let fresh = over(&self.exec, &c, Fresh::default, |f, &(s, fp, slot)| {
                level.clear(slot);
                if !hot.has(fp) {
                    f.words.extend_from_slice(s.as_ref());
                    f.fps.push(fp);
                }
            });
            drop(c);
            for f in fresh {
                if out.words.is_empty() {
                    out.words = f.words;
                    out.fps = f.fps;
                } else {
                    out.words.extend(f.words);
                    out.fps.extend(f.fps);
                }
            }
        }

        Ok((Expanded::Done(c), xs))
    }
}

impl<P: Spec, X: Executor, H: Hot<P::Fp>> Engine<P::Fp> for Cpu<P, X, H> {
    fn chunk(&self) -> usize {
        self.chunk
    }

    fn geo(&self) -> cset::Geo {
        self.hot.geo()
    }

    fn begin_level(&mut self, depth: u64) {
        crate::rt::set_level(depth);
    }

    fn progress(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        crate::progress::level(depth, generated, distinct, queue);
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses<P::Fp>) -> Result<Expanded> {
        let work = SafetyWork { inline: self.inline };
        let (e, _) = self.expand_by(words, seed, out, &work)?;
        Ok(e)
    }

    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        let faults = over(&self.exec, &words.chunks_exact(P::W).collect::<Vec<_>>(), Faults::default, |f, w| {
            let code = P::invariants_hold(&P::load(w));
            if code != 0 {
                f.add(Faults { err: ERR_INVARIANT, inv: code });
            }
        });
        Ok(faults.into_iter().fold(Faults::default(), |mut a, f| {
            a.add(f);
            a
        }))
    }

    fn checks_new(&self) -> bool {
        true
    }

    fn grow_level(&mut self) -> Result<bool> {
        // slot_of's multiply-shift takes 32 bits
        let slots = self.level.cap() * 2;
        if !self.grow || slots > 1 << 32 {
            return Ok(false);
        }

        eprintln!("one state's successors overflow the level table; growing it to {slots} slots");
        // the overflow left the table empty
        self.level = FpTable::new(slots)?;
        Ok(true)
    }

    fn end_level(&mut self) -> Result<()> {
        // `expand` leaves the level table empty
        Ok(())
    }

    fn insert(&mut self, _words: &[u64], fps: &[P::Fp]) -> Result<u64> {
        self.hot.insert(fps, &self.exec)
    }
    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<P::Fp>) -> Result<()>) -> Result<()> {
        self.hot.flush(piece, f, &self.exec)
    }
    fn grow_hot(&mut self, f: &mut dyn FnMut(Vec<P::Fp>) -> Result<()>) -> Result<bool> {
        let grew = self.hot.grow(self.hot_max, f, &self.exec)?;
        if grew {
            self.hot_grows = self.hot_grows.saturating_add(1);
        }
        Ok(grew)
    }
}

pub(crate) trait Hot<K: FpKey>: Sync {
    fn has(&self, key: K) -> bool;
    fn geo(&self) -> cset::Geo;
    fn insert(&mut self, keys: &[K], exec: &impl Executor) -> Result<u64>;
    fn flush(&mut self, piece: u64, f: &mut dyn FnMut(Vec<K>) -> Result<()>, exec: &impl Executor) -> Result<()>;
    fn grow(&mut self, _max: u64, _f: &mut dyn FnMut(Vec<K>) -> Result<()>, _exec: &impl Executor) -> Result<bool> {
        Ok(false)
    }
}

impl<K: FpKey> Hot<K> for KeyCache<K> {
    fn has(&self, key: K) -> bool {
        self.has(key)
    }
    fn geo(&self) -> cset::Geo {
        self.geometry
    }
    fn insert(&mut self, keys: &[K], _: &impl Executor) -> Result<u64> {
        self.insert(keys)
    }
    fn flush(&mut self, piece: u64, f: &mut dyn FnMut(Vec<K>) -> Result<()>, _: &impl Executor) -> Result<()> {
        self.flush(piece, f)
    }
}

impl Hot<u64> for CSet {
    fn has(&self, key: u64) -> bool {
        self.has(key)
    }
    fn geo(&self) -> cset::Geo {
        self.g
    }
    fn insert(&mut self, keys: &[u64], exec: &impl Executor) -> Result<u64> {
        Ok(over(exec, keys, || 0u64, |lost, &fp| *lost += u64::from(!self.add(fp))).into_iter().sum())
    }
    fn grow(&mut self, max: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>, exec: &impl Executor) -> Result<bool> {
        let bucket = cset::WORDS as u64 * 8;
        let old = self.g;
        let room = (max / bucket).min(1 << 32);
        // twice the buckets, within the room, worth it only at half as many again. CSet::add
        // probes both `home` and a hash-offset `alt` bucket across the whole new table from the
        // first piece on, so both tiers can be resident simultaneously while keys move; budget
        // for both and still release vacated old pages on Linux as each piece finishes
        let fits = room.saturating_sub(old.nb);
        let nb = old.nb.saturating_mul(2).min(fits);
        if nb < old.nb.saturating_add(old.nb / 2) {
            return Ok(false);
        }

        let t = Instant::now();
        let hot = CSet::new(nb)?;
        // the keys are distinct, as inserts need, apart from a copy a retried batch left
        const PIECE: u64 = 1 << 20;
        let mut lost = Vec::new();
        let mut j = 0u64;
        while j < old.nb {
            let n = PIECE.min(old.nb - j);
            let keys =
                decode_with(&old, j, n, |b| std::array::from_fn(|k| self.word(b, k).load(Ordering::Relaxed)), exec);
            lost.extend(
                over(exec, &keys, Vec::new, |v, &k| {
                    if !hot.add(k) {
                        v.push(k);
                    }
                })
                .concat(),
            );
            let lo = usize::try_from(j.saturating_mul(cset::WORDS as u64)).expect("hot tier slice start");
            let hi = usize::try_from((j + n).saturating_mul(cset::WORDS as u64)).expect("hot tier slice end");
            release(&self.w[lo..hi]);
            j += n;
        }

        *self = hot;
        eprintln!(
            "compact set grown to {nb} buckets ({}) in {:.1} s",
            crate::generated::human_bytes(nb.saturating_mul(bucket)),
            t.elapsed().as_secs_f64()
        );
        if !lost.is_empty() {
            f(lost)?;
        }
        Ok(true)
    }

    fn flush(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>, exec: &impl Executor) -> Result<()> {
        let g = self.g;
        let step = (piece / g.per as u64).max(1);
        let hot = &*self;
        let mut j = 0;
        while j < g.nb {
            let n = step.min(g.nb - j);
            f(decode_with(&g, j, n, |b| std::array::from_fn(|k| hot.word(b, k).load(Ordering::Relaxed)), exec))?;
            j += n;
        }

        let words: &[_] = &self.w;
        over(exec, words, || (), |_, a| a.store(0, Ordering::Relaxed));
        Ok(())
    }
}

/// Most bytes of packed states a frontier chunk gathers in host memory before it seals into the
/// store, whose budget holds only sealed chunks: an eighth of the level table's slots of
/// 512-word states would hold 512 MiB
const CHUNK_BYTES: u64 = 16 << 20;

/// States a frontier chunk of `P`'s states holds beside a level table of `slots` slots: an
/// eighth of the slots, and no more than `CHUNK_BYTES` holds
fn chunk_len<P: Spec>(slots: u64) -> usize {
    let state = 8 * (P::W as u64).max(1);
    (slots / 8).min(CHUNK_BYTES / state).max(1) as usize
}

/// Gives the pages wholly inside `words` back to the system, which reads them as zeros from
/// then on: for a hot tier whose keys have moved to a bigger one, so vacated pages return to
/// the OS as each piece finishes. Nothing on other systems
fn release(words: &[std::sync::atomic::AtomicU64]) {
    #[cfg(target_os = "linux")]
    {
        // query the host's actual page size so 16 KiB / 64 KiB kernels never have madvise
        // round a 4 KiB-aligned length past `end` into live memory
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        let Ok(page) = usize::try_from(page) else {
            return;
        };
        if page == 0 || !page.is_power_of_two() {
            return;
        }
        let start = words.as_ptr() as usize;
        let end = start.saturating_add(std::mem::size_of_val(words));
        let a = start.div_ceil(page).saturating_mul(page);
        let b = (end / page) * page;
        if b > a {
            // SAFETY: [a, b) is whole OS pages inside the slice, which the caller holds through
            // `&mut self` and reads no more; MADV_DONTNEED on private anonymous memory only
            // makes later reads see zeros, and the slice is dropped without being read again
            unsafe { libc::madvise(a as *mut libc::c_void, b - a, libc::MADV_DONTNEED) };
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = words;
}

/// The largest power of two at most `n`, and at least `lo`
fn floor_pow2(n: u64, lo: u64) -> u64 {
    let n = n.max(lo).max(1);
    1 << (63 - n.leading_zeros())
}

/// The level table's slots in the spill tier an auto-sized search moves to within `a.ram`:
/// `a.ram / 16` bytes, 8 a slot, 2^20..=2^26 of them
fn level_slots(a: &Auto) -> u64 {
    floor_pow2(a.ram / 16 / 8, 1 << 20).min(1 << 26)
}

/// The spill tier an auto-sized search moves to within `a.ram`: runs and frontier chunks may
/// take `a.ram / 4` before they go to files under `a.dir`, beside a level table of `a.ram / 16`
/// bytes (2^20..=2^26 slots) and a hot tier of `a.ram / 4` bytes, the level table doubling when
/// one state's successors overflow it
pub(crate) fn auto_engine<P: Spec<Fp = u64>>(inline: bool, threads: usize, a: &Auto) -> Result<(Config, Cpu<P>)> {
    let cfg = Config { dir: a.dir.clone(), ram: a.ram / 4 };
    let slots = level_slots(a);
    let nb = floor_pow2(a.ram / 4 / cset::WORDS as u64 / 8, cset::MIN_NB).min(1 << 32);
    let eng = Cpu::<P> { level: FpTable::new(slots)?, hot: CSet::new(nb)?, exec:Threads(threads), inline, chunk: chunk_len::<P>(slots), grow: true, hot_max: 0, hot_grows: 0, _p: PhantomData };
    Ok((cfg, eng))
}

/// The summary's fields for the spill tier `eng` ran on
pub(crate) fn tier_extra<P: Spec<Fp = u64>>(eng: &Cpu<P>, spill: Value, extra: &mut Value) {
    let g = eng.hot.g;
    extra["level_slots"] = json!(eng.level.cap());
    // a hot tier that took a full table's keys may have grown
    if eng.hot_max > 0 {
        extra["auto"]["hot_grows"] = json!(eng.hot_grows);
    }
    extra["compact"] = json!({"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()});
    extra["spill"] = spill;
    extra["peak_rss"] = json!(peak_rss());
}

/// Carries on with the compact set and the spill tier (`tier_of`) a plain CPU search
/// (`gen-cpu-bfs` without `--slots`) whose table can grow no further within `a.ram`,
/// checkpointing through `ck` from the next level boundary on. `start` is when the search
/// began, and `extra` its summary's extra fields so far
#[allow(clippy::too_many_arguments)]
pub(crate) fn resume<P: Spec<Fp = u64>>(inline: bool, threads: usize, table: FpTable<u64>, mut r: Handed<P>, a: &Auto, start: Instant, mut extra: Value, mut ck: Option<Session>) -> Result<Value> {
    let (mut eng, store, ram) = tier_of::<P>(inline, threads, table, &mut r, a, &mut extra)?;
    if let Some(ck) = &mut ck {
        ck.set_mode(Mode::Spill);
    }
    let (tot, spill, paused) = super::resume::<P, _>(&mut eng, store, ram, threads, r, ck.as_mut())?;
    let secs = start.elapsed().as_secs_f64();
    tier_extra(&eng, spill, &mut extra);
    Ok(crate::checkpoint::reported(ck, summary::<P>("cpu", &tot, secs, extra), paused))
}

/// Load at most at which the table's keys go into a hot tier of their own: the hot tier
/// flushes at 0.85, so this leaves room for the search to go on in memory
const HOT_TAKES_LOAD: f64 = 0.7;
/// Load the hot tier that takes the table's keys starts at, growing (twice the buckets, as the
/// table doubles) as it fills, so it holds memory in step with the states it holds
const HOT_START_LOAD: f64 = 0.4;

/// The spill tier a search hands `table`, an auto-sized table that can grow no further within
/// `a.ram`, over to with the rest of `r`, as the plain search and `--continue` do: the engine,
/// under a level table of `a.ram / 16` bytes (2^20..=2^26 slots), its store, and the quarter of
/// the budget the level loop sizes its batches and flush pieces from. The fields it adds to
/// `extra.auto` say which way the keys went and how long they took.
///
/// When the budget leaves room beside the table, the frontier, the level table and the level
/// loop's working memory for a hot tier that holds the table's keys at most `HOT_TAKES_LOAD`
/// full, as it does when the table filled at its most slots with memory to spare, the keys go
/// into a hot tier that starts `HOT_START_LOAD` full and may grow into that room, up to what
/// leaves a quarter of the budget for runs and frontier chunks (`hot_of`, `Engine::grow_hot`),
/// so the visited set stays in memory at about 6 bytes a state rather than the table's 8 bytes
/// a slot; a key it finds no entry for goes to a run, and `r.held` counts the rest. Otherwise
/// the table's keys become sorted runs a piece at a time (`runs_of`) and the hot tier takes
/// `a.ram / 4` (`auto_engine`), and runs and frontier chunks may take what the budget leaves
/// beside the tier's tables and the level loop's working memory (`tier_budget`). Either way
/// the table is freed
pub(crate) fn tier_of<P: Spec<Fp = u64>>(inline: bool, threads: usize, table: FpTable<u64>, r: &mut Handed<P>, a: &Auto, extra: &mut Value) -> Result<(Cpu<P>, Store, u64)> {
    let sizing = a.ram / 4;
    let slots = level_slots(a);
    let chunk = chunk_len::<P>(slots) as u64;
    let keys: u64 = par_keys(&table, threads, || 0u64, |n, _| *n += 1).into_iter().sum();
    // the hot tier is allocated while the table still holds its keys, and leaves runs and
    // frontier chunks at least a quarter of the budget once the table is freed, as the frontier
    // grows level by level
    let loop_ram = working(slots, 0, chunk, P::W, sizing);
    let table_bytes = table.bytes();
    let need_while_moving = table_bytes.saturating_add(r.frontier_bytes()).saturating_add(loop_ram);
    let need_after = sizing.saturating_add(loop_ram);
    let room = a.ram.saturating_sub(need_while_moving).min(a.ram.saturating_sub(need_after));
    let bucket_bytes = cset::WORDS as u64 * 8;
    let nb = (room / bucket_bytes).min(1 << 32);
    if nb >= cset::MIN_NB && (keys as f64) <= (nb.saturating_mul(u64::from(cset::Geo::new(nb).per))) as f64 * HOT_TAKES_LOAD {
        return hot_of::<P>(inline, threads, table, keys, nb, r, a, extra);
    }

    let (mut store, ram, runs_s) = runs_of(table, a, threads, r.frontier_bytes())?;
    let (_, eng) = auto_engine::<P>(inline, threads, a)?;
    tier_budget(&mut store, &eng, a, ram);
    r.held = 0;
    extra["auto"]["table_to_runs_s"] = json!(runs_s);
    Ok((eng, store, ram))
}

/// Runs `f` on each fingerprint `table` holds across up to `threads` workers, each with its
/// own state from `init`: a hashed table's filled slots, or the fingerprint of each word a
/// dense bitmap has a bit set for, which the bijection gives back
fn par_keys<S: Send>(table: &FpTable<u64>, threads: usize, init: impl Fn() -> S + Sync, f: impl Fn(&mut S, u64) + Sync) -> Vec<S> {
    match table {
        FpTable::Hashed { .. } => table.par_keys(threads, init, f),
        FpTable::Dense(b) => par_over_at(&[b.words()], threads, init, |st, i, w| {
            let mut bits = w.load(Ordering::Relaxed);
            let at = (i as u64) << 6;
            while bits != 0 {
                f(st, DenseKey::fingerprint(at | u64::from(bits.trailing_zeros())));
                bits &= bits - 1;
            }
        }),
    }
}

/// `tier_of` with a hot tier that takes the table's `keys` keys and may grow to `room` buckets
#[allow(clippy::too_many_arguments)]
fn hot_of<P: Spec<Fp = u64>>(inline: bool, threads: usize, table: FpTable<u64>, keys: u64, room: u64, r: &mut Handed<P>, a: &Auto, extra: &mut Value) -> Result<(Cpu<P>, Store, u64)> {
    let sizing = a.ram / 4;
    let slots = level_slots(a);
    let chunk = chunk_len::<P>(slots);
    let t_hot = Instant::now();
    // the buckets that hold the keys at the starting load, within the room; random inserts
    // touch every page of the tier, so a tier sized to the room would hold all of it at once
    let mut nb = cset::MIN_NB;
    while nb < room && (keys as f64) > (nb.saturating_mul(u64::from(cset::Geo::new(nb).per))) as f64 * HOT_START_LOAD {
        nb = nb.saturating_mul(2).min(room);
    }
    let hot_max = room.saturating_mul(cset::WORDS as u64 * 8);
    let hot = CSet::new(nb)?;
    // the table's keys are distinct, as the hot tier's inserts need; one it finds no entry for
    // goes to a run, which the level loop looks up as any other
    let mut lost: Vec<u64> = par_keys(&table, threads, Vec::new, |v, k| {
        if !hot.add(k) {
            v.push(k);
        }
    })
    .concat();
    drop(table);
    // at least a quarter of the budget, as the room the hot tier may grow into left it
    let cfg = Config { dir: a.dir.clone(), ram: a.ram.saturating_sub(working(slots, room, chunk as u64, P::W, sizing)) };
    let mut store = Store::new(&cfg, threads)?;
    let n_lost = lost.len() as u64;
    par_sort(&mut lost, |&k| k, threads);
    store.add_run(lost)?;
    // the successors kept aside are misses of the table, which the level loop sifts through
    // the runs only, so those the hot tier now holds are dropped here
    r.pending.retain(|s| !hot.has(P::fingerprint(s)));
    r.held = keys.saturating_sub(n_lost);
    extra["auto"]["table_to_hot_s"] = json!(t_hot.elapsed().as_secs_f64());
    extra["auto"]["hot_keys"] = json!(r.held);
    extra["auto"]["hot_room_bytes"] = json!(hot_max);
    let eng = Cpu::<P> { level: FpTable::new(slots)?, hot, exec:Threads(threads), inline, chunk, grow: true, hot_max, hot_grows: 0, _p: PhantomData };
    Ok((eng, store, sizing))
}

/// The keys of `table`, an auto-sized search's, as the sorted runs of a store under `a.dir`, a
/// piece at a time, freeing the table. While the keys move, the runs stay in host memory within
/// what the table and the `frontier` bytes beside it leave of `a.ram`, or a quarter of it if
/// that is more, and the rest go to files. The store, the quarter the spill tier's level loop
/// sizes its batches and flush pieces from, and the seconds it took
fn runs_of(table: FpTable<u64>, a: &Auto, threads: usize, frontier: u64) -> Result<(Store, u64, f64)> {
    let sizing = a.ram / 4;
    let table_bytes = table.bytes();
    let moving = a.ram.saturating_sub(table_bytes.saturating_add(frontier)).max(sizing);
    let cfg = Config { dir: a.dir.clone(), ram: moving };
    let mut store = Store::new(&cfg, threads)?;
    // each slot holds its key at most once, so the pieces need no dedup, and runs that share
    // no key never drop one merging
    let piece = (sizing / 4 / 8).max(MIN_PIECE) as usize;
    let t_runs = Instant::now();
    if let FpTable::Dense(b) = &table {
        // each set bit is one state's word, whose fingerprint the bijection gives back; a
        // piece of `piece / 64` words holds at most `piece` keys
        let per = piece.div_ceil(64).max(1);
        for (n, words) in b.words().chunks(per).enumerate() {
            let mut keys: Vec<u64> = par_over_at(&[words], threads, Vec::new, |v, i, w| {
                let mut bits = w.load(Ordering::Relaxed);
                let at = ((n * per + i) as u64) << 6;
                while bits != 0 {
                    v.push(DenseKey::fingerprint(at | u64::from(bits.trailing_zeros())));
                    bits &= bits - 1;
                }
            })
            .concat();
            par_sort(&mut keys, |&k| k, threads);
            store.add_run(keys)?;
        }
        drop(table);
        return Ok((store, sizing, t_runs.elapsed().as_secs_f64()));
    }
    for slots in table.slots().chunks(piece) {
        let mut keys: Vec<u64> = par_over(&[slots], threads, Vec::new, |v, s| {
            let k = s.load(Ordering::Relaxed);
            if k != 0 {
                v.push(k);
            }
        })
        .concat();
        par_sort(&mut keys, |&k| k, threads);
        store.add_run(keys)?;
    }

    drop(table);
    Ok((store, sizing, t_runs.elapsed().as_secs_f64()))
}

/// Lets `store`'s runs and frontier chunks take what `a.ram` leaves beside `eng`'s tables and
/// the level loop's working memory (`working`), and at least `sizing`, the quarter the loop
/// sizes its batches from. What the store holds past it stays where it is
fn tier_budget<P: Spec<Fp = u64>>(store: &mut Store, eng: &Cpu<P>, a: &Auto, sizing: u64) {
    let work = working(eng.level.cap(), eng.hot.g.nb, eng.chunk as u64, P::W, sizing);
    store.set_budget(a.ram.saturating_sub(work).max(sizing));
}

/// The host memory the spill tier's level loop takes beside its store, for a level table of
/// `slots` slots, a hot tier of `nb` buckets, chunks of `chunk` states of `w` words, and a
/// loop that sizes its batches and flush pieces from `sizing` bytes: the two tables, one chunk
/// of whole states being expanded, a batch of misses with up to one more span's worth past it
/// (their words and 16 bytes each to sort them), and one flush piece
fn working(slots: u64, nb: u64, chunk: u64, w: usize, sizing: u64) -> u64 {
    let w_bytes = (w as u64).saturating_mul(8);
    let per_miss = w_bytes.saturating_add(16);
    let span_misses = chunk.saturating_mul(per_miss);
    let batch = span_misses.max(sizing / 4);
    slots
        .saturating_mul(8)
        .saturating_add(nb.saturating_mul(cset::WORDS as u64 * 8))
        .saturating_add(chunk.saturating_mul(w_bytes))
        .saturating_add(batch)
        .saturating_add(span_misses)
        .saturating_add(sizing / 4)
}

/// Resumes, with `--recover` under an auto-sized table, a checkpoint whose visited set and
/// frontier would not fit `a.ram` in the plain table: the search goes on in the spill tier
/// (`auto_engine`) from the checkpoint's runs, as one that spilled before it was saved
pub(crate) fn recover<P: Spec<Fp = u64>>(inline: bool, threads: usize, a: &Auto, mut ck: Session, deadlock: bool) -> Result<Value> {
    ck.set_mode(Mode::Spill);
    let (depth, held) = ck.resuming().map_or((0, 0), |l| (l.tot.depth, l.tot.distinct));
    let (cfg, mut eng) = auto_engine::<P>(inline, threads, a)?;
    let start = Instant::now();
    // the checkpointed run checked Init's states and did their effects before it was saved
    let gate = crate::init_order::Gate::Muted(crate::trace::PrunedChecks::Checked);
    let (tot, spill, paused) = search::<P, _>(&mut eng, &cfg, threads, false, Some(&mut ck), deadlock, gate)?;
    let secs = start.elapsed().as_secs_f64();
    let mut extra = json!({"threads": threads, "slots": 0, "alloc_s": 0.0, "inline": inline, "auto": {"start_slots": a.start_for(FpTable::<u64>::SLOT_BYTES), "grows": 0, "grow_s": 0.0, "ram_budget": a.ram, "spilled": true, "spill_depth": depth, "spill_states": held}});
    tier_extra(&eng, spill, &mut extra);
    Ok(crate::checkpoint::reported(Some(ck), summary::<P>("cpu", &tot, secs, extra), paused))
}

/// The sizes of the spill tier's tables
#[derive(Clone, Copy, Debug)]
pub(crate) struct Tables {
    /// The level table's slots, a frontier chunk holding an eighth as many states, fewer for
    /// a wide state (`chunk_len`)
    pub slots: u64,
    /// The hot tier's buckets (`--compact <nb>`)
    pub buckets: u64,
}

/// Creates a CPU engine that uses the caller's scheduler for expansion and filtering
pub fn cpu_engine<P: Spec, X: Executor>(exec: X, slots: u64, buckets: u64, chunk: usize) -> Result<impl Engine<P::Fp>> {
    Cpu::<P, X, KeyCache<P::Fp>>::new(exec, false, slots, buckets, chunk)
}

/// Admits the generated model to the distributed level driver
pub fn distributed_model<'a, P: Spec>(shape: &'a super::Shape<'a>) -> Result<warpspec_store::distributed::Safety<'a>> {
    use warpspec_store::distributed::{Features, Safety};
    let m = P::meta();
    if shape.w != P::W {
        color_eyre::eyre::bail!("distributed state width differs from model")
    }
    Safety::new(
        shape,
        Features {
            intern: m.intern.is_some(),
            runtime: m.runtime.is_some(),
            liveness: m.live.on,
            view: m.view,
            symmetry: m.symmetry,
        },
    )
}

/// Runs spill storage with the model's full key, including both words under `--fp128`
pub(crate) fn run_full<P: Spec>(
    inline: bool,
    threads: usize,
    tables: Tables,
    cfg: &Config,
    ck: &CheckpointArgs,
    deadlock: bool,
    gate: crate::init_order::Gate,
) -> Result<Value> {
    let mut ck = Session::open::<P>(ck, Mode::Spill, deadlock)?;
    let mut engine = Cpu::<P, _, KeyCache<P::Fp>>::new(
        Threads(threads),
        inline,
        tables.slots,
        tables.buckets,
        chunk_len::<P>(tables.slots),
    )?;
    let start = Instant::now();
    let (tot, spill, paused) = search::<P, _>(&mut engine, cfg, threads, false, ck.as_mut(), deadlock, gate)?;
    let extra = json!({"threads":threads,"level_slots":tables.slots,"fingerprint_bits":P::Fp::BITS,"inline":inline,"spill":spill,"peak_rss":peak_rss()});
    let out = summary::<P>("cpu", &tot, start.elapsed().as_secs_f64(), extra);
    Ok(crate::checkpoint::reported(ck, out, paused))
}

/// `gen-cpu-bfs --compact <nb> --spill`, its tables sized by `tables`
pub(crate) fn run<P: Spec<Fp = u64>>(inline: bool, threads: usize, tables: Tables, cfg: &Config, ck: &CheckpointArgs, deadlock: bool, gate: crate::init_order::Gate) -> Result<Value> {
    let Tables { slots, buckets: nb } = tables;
    let mut ck = Session::open::<P>(ck, Mode::Spill, deadlock)?;
    let t_alloc = Instant::now();
    let mut eng = Cpu::<P> { level: FpTable::new(slots)?, hot: CSet::new(nb)?, exec:Threads(threads), inline, chunk: chunk_len::<P>(slots), grow: false, hot_max: 0, hot_grows: 0, _p: PhantomData };
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let start = Instant::now();
    let (tot, spill, paused) = search::<P, _>(&mut eng, cfg, threads, false, ck.as_mut(), deadlock, gate)?;
    let secs = start.elapsed().as_secs_f64();
    let g = eng.hot.g;
    let out = summary::<P>("cpu", &tot, secs, json!({"threads": threads, "level_slots": slots, "alloc_s": alloc_s, "inline": inline, "compact": {"buckets": g.nb, "entry_bits": g.wbits, "per_bucket": g.per, "bytes": g.bytes()}, "spill": spill, "peak_rss": peak_rss()}));
    Ok(crate::checkpoint::reported(ck, out, paused))
}

#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::generated::{Cause, Stopped, lm_c6, trace_diehard};

    /// The spill tier's search of `P` on a level table of `slots` slots that doubles when one
    /// state's successors overflow it if `grow`, with every run in host memory under `dir`
    fn tiny<P: Spec<Fp = u64>>(slots: u64, grow: bool, dir: &str) -> Result<(u64, u64, u64)> {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/spill-tests").join(dir);
        std::fs::create_dir_all(&dir)?;
        let cfg = Config { dir, ram: 1 << 30 };
        let mut eng = Cpu::<P> { level: FpTable::new(slots)?, hot: CSet::new(1 << 16)?, exec: Threads(4), inline: false, chunk: 1024, grow, hot_max: 0, hot_grows: 0, _p: PhantomData };
        let (t, _, _) = search::<P, _>(&mut eng, &cfg, 4, false, None, P::meta().check_deadlock, crate::init_order::Gate::Muted(crate::trace::PrunedChecks::Checked))?;
        Ok((t.distinct, t.gen_all, t.depth))
    }

    fn stopped(r: Result<(u64, u64, u64)>) -> Stopped {
        r.expect_err("a stopped run").downcast::<Stopped>().expect("a spec error")
    }

    #[test]
    fn a_level_table_one_states_successors_overflow_grows_and_keeps_the_counts() {
        let want = tiny::<lm_c6::Params>(1 << 16, false, "grow-lm-fixed").expect("lm_c6 holds");
        assert_eq!(want, (724_274, 2_729_079, 61));
        assert_eq!(tiny::<lm_c6::Params>(2, true, "grow-lm-tiny").expect("lm_c6 holds"), want);

        let err = tiny::<lm_c6::Params>(2, false, "grow-lm-off").expect_err("a full level table");
        assert!(err.to_string().contains("table full"), "{err:#}");
    }

    #[test]
    fn a_violation_among_one_states_overflowing_successors_is_found() {
        let want = stopped(tiny::<trace_diehard::Params>(1 << 16, false, "grow-dh-fixed"));
        assert!(matches!(want.cause, Cause::Invariant { .. }), "{:?}", want.cause);
        let got = stopped(tiny::<trace_diehard::Params>(2, true, "grow-dh-tiny"));
        assert_eq!(got.cause, want.cause);
        assert_eq!(got.other, 0);

        // without growing, the overflowing states' successors are dropped and the jugs never
        // reach 4 gallons
        let err = tiny::<trace_diehard::Params>(2, false, "grow-dh-off").expect_err("a full level table");
        assert!(err.downcast_ref::<Stopped>().is_none_or(|s| !matches!(s.cause, Cause::Invariant { .. })), "{err:#}");
        assert!(err.to_string().contains("table full"), "{err:#}");
    }

    #[test]
    fn grow_hot_never_exceeds_simultaneous_old_plus_new_room() {
        let bucket = cset::WORDS as u64 * 8;
        // room for 128 buckets total: starting at 32 buckets, doubling to 64 fits (32 + 64 <= 128),
        // then doubling from 64 to 128 would need 64 + 128 = 192 > 128, so grow_hot refuses
        let mut eng = Cpu::<lm_c6::Params> {
            level: FpTable::new(16).unwrap(),
            hot: CSet::new(32).unwrap(),
            exec:Threads(2),
            inline: false,
            chunk: 16,
            grow: true,
            hot_max: 128 * bucket,
            hot_grows: 0,
            _p: PhantomData,
        };
        let keys: Vec<u64> = (1u64..=64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
        assert_eq!(eng.insert(&[], &keys).unwrap(), 0);
        let mut lost = Vec::new();
        assert!(eng.grow_hot(&mut |k| { lost.extend(k); Ok(()) }).unwrap());
        assert_eq!(eng.hot.g.nb, 64);
        assert_eq!(eng.hot_grows, 1);
        for &k in &keys {
            assert!(eng.hot.has(k) || lost.contains(&k));
        }
        // next growth cannot fit both 64 old + >=96 new buckets within 128 buckets
        assert!(!eng.grow_hot(&mut |_| Ok(())).unwrap());
        assert_eq!(eng.hot.g.nb, 64);
        assert_eq!(eng.hot_grows, 1);
    }
}
