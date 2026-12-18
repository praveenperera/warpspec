//! The plain CPU search's compact visited set once its table outgrows `Auto::compact_slots`:
//! the fingerprints, split into shards by their top bits, in two tiers.
//!
//! The cold tier holds most keys: each shard a sorted set in Elias-Fano code (`ef`) of the bits
//! below the top ones, about `log2(2^53 / n) + 2.3` bits a key for `n` keys, 4 to 5 bytes at the
//! sizes a search reaches, within a bit of the least an exact set of 64-bit fingerprints can
//! take. Such a shard is only ever read, and adding keys means building it anew. The warm tier
//! (`warm`), the compact set of store/src/cset.rs in the same shards at 6 to 7 bytes a key, takes
//! keys in place. So a pass (`take`) moves the table's keys into the warm tier, at a cost of about
//! its own keys, until the warm keys would reach a quarter of the cold ones; then the pass folds
//! them, with the table's, into the cold tier, each shard built anew and the old one and its
//! warm shard given back, a shard a thread at a time. A fold reads and writes the whole set, so
//! the folds of a search grow its set by a quarter each, and together read and write it a few
//! times; were every pass a fold, the passes of a search of 11 billion keys would rewrite it
//! hundreds of times. The set takes 4.2 to 4.8 bytes a key, as the warm tier fills. Below 16
//! million keys every pass folds, as rebuilding the set costs little there.
//!
//! Lookups and passes run in separate phases, and a pass adds only keys the set lacks: the
//! search looks a key up here only once its table lacks it, and adds it to the table only if
//! the set lacks it too.

use crate::ef::{self, Ef};
use crate::generated::par_over;
use crate::warm::{self, Warm};
use color_eyre::eyre::{Result, bail};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// Top bits of a fingerprint that pick its shard
pub(crate) const SHARD_BITS: u32 = 11;
pub(crate) const SHARDS: usize = 1 << SHARD_BITS;
/// Bits a shard tells its keys apart by
const KBITS: u32 = 64 - SHARD_BITS;
/// Most keys a fold gathers at once, 256 MiB of them, for the shards it merges them into next
const ROUND_KEYS: u64 = 1 << 25;
/// A pass folds once the warm keys would reach the cold ones over this
const FOLD: u64 = 4;
/// Cold keys below which every pass folds: rebuilding a set of under 16 million keys takes a
/// fraction of a second, and a warm tier would take a page in every shard, which a budget of a
/// few megabytes has no room for
const WARM_FROM: u64 = 1 << 24;

/// The compact visited set, sharded
pub(crate) struct Shards {
    cold: Vec<Ef>,
    warm: Warm,
    /// Cold shards built anew, passes that added keys, the seconds they took, and the passes
    /// that folded
    rebuilt: u64,
    pub(crate) passes: u64,
    pub(crate) pass_s: f64,
    pub(crate) folds: u64,
    /// `WARM_FROM`, but for tests
    warm_from: u64,
}

/// The shard of `fp`
#[inline(always)]
fn shard_of(fp: u64) -> usize {
    (fp >> KBITS) as usize
}

/// The bits of `fp` its shard keeps
#[inline(always)]
fn low(fp: u64) -> u64 {
    fp & ((1u64 << KBITS) - 1)
}

impl Shards {
    pub(crate) fn new() -> Result<Self> {
        Ok(Self { cold: (0..SHARDS).map(|_| Ef::empty(KBITS)).collect(), warm: Warm::new()?, rebuilt: 0, passes: 0, pass_s: 0.0, folds: 0, warm_from: WARM_FROM })
    }

    /// Whether the set holds `fp`; no pass may run concurrently. The warm shard is looked in
    /// first, as it takes one read where the cold shard takes three dependent ones (on
    /// MCDeepSwitch the order made no difference to the run's cycles)
    #[inline(always)]
    pub(crate) fn has(&self, fp: u64) -> bool {
        self.warm.has(fp) || self.cold[shard_of(fp)].has(low(fp))
    }

    /// Keys held
    pub(crate) fn len(&self) -> u64 {
        self.cold_len() + self.warm.len()
    }

    fn cold_len(&self) -> u64 {
        self.cold.iter().map(Ef::len).sum()
    }

    /// Keys in the warm tier
    pub(crate) fn warm_len(&self) -> u64 {
        self.warm.len()
    }

    /// Bytes the shards take
    pub(crate) fn bytes(&self) -> u64 {
        self.cold.iter().map(Ef::bytes).sum::<u64>() + self.warm.bytes()
    }

    /// Shards built anew or grown, in either tier
    pub(crate) fn grows(&self) -> u64 {
        self.rebuilt + self.warm.grows
    }

    /// Calls `f` with every key held, the cold tier's and then the warm tier's; no pass may run
    /// concurrently
    pub(crate) fn each(&self, mut f: impl FnMut(u64)) {
        for (i, s) in self.cold.iter().enumerate() {
            let top = (i as u64) << KBITS;
            s.each(|k| f(top | k));
        }
        self.warm.each(f);
    }

    /// Calls `f` with every key, in ascending order, one shard's keys at a time, and the bytes
    /// the shard took in both tiers; each shard is given back to the system once listed
    pub(crate) fn drain(mut self, mut f: impl FnMut(Vec<u64>, u64) -> Result<()>) -> Result<()> {
        let cold = std::mem::take(&mut self.cold);
        for (i, s) in cold.into_iter().enumerate() {
            let top = (i as u64) << KBITS;
            let w = self.warm.shard_len(i) as usize;
            let bytes = s.bytes() + self.warm.shard_bytes(i);
            let mut keys = vec![0u64; s.len() as usize + w];
            let (c, rest) = keys.split_at_mut(s.len() as usize);
            let mut n = 0;
            s.each(|k| {
                c[n] = k;
                n += 1;
            });
            drop(s);
            self.warm.shards_mut()[i].take_into(rest)?;
            if w > 0 {
                keys.sort_unstable();
            }
            for k in &mut keys {
                *k |= top;
            }
            f(keys, bytes)?;
        }
        Ok(())
    }

    /// Whether a pass of `n` more keys folds
    fn folds_with(&self, n: u64) -> bool {
        let cold = self.cold_len();
        cold < self.warm_from || self.warm.len() + n >= cold / FOLD
    }

    /// Per shard, the keys a fold of a pass taking `counts[i]` from the table merges into it
    fn fold_counts(&self, counts: &[u64]) -> Vec<u64> {
        counts.iter().enumerate().map(|(i, &c)| c + self.warm.shard_len(i)).collect()
    }

    /// The keys a fold gathers before merging them, `ROUND_KEYS` at most unless one shard
    /// takes more
    fn gathered(adds: &[u64]) -> u64 {
        let total: u64 = adds.iter().sum();
        total.min(ROUND_KEYS.max(adds.iter().copied().max().unwrap_or(0)))
    }

    /// The bytes the set takes once it takes `counts[i]` more keys in each shard, and the most
    /// it takes while doing so: in the warm tier, its shards growing a few at a time; folded,
    /// `threads` cold shards built at a time beside their old copies and warm shards, and the
    /// keys gathered for them
    pub(crate) fn bytes_taking(&self, counts: &[u64], threads: usize) -> (u64, u64) {
        let cold: u64 = self.cold.iter().map(Ef::bytes).sum();
        if !self.folds_with(counts.iter().sum()) {
            let (after, peak) = self.warm.bytes_taking(counts, threads);
            return (cold + after, cold + peak);
        }
        let adds = self.fold_counts(counts);
        let news: Vec<u64> = self.cold.iter().zip(&adds).map(|(s, &c)| Ef::bytes_for(s.len() + c, KBITS)).collect();
        let after = news.iter().sum::<u64>();
        let mut most = news.clone();
        most.sort_unstable_by(|a, b| b.cmp(a));
        let building: u64 = most.iter().take(threads.max(1)).sum();
        // each shard built takes no more than its old copy and warm shard gave back
        (after, (cold + self.warm.bytes()).max(after) + building + Self::gathered(&adds) * 8)
    }

    /// The most bytes a new set would take while it takes `keys` keys spread evenly over its
    /// shards, without making it: its first pass folds them all into the cold tier
    pub(crate) fn new_bytes_for(keys: u64, threads: usize) -> u64 {
        let n = keys.div_ceil(SHARDS as u64);
        let one = Ef::bytes_for(n, KBITS);
        (SHARDS + threads.max(1)) as u64 * one + keys.min(ROUND_KEYS.max(n)) * 8
    }

    /// The keys `table` holds per shard
    pub(crate) fn counts(slots: &[AtomicU64], threads: usize) -> Vec<u64> {
        let per = par_over(&[slots], threads, || vec![0u64; SHARDS], |c, s| {
            let k = s.load(Ordering::Relaxed);
            if k != 0 {
                c[shard_of(k)] += 1;
            }
        });
        let mut counts = vec![0u64; SHARDS];
        for c in per {
            for (t, n) in counts.iter_mut().zip(c) {
                *t += n;
            }
        }
        counts
    }

    /// Adds every key `table` holds, none of which the set holds; `counts` is `Shards::counts`
    /// of the table. The table is left as it was
    pub(crate) fn take(&mut self, slots: &[AtomicU64], counts: &[u64], threads: usize) -> Result<()> {
        let t = std::time::Instant::now();
        if self.folds_with(counts.iter().sum()) {
            self.fold(slots, counts, threads)?;
            self.folds += 1;
        } else {
            self.warm.take(slots, counts, threads)?;
        }
        self.passes += 1;
        self.pass_s += t.elapsed().as_secs_f64();
        Ok(())
    }

    /// `take`, folding the warm tier and the table's keys into the cold tier: the keys of a
    /// round of shards are gathered from the table and the warm shards, sorted per shard and
    /// merged into each, `threads` shards at a time
    fn fold(&mut self, slots: &[AtomicU64], counts: &[u64], threads: usize) -> Result<()> {
        // the table in parts, each counted and gathered by one thread, so that each part writes
        // each shard's keys to slots of its own, and no two threads share a cursor
        let parts = (threads.max(1) * 4).min(slots.len().div_ceil(1 << 12)).max(1);
        let len = slots.len().div_ceil(parts);
        let part = |p: usize| &slots[(p * len).min(slots.len())..((p + 1) * len).min(slots.len())];
        let per: Vec<Vec<u64>> = par_map(parts, threads, |p| {
            let mut c = vec![0u64; SHARDS];
            for x in part(p) {
                let k = x.load(Ordering::Relaxed);
                if k != 0 {
                    c[shard_of(k)] += 1;
                }
            }
            c
        });
        for (i, &c) in counts.iter().enumerate() {
            let held: u64 = per.iter().map(|p| p[i]).sum();
            if held != c {
                bail!("checker error: the table holds {held} keys of shard {i}, not the {c} counted before the pass");
            }
        }

        // rounds of shards from `a` whose keys fit in ROUND_KEYS, at least one a round
        let adds = self.fold_counts(counts);
        let mut rounds = Vec::new();
        let mut a = 0;
        while a < SHARDS {
            let mut b = a;
            let mut n = 0;
            while b < SHARDS && (b == a || n + adds[b] <= ROUND_KEYS) {
                n += adds[b];
                b += 1;
            }
            if n > 0 {
                rounds.push((a, b, n));
            }
            a = b;
        }
        let most = rounds.iter().map(|r| r.2).max().unwrap_or(0) as usize;
        if most > 0 {
            // one buffer for every round, faulted in at once
            let mut map = memmap2::MmapOptions::new().len(most * 8).populate().map_anon()?;
            // SAFETY: the mapping is page-aligned and `most` words long, and lives to the end
            let buf = unsafe { std::slice::from_raw_parts_mut(map.as_mut_ptr().cast::<u64>(), most) };
            for (a, b, n) in rounds {
                let keys = &mut buf[..n as usize];
                Self::gather(&per, part, a, b, &adds, keys, threads);
                self.merge_round(a, b, counts, &adds, keys, threads)?;
            }
        }
        Ok(())
    }

    /// Writes the low bits of the keys of shards `a..b` the parts of the table hold to `keys`,
    /// shard by shard, each shard's `adds[i]` slots starting with them; `per[p][i]` are the keys
    /// of shard `i` part `p` holds
    fn gather<'t>(per: &[Vec<u64>], part: impl Fn(usize) -> &'t [AtomicU64] + Sync, a: usize, b: usize, adds: &[u64], keys: &mut [u64], threads: usize) {
        // where part `p` writes its keys of shard `i`: after the earlier shards' slots, and the
        // earlier parts' keys of shard `i`
        let mut at: Vec<Vec<u64>> = vec![vec![0; b - a]; per.len()];
        let mut base = 0;
        for i in a..b {
            let mut o = base;
            for (p, row) in at.iter_mut().enumerate() {
                row[i - a] = o;
                o += per[p][i];
            }
            base += adds[i];
        }
        struct Out(*mut u64);
        // SAFETY: each part writes only the slots `at` gives it, which no other part writes
        unsafe impl Sync for Out {}
        let out = Out(keys.as_mut_ptr());
        let out = &out;
        par_map(per.len(), threads, |p| {
            let mut o = at[p].clone();
            for x in part(p) {
                let k = x.load(Ordering::Relaxed);
                let i = shard_of(k);
                if k != 0 && (a..b).contains(&i) {
                    // SAFETY: o[i - a] stays within part p's slots of shard i, inside `keys`
                    unsafe { *out.0.add(o[i - a] as usize) = low(k) };
                    o[i - a] += 1;
                }
            }
        });
    }

    /// Merges into each of cold shards `a..b` its `adds[i]` keys, laid end to end in shard order
    /// in `keys`: the table's `counts[i]`, gathered already, then its warm shard's, which are
    /// written there as the warm shard is emptied. `threads` shards at a time
    fn merge_round(&mut self, a: usize, b: usize, counts: &[u64], adds: &[u64], keys: &mut [u64], threads: usize) -> Result<()> {
        // each shard with keys to take, with its warm shard and its own slice of the keys
        let mut work: Vec<(&mut Ef, &mut warm::Shard, &mut [u64], usize)> = Vec::new();
        let mut rest = keys;
        let warm = &mut self.warm.shards_mut()[a..b];
        for ((s, w), i) in self.cold[a..b].iter_mut().zip(warm).zip(a..b) {
            let (mine, more) = rest.split_at_mut(adds[i] as usize);
            rest = more;
            if adds[i] > 0 {
                work.push((s, w, mine, counts[i] as usize));
            }
        }
        let jobs = work.len();
        let work = Mutex::new(work);
        let failed = Mutex::new(None);
        let done = AtomicUsize::new(0);
        let run = || {
            loop {
                let Some((s, w, add, from_table)) = work.lock().unwrap().pop() else { break };
                let built = w.take_into(&mut add[from_table..]).and_then(|()| {
                    add.sort_unstable();
                    ef::EfBuild::new(s.len() + add.len() as u64, KBITS)
                });
                // the old shard is unmapped as the new one replaces it
                match built {
                    Ok(b) => *s = ef::merge_into(b, s, add),
                    Err(e) => {
                        failed.lock().unwrap().get_or_insert(e);
                        break;
                    }
                }
                done.fetch_add(1, Ordering::Relaxed);
            }
        };
        let workers = threads.min(jobs).max(1);
        if workers == 1 {
            run();
        } else {
            std::thread::scope(|sc| {
                for _ in 0..workers {
                    sc.spawn(run);
                }
            });
        }
        if let Some(e) = failed.into_inner().unwrap() {
            return Err(e);
        }
        self.rebuilt += done.into_inner() as u64;
        Ok(())
    }
}

/// `f(i)` for i in 0..n, `threads` at a time, in order
fn par_map<R: Send>(n: usize, threads: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let out: Vec<Mutex<Option<R>>> = (0..n).map(|_| Mutex::new(None)).collect();
    let run = || {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                break;
            }
            let r = f(i);
            *out[i].lock().unwrap() = Some(r);
        }
    };
    let workers = threads.min(n).max(1);
    if workers == 1 {
        run();
    } else {
        std::thread::scope(|sc| {
            for _ in 0..workers {
                sc.spawn(run);
            }
        });
    }
    out.into_iter().map(|m| m.into_inner().unwrap().expect("every index ran")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mix(mut x: u64) -> u64 {
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    }

    /// A table of the distinct nonzero keys `f(i)` for i in `range`
    fn table(range: std::ops::Range<u64>, f: impl Fn(u64) -> u64) -> crate::generated::FpTable<u64> {
        let t = crate::generated::FpTable::new((range.end - range.start).next_power_of_two() * 4).unwrap();
        let slots = t.slots();
        for i in range {
            let k = f(i);
            if k != 0 {
                let cap = slots.len() as u64;
                let mut j = (k >> 20) % cap;
                loop {
                    let cur = slots[j as usize].load(Ordering::Relaxed);
                    if cur == k {
                        break;
                    }
                    if cur == 0 {
                        slots[j as usize].store(k, Ordering::Relaxed);
                        break;
                    }
                    j = (j + 1) % cap;
                }
            }
        }
        t
    }

    #[test]
    fn passes_go_warm_then_fold_cold_and_lose_nothing() {
        let mut set = Shards::new().unwrap();
        set.warm_from = 0;
        let mut all = Vec::new();
        // a big first pass, then small ones the warm tier takes until it would reach a quarter
        // of the cold keys, a big one that folds, and small ones left warm
        let passes = [200_000u64, 10_000, 10_000, 10_000, 10_000, 10_000, 10_000, 10_000, 10_000, 100_000, 5_000, 5_000, 5_000];
        // (folds, warm keys) after each pass
        let want = [(1, 0), (1, 10_000), (1, 20_000), (1, 30_000), (1, 40_000), (2, 0), (2, 10_000), (2, 20_000), (2, 30_000), (3, 0), (3, 5_000), (3, 10_000), (3, 15_000)];
        let mut at = 1;
        for (&n, &(folds, warm)) in passes.iter().zip(&want) {
            let t = table(at..at + n, mix);
            let counts = Shards::counts(t.slots(), 8);
            assert_eq!(counts.iter().sum::<u64>(), n);
            let fold = set.folds_with(n);
            let (after, peak) = set.bytes_taking(&counts, 8);
            set.take(t.slots(), &counts, 8).unwrap();
            if fold {
                assert_eq!(set.bytes(), after);
            }
            assert!(peak >= set.bytes());
            all.extend((at..at + n).map(mix));
            at += n;
            assert_eq!(set.len(), all.len() as u64);
            assert_eq!((set.folds, set.warm_len()), (folds, warm), "after the pass of {n}");
            for &k in all.iter().step_by(97) {
                assert!(set.has(k), "lost {k:#x}");
            }
        }

        for &k in &all {
            assert!(set.has(k), "lost {k:#x}");
        }
        let absent = (at..at + 100_000).map(mix).filter(|k| set.has(*k)).count();
        assert_eq!(absent, 0);

        // the cold and the warm keys of each shard come back together, in ascending order
        let mut listed = Vec::new();
        let mut last = 0u64;
        set.drain(|keys, _| {
            for &k in &keys {
                assert!(k >= last, "{k:#x} after {last:#x}");
                last = k;
            }
            listed.extend(keys);
            Ok(())
        })
        .unwrap();
        all.sort_unstable();
        assert_eq!(listed, all);
    }

    #[test]
    fn a_fold_past_one_round_gathers_its_keys_in_several() {
        // a fold of more than ROUND_KEYS keys would take a big table, so gather and merge the
        // rounds a fold splits into by hand: the shards' halves, then check the seam between them
        let mut set = Shards::new().unwrap();
        let t = table(1..200_001, mix);
        let counts = Shards::counts(t.slots(), 4);
        let slots = t.slots();
        let per = vec![counts.clone()];
        let h = SHARDS / 2;
        for (a, b) in [(0, h), (h, SHARDS)] {
            let mut keys = vec![0u64; counts[a..b].iter().sum::<u64>() as usize];
            Shards::gather(&per, |_| slots, a, b, &counts, &mut keys, 4);
            set.merge_round(a, b, &counts, &counts, &mut keys, 4).unwrap();
        }
        assert_eq!(set.len(), 200_000);
        assert!((1..200_001).all(|i| set.has(mix(i))));
        assert!(!(200_001..250_000).any(|i| set.has(mix(i))));
    }

    #[test]
    fn keys_in_one_shard_are_told_apart_by_their_low_bits() {
        // every key in shard 5, differing only below the shard bits, and many in few buckets
        let f = |i: u64| (5u64 << KBITS) | mix(i) >> SHARD_BITS;
        let mut set = Shards::new().unwrap();
        let t = table(0..50_000, f);
        let counts = Shards::counts(t.slots(), 4);
        assert_eq!(counts[5], 50_000);
        set.take(t.slots(), &counts, 4).unwrap();
        assert!((0..50_000).all(|i| set.has(f(i))));
        assert!(!(50_000..60_000).any(|i| set.has(f(i))));
        // the same low bits under another shard are another key
        assert!(!(0..1000).any(|i| set.has(f(i) ^ (1 << KBITS))));
    }

    /// Lookups a second and pass times at a search's sizes; run with --ignored --nocapture
    #[test]
    #[ignore]
    fn probe_lookup_and_pass_speed() {
        let threads = std::thread::available_parallelism().map_or(8, |n| n.get());
        let mut set = Shards::new().unwrap();
        let per = 1u64 << 26;
        let mut at = 1;
        for pass in 0..8u64 {
            let t = table(at..at + per, mix);
            let counts = Shards::counts(t.slots(), threads);
            let s = std::time::Instant::now();
            set.take(t.slots(), &counts, threads).unwrap();
            let take_s = s.elapsed().as_secs_f64();
            at += per;
            let n = 1u64 << 24;
            let s = std::time::Instant::now();
            let hits: u64 = par_over(&[&(0..n).collect::<Vec<u64>>()[..]], threads, || 0u64, |h, &i| {
                *h += set.has(mix(if i & 1 == 0 { 1 + i % (at - 1) } else { at + i })) as u64;
            })
            .iter()
            .sum();
            let look_s = s.elapsed().as_secs_f64();
            println!(
                "pass {pass}: {} keys ({} warm, {} folds), {:.2} bytes a key, take {take_s:.2} s, {:.0} M lookups a second over {threads} threads ({hits} hits)",
                set.len(),
                set.warm_len(),
                set.folds,
                set.bytes() as f64 / set.len() as f64,
                n as f64 / look_s / 1e6
            );
        }
    }
}
