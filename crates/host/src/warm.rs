//! The warm tier of the plain CPU search's compact set (`shards`): the keys of the table's
//! passes since the set's last fold, in the compact set of store/src/cset.rs split into the same
//! shards by the fingerprints' top bits.
//!
//! Unlike the set's Elias-Fano shards, which a pass must rebuild whole, a shard here takes keys
//! in place, a few CAS-claimed entries each, so a pass costs about its own keys: each shard grows
//! on its own, by as little as it needs, into an anonymous mapping of its own, so nothing is held
//! twice but the few shards growing. A shard stores none of the top bits that picked it
//! (`cset::Geo::sub`), at 6 to 7 bytes a key. Once the warm keys reach a quarter of the cold
//! ones, the set folds each shard's keys into its Elias-Fano shard and empties it here.
//!
//! As in the compact set, lookups and inserts run in separate phases, and inserts only add keys
//! known to be absent and distinct.

use warpspec_store::cset;
use crate::generated::par_over;
use color_eyre::eyre::{Result, bail};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use crate::shards::{SHARD_BITS, SHARDS};
/// Bits a shard tells its keys apart by
const KBITS: u32 = 64 - SHARD_BITS;
/// Load a shard may reach; one that a pass of new keys would take past it grows first
const MAX_LOAD: f64 = 0.9;
/// Load a shard grown for new keys holds once they are in
const TARGET_LOAD: f64 = 0.8;
/// Least a shard grows by, so that one key over its load does not grow it by one bucket
const MIN_GROWTH: f64 = 1.125;
/// Fewest buckets a shard has: one page, since each shard is a mapping of its own and a smaller
/// one would still take a page
const SHARD_MIN_NB: u64 = 4096 / (cset::WORDS as u64 * 8);
/// Most buckets a shard may have, the most `cset::Geo` takes
const SHARD_MAX_NB: u64 = 1 << 32;

/// Zeroed words in an anonymous mapping of their own, unmapped when dropped
struct Words {
    map: memmap2::MmapMut,
    len: usize,
}

impl Words {
    fn zeroed(len: usize) -> Result<Self> {
        Ok(Self { map: memmap2::MmapMut::map_anon(len * 8)?, len })
    }

    #[inline(always)]
    fn get(&self) -> &[AtomicU64] {
        // SAFETY: the mapping is page-aligned, `len` words long and lives as long as `self`;
        // AtomicU64 has the size and alignment of u64, and all access goes through atomics
        unsafe { std::slice::from_raw_parts(self.map.as_ptr().cast::<AtomicU64>(), self.len) }
    }
}

/// One shard: a compact set of the keys whose top `SHARD_BITS` bits are its index, or nothing
/// while it holds no keys, so that an empty warm tier takes no memory
pub(crate) struct Shard {
    g: cset::Geo,
    w: Option<Words>,
    /// Keys it holds
    keys: u64,
}

#[inline(always)]
fn word(w: &[AtomicU64], j: u64, k: usize) -> &AtomicU64 {
    &w[j as usize * cset::WORDS + k]
}

impl Shard {
    fn new(nb: u64) -> Result<Self> {
        if !(cset::MIN_NB..=1 << 32).contains(&nb) {
            bail!("checker error: a compact set shard of {nb} buckets");
        }
        Ok(Self { g: cset::Geo::sub(nb, KBITS), w: Some(Words::zeroed(nb as usize * cset::WORDS)?), keys: 0 })
    }

    /// A shard of no buckets, which the first keys it takes grow
    fn empty() -> Self {
        Self { g: cset::Geo::sub(SHARD_MIN_NB, KBITS), w: None, keys: 0 }
    }

    #[inline(always)]
    fn has(&self, fp: u64) -> bool {
        let Some(w) = &self.w else { return false };
        let w = w.get();
        self.g.has(|j| std::array::from_fn(|k| word(w, j, k).load(Ordering::Relaxed)), fp)
    }

    /// Adds `fp`, absent and distinct from every concurrent insert; false when full
    #[inline(always)]
    fn add(&self, fp: u64) -> bool {
        let Some(w) = &self.w else { return false };
        let w = w.get();
        self.g.add(
            |j| cset::count(word(w, j, 7).load(Ordering::Relaxed)),
            |j| {
                let a = word(w, j, 7);
                let mut cur = a.load(Ordering::Relaxed);
                loop {
                    let n = cset::count(cur);
                    if n >= self.g.per {
                        return None;
                    }

                    match a.compare_exchange_weak(cur, cur + (1 << cset::COUNT_SHIFT), Ordering::Relaxed, Ordering::Relaxed) {
                        Ok(_) => return Some(n),
                        Err(seen) => cur = seen,
                    }
                }
            },
            |j, k, bits| {
                word(w, j, k).fetch_or(bits, Ordering::Relaxed);
            },
            fp,
        )
    }

    /// Writes the low `KBITS` bits of its keys to `out`, exactly as long, and empties it, given
    /// back to the system
    pub(crate) fn take_into(&mut self, out: &mut [u64]) -> Result<()> {
        let s = std::mem::replace(self, Shard::empty());
        assert_eq!(out.len() as u64, s.keys, "checker error: room for {} of a warm shard's {} keys", out.len(), s.keys);
        let mut n = 0;
        s.each(|k| {
            out[n] = k;
            n += 1;
        });
        assert_eq!(n as u64, s.keys, "checker error: a warm shard listed {n} of its {} keys", s.keys);
        Ok(())
    }

    fn cap(&self) -> u64 {
        if self.w.is_none() { 0 } else { self.g.nb * self.g.per as u64 }
    }

    fn bytes(&self) -> u64 {
        if self.w.is_none() { 0 } else { self.g.bytes() }
    }

    /// Calls `f` with the low `KBITS` bits of every key it holds
    fn each(&self, mut f: impl FnMut(u64)) {
        let Some(words) = &self.w else { return };
        let words = words.get();
        for j in 0..self.g.nb {
            let w: [u64; cset::WORDS] = std::array::from_fn(|k| word(words, j, k).load(Ordering::Relaxed));
            if cset::count(w[7]) > 0 {
                self.g.keys(j, &w, &mut f);
            }
        }
    }

    /// This shard's keys and `more`, in a shard of at least `nb` buckets; bigger again until
    /// every key finds an entry
    fn grown(&self, mut nb: u64, more: &[u64]) -> Result<Shard> {
        loop {
            let new = Shard::new(nb)?;
            let mut ok = true;
            self.each(|k| ok &= new.add(k));
            for &k in more {
                ok &= ok && new.add(k);
            }

            if ok {
                return Ok(Shard { keys: self.keys + more.len() as u64, ..new });
            }
            if nb >= SHARD_MAX_NB {
                bail!("checker error: a compact set shard of {nb} buckets has no room for its {} keys", self.keys + more.len() as u64);
            }
            nb = grow_nb(nb, nb as f64 * MIN_GROWTH);
        }
    }
}

/// The bucket count for `need` entries at `TARGET_LOAD`, at least `SHARD_MIN_NB` and `floor`
fn nb_for(need: f64, floor: u64) -> u64 {
    let mut nb = SHARD_MIN_NB;
    // the entries a bucket holds depend on the count, so settle it in a few rounds
    for _ in 0..4 {
        let per = cset::Geo::sub(nb, KBITS).per as f64;
        nb = ((need / (per * TARGET_LOAD)).ceil() as u64).clamp(SHARD_MIN_NB, SHARD_MAX_NB);
    }
    nb.max(floor).min(SHARD_MAX_NB)
}

/// A bucket count past `nb`, at least `want`
fn grow_nb(nb: u64, want: f64) -> u64 {
    (want.ceil() as u64).max(nb + 1).min(SHARD_MAX_NB)
}

/// The warm tier, sharded
pub(crate) struct Warm {
    sets: Vec<Shard>,
    /// Times a shard grew, passes that added keys, and the seconds they took
    pub(crate) grows: u64,
    pub(crate) passes: u64,
    pub(crate) pass_s: f64,
}

/// The shard of `fp`
#[inline(always)]
fn shard_of(fp: u64) -> usize {
    (fp >> KBITS) as usize
}

impl Warm {
    pub(crate) fn new() -> Result<Self> {
        let sets = (0..SHARDS).map(|_| Shard::empty()).collect();
        Ok(Self { sets, grows: 0, passes: 0, pass_s: 0.0 })
    }

    /// Whether the set holds `fp`; no insert may run concurrently
    #[inline(always)]
    pub(crate) fn has(&self, fp: u64) -> bool {
        self.sets[shard_of(fp)].has(fp)
    }

    /// Keys held
    pub(crate) fn len(&self) -> u64 {
        self.sets.iter().map(|s| s.keys).sum()
    }

    /// Bytes the buckets take
    pub(crate) fn bytes(&self) -> u64 {
        self.sets.iter().map(Shard::bytes).sum()
    }

    /// Keys shard `i` holds
    pub(crate) fn shard_len(&self, i: usize) -> u64 {
        self.sets[i].keys
    }

    /// Bytes shard `i` takes
    pub(crate) fn shard_bytes(&self, i: usize) -> u64 {
        self.sets[i].bytes()
    }

    /// Calls `f` with every key held, a shard at a time; no insert may run concurrently
    pub(crate) fn each(&self, mut f: impl FnMut(u64)) {
        for (i, s) in self.sets.iter().enumerate() {
            let top = (i as u64) << KBITS;
            s.each(|k| f(top | k));
        }
    }

    /// The shards, to be emptied one by one as the set folds them into its cold shards
    pub(crate) fn shards_mut(&mut self) -> &mut [Shard] {
        &mut self.sets
    }

    /// Per shard, the bucket count it grows to before taking `counts[i]` more keys, if it must
    fn plan(&self, counts: &[u64]) -> Vec<Option<u64>> {
        self.sets
            .iter()
            .zip(counts)
            .map(|(s, &n)| {
                let need = s.keys + n;
                // an empty shard grows to what its keys need; a full one by at least MIN_GROWTH
                let floor = if s.w.is_none() { SHARD_MIN_NB } else { grow_nb(s.g.nb, s.g.nb as f64 * MIN_GROWTH) };
                (n > 0 && need as f64 > s.cap() as f64 * MAX_LOAD).then(|| nb_for(need as f64, floor))
            })
            .collect()
    }

    /// The bytes the set takes once it takes `counts[i]` more keys in each shard, and the most
    /// it takes while doing so, `threads` shards growing at a time
    pub(crate) fn bytes_taking(&self, counts: &[u64], threads: usize) -> (u64, u64) {
        let plan = self.plan(counts);
        let after: u64 = self.sets.iter().zip(&plan).map(|(s, p)| p.map_or(s.bytes(), |nb| nb * cset::WORDS as u64 * 8)).sum();
        // the old copies of the biggest shards that grow at once
        let mut olds: Vec<u64> = self.sets.iter().zip(&plan).filter(|(_, p)| p.is_some()).map(|(s, _)| s.bytes()).collect();
        olds.sort_unstable_by(|a, b| b.cmp(a));
        let held: u64 = olds.iter().take(threads.max(1)).sum();
        (after, after + held)
    }

    /// Grows the shards `plan` names, `threads` at a time, each with the keys `more` lists for it
    fn grow(&mut self, plan: &[Option<u64>], more: &mut [Vec<u64>], threads: usize) -> Result<()> {
        let work: Vec<(&mut Shard, u64, &[u64])> = self.sets.iter_mut().zip(plan).zip(more.iter()).filter_map(|((s, p), m)| p.map(|nb| (s, nb, &m[..]))).collect();
        let n = work.len();
        if n == 0 {
            return Ok(());
        }

        let (failed, done) = {
            let work = Mutex::new(work);
            let failed = Mutex::new(None);
            let done = AtomicUsize::new(0);
            let run = || {
                loop {
                    let Some((s, nb, m)) = work.lock().unwrap().pop() else { break };
                    // the old shard is unmapped as the new one replaces it
                    match s.grown(nb, m) {
                        Ok(new) => *s = new,
                        Err(e) => {
                            failed.lock().unwrap().get_or_insert(e);
                            break;
                        }
                    }
                    done.fetch_add(1, Ordering::Relaxed);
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
            (failed.into_inner().unwrap(), done.into_inner())
        };
        if let Some(e) = failed {
            return Err(e);
        }
        self.grows += done as u64;
        for m in more.iter_mut() {
            m.clear();
        }
        Ok(())
    }

    /// Adds every key `table` holds, none of which the set holds, growing the shards that need
    /// it first, `threads` at a time; `counts` is `Shards::counts` of the table. The table is
    /// left as it was
    pub(crate) fn take(&mut self, slots: &[AtomicU64], counts: &[u64], threads: usize) -> Result<()> {
        let t = std::time::Instant::now();
        let plan = self.plan(counts);
        let mut more = vec![Vec::new(); SHARDS];
        self.grow(&plan, &mut more, threads)?;
        let sets = &self.sets;
        let lost: Vec<u64> = par_over(&[slots], threads, Vec::new, |v, s| {
            let k = s.load(Ordering::Relaxed);
            if k != 0 && !sets[shard_of(k)].add(k) {
                v.push(k);
            }
        })
        .concat();
        let mut short = vec![0u64; SHARDS];
        for &k in &lost {
            short[shard_of(k)] += 1;
        }
        for ((s, &n), &m) in self.sets.iter_mut().zip(counts).zip(&short) {
            s.keys += n - m;
        }

        // a key that found every bucket it may use full goes into its shard as it grows
        if !lost.is_empty() {
            for k in lost {
                more[shard_of(k)].push(k);
            }
            let plan: Vec<Option<u64>> = self.sets.iter().zip(&more).map(|(s, m)| (!m.is_empty()).then(|| grow_nb(s.g.nb, s.g.nb as f64 * MIN_GROWTH))).collect();
            self.grow(&plan, &mut more, threads)?;
        }

        self.passes += 1;
        self.pass_s += t.elapsed().as_secs_f64();
        Ok(())
    }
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
    fn passes_of_keys_grow_the_shards_and_lose_nothing() {
        let mut set = Warm::new().unwrap();
        let mut all = Vec::new();
        // passes of growing size, as a search's table hands its keys over
        let mut at = 1;
        for pass in 0..6u64 {
            let n = 20_000 << pass;
            let t = table(at..at + n, mix);
            let counts = crate::shards::Shards::counts(t.slots(), 8);
            assert_eq!(counts.iter().sum::<u64>(), n);
            set.take(t.slots(), &counts, 8).unwrap();
            all.extend((at..at + n).map(mix));
            at += n;
            assert_eq!(set.len(), all.len() as u64);
            for s in &set.sets {
                assert!(s.keys as f64 <= s.cap() as f64 * MAX_LOAD + 1.0 || s.g.nb == SHARD_MIN_NB, "{} keys in {} entries", s.keys, s.cap());
                assert!(s.w.is_some() || s.keys == 0);
            }
        }

        for &k in &all {
            assert!(set.has(k), "lost {k:#x}");
        }
        let absent = (at..at + 100_000).map(mix).filter(|k| set.has(*k)).count();
        assert_eq!(absent, 0);
        // the shards stay between the load a growth leaves and the most they may reach; at
        // these sizes they use the narrow layouts, so the bytes a key are more than at scale
        let load = set.len() as f64 / set.sets.iter().map(Shard::cap).sum::<u64>() as f64;
        assert!((0.7..=MAX_LOAD).contains(&load), "load {load}");

        // each shard gives its keys back once, and is left empty
        let mut listed = Vec::new();
        for i in 0..SHARDS {
            let mut keys = vec![0u64; set.shard_len(i) as usize];
            set.shards_mut()[i].take_into(&mut keys).unwrap();
            assert_eq!(set.shard_len(i), 0);
            assert_eq!(set.shard_bytes(i), 0);
            listed.extend(keys.into_iter().map(|k| (i as u64) << KBITS | k));
        }
        assert_eq!(set.len(), 0);
        listed.sort_unstable();
        all.sort_unstable();
        assert_eq!(listed, all);
    }

    /// How full one shard gets before an insert finds no entry, and the buckets a lookup reads
    #[test]
    #[ignore]
    fn probe_load_limits() {
        for nb in [1u64 << 12, 1 << 16, 1 << 20] {
            let sh = Shard::new(nb).unwrap();
            let cap = sh.cap();
            let mut i = 0u64;
            let mut marks = vec![0.80, 0.85, 0.90, 0.93, 0.95, 0.97, 0.98, 0.99];
            loop {
                i += 1;
                if !sh.add(mix(i) >> SHARD_BITS) {
                    println!("nb {nb} per {} first failure at load {:.4}", sh.g.per, i as f64 / cap as f64);
                    break;
                }
                if !marks.is_empty() && i as f64 >= cap as f64 * marks[0] {
                    let l = marks.remove(0);
                    // buckets read by lookups of absent keys
                    let probes = std::cell::Cell::new(0u64);
                    let n = 20_000;
                    for k in 0..n {
                        sh.g.has(|j| { probes.set(probes.get() + 1); std::array::from_fn(|w| word(sh.w.as_ref().unwrap().get(), j, w).load(Ordering::Relaxed)) }, mix(1 << 40 | k) >> SHARD_BITS);
                    }
                    println!("nb {nb} load {l}: {:.2} buckets a miss", probes.get() as f64 / n as f64);
                }
            }
        }
    }

    #[test]
    fn keys_in_one_shard_are_told_apart_by_their_low_bits() {
        // every key in shard 5, differing only below the shard bits, and many in few buckets
        let f = |i: u64| (5u64 << KBITS) | mix(i) >> SHARD_BITS;
        let mut set = Warm::new().unwrap();
        let t = table(0..50_000, f);
        let counts = crate::shards::Shards::counts(t.slots(), 4);
        assert_eq!(counts[5], 50_000);
        set.take(t.slots(), &counts, 4).unwrap();
        assert!((0..50_000).all(|i| set.has(f(i))));
        assert!(!(50_000..60_000).any(|i| set.has(f(i))));
        // the same low bits under another shard are another key
        assert!(!(0..1000).any(|i| set.has(f(i) ^ (1 << KBITS))));
    }
}
