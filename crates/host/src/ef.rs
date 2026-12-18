//! A sorted set of distinct keys below 2^u in Elias-Fano code, built once and then only read:
//! one shard of the plain search's compact set (`shards`).
//!
//! Each of the `n` keys splits into its low `l` bits, stored packed, and its high part
//! `key >> l`, a bucket in 0..2^(u-l): the buckets in order, each as a one for every key in it
//! and then a zero. With `l = u - ceil(log2 n)` there are n to 2n buckets, so a key takes
//! `log2(2^u / n)` bits and 2 to 3 more, the least an exact sorted set of random keys can take
//! but for under 1.5 bits. An index of where every `G` buckets start, 32 bits each, finds a
//! key's bucket in a few words, so a lookup reads the index, the high part and the low part:
//! three places, each about a cache line.

use color_eyre::eyre::{Result, bail};

/// Buckets of the high part one entry of the block index covers
const GB: u32 = 8;
const G: u64 = 1 << GB;

/// Keys a set may hold, so that the block index takes 32 bits an entry
pub(crate) const MAX_KEYS: u64 = u32::MAX as u64;

#[inline(always)]
fn ceil_log2(n: u64) -> u32 {
    if n <= 1 { 0 } else { 64 - (n - 1).leading_zeros() }
}

#[inline(always)]
fn mask(b: u32) -> u64 {
    if b >= 64 { u64::MAX } else { (1u64 << b) - 1 }
}

/// The 64 bits of `w` from bit `p` on; `w` has a word past every bit read
#[inline(always)]
fn get64(w: &[u64], p: u64) -> u64 {
    let i = (p >> 6) as usize;
    let s = (p & 63) as u32;
    let lo = w[i] >> s;
    if s == 0 { lo } else { lo | (w[i + 1] << (64 - s)) }
}

/// Asks for the cache lines holding bits `p` to `p + 127` of `w`, without waiting for them
#[inline(always)]
fn prefetch(w: &[u64], p: u64) {
    #[cfg(target_arch = "x86_64")]
    {
        let i = ((p >> 6) as usize).min(w.len() - 1);
        let at = w[i..].as_ptr();
        // SAFETY: a prefetch reads nothing and faults on no address; `at` is in `w`, and the
        // line after it is asked for only by address
        unsafe {
            use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
            _mm_prefetch::<_MM_HINT_T0>(at.cast());
            _mm_prefetch::<_MM_HINT_T0>(at.wrapping_add(8).cast());
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (w, p);
}

/// Where the `k`th set bit of `x` is, counting from 0; `x` has more than `k`
#[inline(always)]
fn select1(mut x: u64, mut k: u32) -> u32 {
    let mut at = 0;
    for half in [32u32, 16, 8] {
        let c = (x & mask(half)).count_ones();
        if k >= c {
            k -= c;
            x >>= half;
            at += half;
        }
    }
    for _ in 0..k {
        x &= x - 1;
    }
    at + x.trailing_zeros()
}

/// Where a set of `n` keys below 2^u keeps its parts, in words of its mapping
#[derive(Clone, Copy, Debug)]
struct Lay {
    #[cfg_attr(not(debug_assertions), allow(dead_code))]
    u: u32,
    l: u32,
    nblk: u64,
    hi: usize,
    lo: usize,
    words: usize,
}

impl Lay {
    fn of(n: u64, u: u32) -> Self {
        let l = u - ceil_log2(n).min(u);
        let nbk = 1u64 << (u - l);
        let nblk = nbk.div_ceil(G);
        // the index's 32-bit entries two a word, then each part with a word to spare for get64
        let hi = (nblk + 1).div_ceil(2) as usize;
        let lo = hi + (n + nbk).div_ceil(64) as usize + 1;
        let words = lo + (n * l as u64).div_ceil(64) as usize + 1;
        Self { u, l, nblk, hi, lo, words }
    }
}

pub(crate) struct Ef {
    /// None for no keys
    map: Option<memmap2::MmapMut>,
    n: u64,
    lay: Lay,
}

impl Ef {
    pub(crate) fn empty(u: u32) -> Self {
        Self { map: None, n: 0, lay: Lay::of(0, u) }
    }

    /// Keys held
    pub(crate) fn len(&self) -> u64 {
        self.n
    }

    /// Bytes its mapping takes
    pub(crate) fn bytes(&self) -> u64 {
        self.map.as_ref().map_or(0, |m| (m.len() as u64).next_multiple_of(4096))
    }

    /// Bytes a set of `n` keys below 2^u takes
    pub(crate) fn bytes_for(n: u64, u: u32) -> u64 {
        if n == 0 { 0 } else { (Lay::of(n, u).words as u64 * 8).next_multiple_of(4096) }
    }

    #[inline(always)]
    fn w(&self) -> Option<&[u64]> {
        // SAFETY: the mapping is page-aligned and `lay.words` words long, and lives as long as
        // `self`; after the build it is only read
        self.map.as_ref().map(|m| unsafe { std::slice::from_raw_parts(m.as_ptr().cast::<u64>(), self.lay.words) })
    }

    #[inline(always)]
    fn blk(w: &[u64], j: u64) -> u64 {
        (w[(j >> 1) as usize] >> ((j & 1) * 32)) & 0xffff_ffff
    }

    /// Whether the set holds `key`, below 2^u
    #[inline]
    pub(crate) fn has(&self, key: u64) -> bool {
        let Some(w) = self.w() else { return false };
        let Lay { l, hi, lo, .. } = self.lay;
        let hw = &w[hi..lo];
        let t = key >> l;
        let j = t >> GB;
        // the key's index of the first key in its block, and the bit where the block starts
        let mut i = Self::blk(w, j);
        let mut p = j * G + i;
        // pass the zeros that end the block's buckets before the key's
        let mut need = t & (G - 1);
        // the block's keys' low bits follow on from `i`'s, so start reading where the key's
        // bucket most likely has them while the high part is scanned, rather than after
        let est = i + (need * (Self::blk(w, j + 1) - i)) / G;
        prefetch(&w[lo..], est * l as u64);
        while need > 0 {
            let x = !get64(hw, p);
            let z = x.count_ones() as u64;
            if z >= need {
                let q = select1(x, (need - 1) as u32) as u64;
                i += q + 1 - need;
                p += q + 1;
                break;
            }
            i += 64 - z;
            p += 64;
            need -= z;
        }
        // the key's bucket: its keys' low bits, in order
        let want = key & mask(l);
        let lw = &w[lo..];
        loop {
            let run = (!get64(hw, p)).trailing_zeros() as u64;
            for _ in 0..run {
                let v = get64(lw, i * l as u64) & mask(l);
                if v >= want {
                    return v == want;
                }
                i += 1;
            }
            if run < 64 {
                return false;
            }
            p += 64;
        }
    }

    /// Calls `f` with every key, in ascending order
    pub(crate) fn each(&self, mut f: impl FnMut(u64)) {
        let Some(w) = self.w() else { return };
        let Lay { l, hi, lo, .. } = self.lay;
        let lw = &w[lo..];
        let mut i = 0u64;
        for (wi, &word) in w[hi..lo].iter().enumerate() {
            let mut x = word;
            while x != 0 {
                let p = wi as u64 * 64 + x.trailing_zeros() as u64;
                let v = get64(lw, i * l as u64) & mask(l);
                f(((p - i) << l) | v);
                i += 1;
                x &= x - 1;
            }
            if i == self.n {
                break;
            }
        }
    }
}

/// A set being built from its keys in ascending order
pub(crate) struct EfBuild {
    ef: Ef,
    /// Keys pushed, and the next block whose index entry is unset
    i: u64,
    next_j: u64,
    #[cfg(debug_assertions)]
    last: Option<u64>,
}

impl EfBuild {
    /// A set of exactly `n` keys below 2^u, at most MAX_KEYS
    pub(crate) fn new(n: u64, u: u32) -> Result<Self> {
        if n > MAX_KEYS {
            bail!("checker error: a compact set shard of {n} keys, past its most, {MAX_KEYS}");
        }
        let lay = Lay::of(n, u);
        // the build writes every page, so they are faulted in at once rather than one at a time:
        // with a fault a page, a pass on 40 threads ran no faster than on 10
        let map = if n == 0 { None } else { Some(memmap2::MmapOptions::new().len(lay.words * 8).populate().map_anon()?) };
        Ok(Self {
            ef: Ef { map, n, lay },
            i: 0,
            next_j: 0,
            #[cfg(debug_assertions)]
            last: None,
        })
    }

    fn w(&mut self) -> &mut [u64] {
        let words = self.ef.lay.words;
        let m = self.ef.map.as_mut().expect("a set with keys has a mapping");
        // SAFETY: the mapping is page-aligned and `words` words long, borrowed mutably here
        unsafe { std::slice::from_raw_parts_mut(m.as_mut_ptr().cast::<u64>(), words) }
    }

    fn set_blk(w: &mut [u64], j: u64, v: u64) {
        w[(j >> 1) as usize] |= v << ((j & 1) * 32);
    }

    /// Adds `key`, below 2^u and past every key before it
    #[inline]
    pub(crate) fn push(&mut self, key: u64) {
        #[cfg(debug_assertions)]
        {
            debug_assert!(self.last.is_none_or(|k| k < key), "keys out of order");
            debug_assert!(self.ef.lay.u == 64 || key >> self.ef.lay.u == 0, "a key past 2^u");
            self.last = Some(key);
        }
        let Lay { l, hi, lo, .. } = self.ef.lay;
        let i = self.i;
        assert!(i < self.ef.n, "more keys than the set was made for");
        let t = key >> l;
        let j = t >> GB;
        let mut next_j = self.next_j;
        let w = self.w();
        // every block up to the key's starts with it
        while next_j <= j {
            Self::set_blk(w, next_j, i);
            next_j += 1;
        }
        let p = i + t;
        w[hi + (p >> 6) as usize] |= 1 << (p & 63);
        if l > 0 {
            let v = key & mask(l);
            let q = i * l as u64;
            let k = lo + (q >> 6) as usize;
            let s = (q & 63) as u32;
            w[k] |= v << s;
            if s + l > 64 {
                w[k + 1] |= v >> (64 - s);
            }
        }
        self.next_j = next_j;
        self.i += 1;
    }

    pub(crate) fn finish(mut self) -> Ef {
        assert_eq!(self.i, self.ef.n, "fewer keys than the set was made for");
        if self.ef.n > 0 {
            let (n, nblk) = (self.ef.n, self.ef.lay.nblk);
            let mut j = self.next_j;
            let w = self.w();
            while j <= nblk {
                Self::set_blk(w, j, n);
                j += 1;
            }
        }
        self.ef
    }
}

/// The set of `old`'s keys and `add`'s, sorted, distinct and none in `old`
#[cfg(test)]
pub(crate) fn merged(old: &Ef, add: &[u64], u: u32) -> Result<Ef> {
    Ok(merge_into(EfBuild::new(old.len() + add.len() as u64, u)?, old, add))
}

/// `merged` into `b`, made for `old.len() + add.len()` keys
pub(crate) fn merge_into(mut b: EfBuild, old: &Ef, add: &[u64]) -> Ef {
    let mut it = add.iter().copied().peekable();
    old.each(|k| {
        while let Some(a) = it.next_if(|&a| a < k) {
            b.push(a);
        }
        b.push(k);
    });
    for a in it {
        b.push(a);
    }
    b.finish()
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

    fn build(keys: &[u64], u: u32) -> Ef {
        let mut b = EfBuild::new(keys.len() as u64, u).unwrap();
        for &k in keys {
            b.push(k);
        }
        b.finish()
    }

    #[test]
    fn select_finds_every_set_bit() {
        for x in [1u64, 0x8000_0000_0000_0000, u64::MAX, 0xf0f0_0000_0f0f_0001, mix(7), mix(8) & mix(9)] {
            let mut k = 0;
            for b in 0..64 {
                if x >> b & 1 == 1 {
                    assert_eq!(select1(x, k), b, "{x:#x} {k}");
                    k += 1;
                }
            }
        }
    }

    #[test]
    fn a_set_finds_its_keys_and_no_others_at_every_size() {
        for u in [53u32, 40, 20, 12] {
            for n in [0u64, 1, 2, 3, 5, 100, 127, 128, 129, 1000, 4096, 50_000] {
                if n > 1 << u {
                    continue;
                }
                let mut keys: Vec<u64> = (0..n * 2).map(|i| mix(i ^ (u as u64) << 40) & mask(u)).collect();
                keys.sort_unstable();
                keys.dedup();
                keys.truncate(n as usize);
                let ef = build(&keys, u);
                assert_eq!(ef.len(), keys.len() as u64);
                for &k in &keys {
                    assert!(ef.has(k), "u {u} n {n}: lost {k:#x}");
                }
                let mut listed = Vec::new();
                ef.each(|k| listed.push(k));
                assert_eq!(listed, keys, "u {u} n {n}");
                let held: std::collections::HashSet<u64> = keys.iter().copied().collect();
                for i in 0..2000 {
                    let k = mix(i | 1 << 50) & mask(u);
                    assert_eq!(ef.has(k), held.contains(&k), "u {u} n {n}: {k:#x}");
                }
                // keys a step away from held ones share their buckets
                for &k in keys.iter().take(500) {
                    for d in [1u64, 2, 1 << 5] {
                        let k2 = k ^ d;
                        if k2 < 1 << u {
                            assert_eq!(ef.has(k2), held.contains(&k2));
                        }
                    }
                }
                if n > 0 {
                    assert!(ef.bytes() <= Ef::bytes_for(n, u) && ef.bytes() >= 4096);
                }
            }
        }
    }

    #[test]
    fn crowded_buckets_and_the_ends_of_the_range() {
        let u = 53;
        // many keys in one bucket, runs of ones across words, and keys at 0 and 2^u - 1
        let mut keys: Vec<u64> = (0..300u64).collect();
        keys.extend((0..300u64).map(|i| (1u64 << 40) + i * 3));
        keys.extend((0..200u64).map(|i| mask(u) - i));
        keys.sort_unstable();
        keys.dedup();
        let ef = build(&keys, u);
        for &k in &keys {
            assert!(ef.has(k));
        }
        assert!(!ef.has(300) && !ef.has((1 << 40) + 1) && !ef.has(mask(u) - 200));
        let mut listed = Vec::new();
        ef.each(|k| listed.push(k));
        assert_eq!(listed, keys);
    }

    #[test]
    fn a_merge_keeps_both_sets_keys_in_order() {
        let u = 53;
        let mut a: Vec<u64> = (0..30_000u64).map(|i| mix(i) & mask(u)).collect();
        let mut b: Vec<u64> = (30_000..50_000u64).map(|i| mix(i) & mask(u)).collect();
        a.sort_unstable();
        b.sort_unstable();
        let ef = merged(&build(&a, u), &b, u).unwrap();
        let mut all: Vec<u64> = a.iter().chain(&b).copied().collect();
        all.sort_unstable();
        let mut listed = Vec::new();
        ef.each(|k| listed.push(k));
        assert_eq!(listed, all);
        assert!(all.iter().all(|&k| ef.has(k)));
        // into nothing, and nothing into a set
        let e = merged(&Ef::empty(u), &b, u).unwrap();
        assert!(b.iter().all(|&k| e.has(k)) && e.len() == b.len() as u64);
        let same = merged(&e, &[], u).unwrap();
        assert_eq!(same.len(), e.len());
    }

    /// Bytes a key at the sizes a search's shards reach
    #[test]
    fn a_key_takes_about_log2_of_the_gap_and_two_and_a_half_bits() {
        let u = 53;
        for n in [1u64 << 14, 3 << 14, 1 << 18, 5 << 18] {
            let bits = Ef::bytes_for(n, u) as f64 * 8.0 / n as f64;
            let floor = (2f64.powi(u as i32) / n as f64).log2();
            assert!(bits >= floor + 1.4 && bits <= floor + 3.2, "n {n}: {bits:.2} bits a key, floor {floor:.2}");
        }
    }
}
