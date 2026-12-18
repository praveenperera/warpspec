//! The dense visited set: one bit per possible state, for a model whose state packs into one
//! word that is its own key
//!
//! The generator writes `DENSE_KEY_BITS` for a model whose state is one packed word of that
//! many used bits, hashed with no VIEW or SYMMETRY in between and holding no interned handle or
//! sparse set. Such a model's fingerprint is `fmix(FP_SEED ^ word)`, a bijection on words, so a
//! fingerprint table and a bitmap indexed by the word itself hold exactly the same states: the
//! bitmap is the table without hashing, probing, growth or a reserved empty key. Word 0 is a
//! state like any other.
//!
//! [`DenseKey`] is the only way to name a bitmap's size, and it refuses widths past
//! [`MAX_BITS`], so no search allocates more than [`DenseKey::MAX_BYTES`] for one. Every
//! search keeps the bitmap only where it needs no per-key data and never grows or spills the
//! set, and checks each key against the bitmap's range, so a key past it stops the search as
//! a full table does instead of aliasing another state

use std::sync::atomic::{AtomicU64, Ordering};

/// Most used bits a dense key may have: 2^28 keys, a 32 MiB bitmap
pub const MAX_BITS: u32 = 28;

/// The seed the generated fingerprint of a one-word state mixes in: `fmix(FP_SEED ^ word)`
/// (`crates/gen/src/direct_lir/hashes.rs`)
pub const FP_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

const MIX_1: u64 = 0xbf58_476d_1ce4_e5b9;
const MIX_2: u64 = 0x94d0_49bb_1331_11eb;

/// The multiplicative inverse of the odd `c` modulo 2^64, by Newton's iteration: each step
/// doubles the bits that are right, from the 3 an odd number's own inverse starts with
const fn inverse(c: u64) -> u64 {
    let mut x = c;
    let mut i = 0;
    while i < 5 {
        x = x.wrapping_mul(2u64.wrapping_sub(c.wrapping_mul(x)));
        i += 1;
    }
    x
}

const UNMIX_1: u64 = inverse(MIX_1);
const UNMIX_2: u64 = inverse(MIX_2);

/// SplitMix64's finalizer, the `fmix` the generated fingerprints use
pub const fn fmix(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(MIX_1);
    x ^= x >> 27;
    x = x.wrapping_mul(MIX_2);
    x ^ (x >> 31)
}

/// The inverse of [`fmix`]
pub const fn unmix(mut x: u64) -> u64 {
    x ^= (x >> 31) ^ (x >> 62);
    x = x.wrapping_mul(UNMIX_2);
    x ^= (x >> 27) ^ (x >> 54);
    x = x.wrapping_mul(UNMIX_1);
    x ^ (x >> 30) ^ (x >> 60)
}

/// The width of a dense key: a model's one packed word, of `bits` used bits, at most
/// [`MAX_BITS`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DenseKey {
    bits: u32,
}

impl DenseKey {
    /// Most bytes a dense bitmap takes
    pub const MAX_BYTES: u64 = 1 << (MAX_BITS - 3);

    /// The key of a model's `DENSE_KEY_BITS`, or None when it names none (0) or one past
    /// [`MAX_BITS`], whose bitmap would cost more than a table of the states it reaches
    pub const fn new(bits: u32) -> Option<Self> {
        if bits == 0 || bits > MAX_BITS {
            None
        } else {
            Some(Self { bits })
        }
    }

    /// Used bits of the word
    pub const fn bits(self) -> u32 {
        self.bits
    }

    /// Keys the bitmap holds: every word of `bits` bits
    pub const fn keys(self) -> u64 {
        1 << self.bits
    }

    /// u64 words of the bitmap
    pub const fn words(self) -> u64 {
        self.keys().div_ceil(64)
    }

    /// Bytes of the bitmap
    pub const fn bytes(self) -> u64 {
        self.words() * 8
    }

    /// Whether `key` is a word of `bits` bits
    #[inline(always)]
    pub const fn holds(self, key: u64) -> bool {
        key >> self.bits == 0
    }

    /// The generated fingerprint of the word `key`, which [`DenseKey::of_fingerprint`] inverts
    #[inline(always)]
    pub const fn fingerprint(key: u64) -> u64 {
        fmix(FP_SEED ^ key)
    }

    /// The word whose generated fingerprint is `fp`
    #[inline(always)]
    pub const fn of_fingerprint(fp: u64) -> u64 {
        unmix(fp) ^ FP_SEED
    }

    /// Whether `fp` is the generated fingerprint of the word `key` of this width, as every
    /// state of a model with this key must be: a search checks Init's states with it before
    /// it trusts the bitmap
    pub const fn fingerprints(self, key: u64, fp: u64) -> bool {
        self.holds(key) && Self::of_fingerprint(fp) == key
    }
}

/// What [`AtomicBitmap::insert`] did
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Insert {
    /// The key was there already
    Present,
    /// This call set the key's bit
    Added,
    /// The key lies past the bitmap, which only a word wider than the model's `DENSE_KEY_BITS`
    /// reaches: the search stops as on a full table
    Outside,
}

/// A bitmap of one bit per key of a [`DenseKey`], set with `fetch_or` from any number of
/// threads at once
pub struct AtomicBitmap {
    words: Box<[AtomicU64]>,
    key: DenseKey,
}

impl AtomicBitmap {
    /// An empty bitmap for `key`; zeroed pages stay unmapped until a key lands in them
    pub fn new(key: DenseKey) -> Self {
        let n = usize::try_from(key.words()).expect("DenseKey caps the bitmap at 32 MiB");
        let zeros = vec![0u64; n].into_boxed_slice();
        // SAFETY: AtomicU64 has the size and alignment of u64, and the box owns the slice
        let words = unsafe { Box::from_raw(Box::into_raw(zeros) as *mut [AtomicU64]) };
        Self { words, key }
    }

    /// The width of its keys
    pub fn key(&self) -> DenseKey {
        self.key
    }

    /// Sets `key`'s bit; exactly one of the threads inserting a key at once sees [`Insert::Added`]
    #[inline(always)]
    pub fn insert(&self, key: u64) -> Insert {
        if !self.key.holds(key) {
            return Insert::Outside;
        }
        let mask = 1u64 << (key & 63);
        let old = self.words[(key >> 6) as usize].fetch_or(mask, Ordering::Relaxed);
        if old & mask == 0 {
            Insert::Added
        } else {
            Insert::Present
        }
    }

    /// Whether `key`'s bit is set; a key past the bitmap is not there
    #[inline(always)]
    pub fn contains(&self, key: u64) -> bool {
        self.key.holds(key) && self.words[(key >> 6) as usize].load(Ordering::Relaxed) & (1u64 << (key & 63)) != 0
    }

    /// The bitmap's words, key `k` at bit `k % 64` of word `k / 64`
    pub fn words(&self) -> &[AtomicU64] {
        &self.words
    }

    /// Keys set, counted bit by bit; no insert may run concurrently
    pub fn len(&self) -> u64 {
        self.words.iter().map(|w| u64::from(w.load(Ordering::Relaxed).count_ones())).sum()
    }

    /// Whether no key is set; no insert may run concurrently
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|w| w.load(Ordering::Relaxed) == 0)
    }

    /// The bitmap's bytes
    pub fn bytes(&self) -> u64 {
        self.key.bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unmix_inverts_fmix_and_recovers_the_word_from_its_fingerprint() {
        for x in [0, 1, 2, 63, 64, 0xdead_beef, u64::MAX, FP_SEED, 1 << 63] {
            assert_eq!(unmix(fmix(x)), x);
            assert_eq!(fmix(unmix(x)), x);
        }
        // the generated fingerprint of word 5, matching direct_lir/hashes.rs
        let fp = fmix(FP_SEED ^ 5);
        assert_eq!(DenseKey::fingerprint(5), fp);
        assert_eq!(DenseKey::of_fingerprint(fp), 5);
        let k = DenseKey::new(3).unwrap();
        assert!(k.fingerprints(5, fp));
        assert!(!k.fingerprints(5, fp ^ 1));
        assert!(!DenseKey::new(2).unwrap().fingerprints(5, fp));
    }

    #[test]
    fn widths_past_the_limit_or_zero_have_no_key() {
        assert_eq!(DenseKey::new(0), None);
        assert_eq!(DenseKey::new(MAX_BITS + 1), None);
        let k = DenseKey::new(MAX_BITS).unwrap();
        assert_eq!(k.bytes(), DenseKey::MAX_BYTES);
        assert_eq!(k.bytes(), 32 << 20);
        // a width under one word still takes a whole word
        assert_eq!(DenseKey::new(1).unwrap().words(), 1);
        assert_eq!(DenseKey::new(7).unwrap().words(), 2);
    }

    #[test]
    fn insert_sets_each_key_once_zero_included_and_refuses_keys_past_the_width() {
        let b = AtomicBitmap::new(DenseKey::new(7).unwrap());
        assert!(b.is_empty());
        assert_eq!(b.insert(0), Insert::Added);
        assert_eq!(b.insert(0), Insert::Present);
        assert_eq!(b.insert(127), Insert::Added);
        assert_eq!(b.insert(64), Insert::Added);
        assert_eq!(b.insert(63), Insert::Added);
        assert_eq!(b.insert(127), Insert::Present);
        assert_eq!(b.insert(128), Insert::Outside);
        assert_eq!(b.insert(u64::MAX), Insert::Outside);
        assert!(b.contains(0) && b.contains(63) && b.contains(64) && b.contains(127));
        assert!(!b.contains(1) && !b.contains(128));
        assert_eq!(b.len(), 4);
    }

    #[test]
    fn racing_threads_add_each_key_exactly_once() {
        let b = AtomicBitmap::new(DenseKey::new(16).unwrap());
        let added: u64 = std::thread::scope(|s| {
            let hs: Vec<_> = (0..8)
                .map(|t| {
                    let b = &b;
                    s.spawn(move || (0..1u64 << 16).map(|k| (k * 7 + t) & 0xffff).filter(|&k| b.insert(k) == Insert::Added).count() as u64)
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).sum()
        });
        assert_eq!(added, 1 << 16);
        assert_eq!(b.len(), 1 << 16);
    }
}
