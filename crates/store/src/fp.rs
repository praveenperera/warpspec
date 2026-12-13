//! The keys a visited set holds: the 64-bit fingerprint every search keys on by default, and
//! the 128-bit fingerprint `--fp128` keys on, the 64-bit one beside a second, independent
//! 64-bit hash of the same words
//!
//! A search never mixes the two: every set that tells states apart by fingerprint in one run
//! (the visited set, a counterexample's search, the liveness graph) keys on the same [`FpKey`],
//! so a 64-bit collision that a 128-bit run keeps apart is kept apart everywhere in that run

use core::fmt;
use core::hash::Hash;

/// A state fingerprint as a visited set keys on it. Never all zeros, which marks an empty slot
pub trait FpKey: Default + Copy + Eq + Ord + Hash + Send + Sync + fmt::Debug + 'static {
    /// Bits in the key: 64 or 128
    const BITS: u32;
    /// 64-bit words the key takes
    const WORDS: usize;
    /// Bytes per key in a run
    const BYTES: u64 = Self::WORDS as u64 * 8;
    /// Leading word in sort order, used for routing and radix sorting
    fn leading(self) -> u64 {
        self.lo()
    }
    /// The empty slot, a value no fingerprint takes
    const EMPTY: Self;
    /// The 64-bit fingerprint, whose top 32 bits place the key in a table (`slot_of`)
    fn lo(self) -> u64;
    /// Writes the key's words, low word first
    fn put(self, out: &mut [u64]);
    /// The key whose words, low first, are `w`
    fn get(w: &[u64]) -> Self;
}

impl FpKey for u64 {
    const BITS: u32 = 64;
    const WORDS: usize = 1;
    const EMPTY: Self = 0;

    #[inline(always)]
    fn lo(self) -> u64 {
        self
    }

    #[inline(always)]
    fn put(self, out: &mut [u64]) {
        out[0] = self;
    }

    #[inline(always)]
    fn get(w: &[u64]) -> Self {
        w[0]
    }
}

/// A 128-bit fingerprint: the model's 64-bit `fingerprint` (`lo`, never 0) and its
/// `fingerprint_hi` (`hi`, never 0), two hashes of the same words with unrelated seeds and
/// mixers. Ordered by `lo` first, so a sorted run of them is sorted by `lo` too
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(C)]
pub struct Fp128 {
    pub lo: u64,
    pub hi: u64,
}

impl fmt::Debug for Fp128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:016x}{:016x}", self.hi, self.lo)
    }
}

impl FpKey for Fp128 {
    const BITS: u32 = 128;
    const WORDS: usize = 2;
    const EMPTY: Self = Fp128 { lo: 0, hi: 0 };

    #[inline(always)]
    fn lo(self) -> u64 {
        self.lo
    }

    #[inline(always)]
    fn put(self, out: &mut [u64]) {
        out[0] = self.lo;
        out[1] = self.hi;
    }

    #[inline(always)]
    fn get(w: &[u64]) -> Self {
        Fp128 { lo: w[0], hi: w[1] }
    }
}

impl FpKey for u128 {
    const BITS: u32 = 128;
    const WORDS: usize = 2;
    const EMPTY: Self = 0;

    fn lo(self) -> u64 {
        self as u64
    }
    fn leading(self) -> u64 {
        (self >> 64) as u64
    }
    fn put(self, out: &mut [u64]) {
        out[0] = self.lo();
        out[1] = self.leading();
    }
    fn get(w: &[u64]) -> Self {
        u128::from(w[0]) | (u128::from(w[1]) << 64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_round_trip_through_their_words() {
        let k = Fp128 { lo: 0x0123_4567_89ab_cdef, hi: 0xfedc_ba98_7654_3210 };
        let mut w = [0u64; 2];
        k.put(&mut w);
        assert_eq!(w, [0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210]);
        assert_eq!(Fp128::get(&w), k);
        let mut one = [0u64; 1];
        7u64.put(&mut one);
        assert_eq!(u64::get(&one), 7);
    }

    #[test]
    fn wide_keys_sort_by_their_low_word_first() {
        let mut v = [Fp128 { lo: 2, hi: 1 }, Fp128 { lo: 1, hi: 9 }, Fp128 { lo: 1, hi: 3 }];
        v.sort();
        assert_eq!(v, [Fp128 { lo: 1, hi: 3 }, Fp128 { lo: 1, hi: 9 }, Fp128 { lo: 2, hi: 1 }]);
    }
}
