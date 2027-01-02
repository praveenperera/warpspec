//! The keys a run tells states apart by: the 64-bit fingerprint every search keys on by
//! default, and the 128-bit fingerprint `--fp128` keys on, the 64-bit one beside a second,
//! independent 64-bit hash of the same state
//!
//! A run never mixes the two: everything that tells states apart by fingerprint in one run
//! (the visited set, a counterexample's search, the liveness graph, the nodes of a dumped
//! graph) keys on the same [`FpWidth`], so a 64-bit collision that a 128-bit run keeps apart
//! is kept apart everywhere in that run

use core::fmt;
use core::hash::Hash;

/// How many bits of fingerprint one run tells states apart by
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FpWidth {
    /// One 64-bit fingerprint
    #[default]
    Narrow,
    /// Two independent 64-bit fingerprints
    Wide,
}

impl FpWidth {
    /// Bits in a key of this width
    pub const fn bits(self) -> u32 {
        match self {
            Self::Narrow => 64,
            Self::Wide => 128,
        }
    }

    /// 64-bit words a key of this width takes
    pub const fn words(self) -> usize {
        (self.bits() / 64) as usize
    }

    /// The key of this width whose low word is `lo`. Only a wide key asks for `hi`
    #[inline(always)]
    pub fn key(self, lo: u64, hi: impl FnOnce() -> u64) -> StateKey {
        match self {
            Self::Narrow => StateKey::Narrow(lo),
            Self::Wide => StateKey::Wide(Fp128 { lo, hi: hi() }),
        }
    }
}

/// A state's key in a run that chose its [`FpWidth`] as it started
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StateKey {
    Narrow(u64),
    Wide(Fp128),
}

impl StateKey {
    /// The key's words, low word first, with 0 for the high word a narrow key lacks
    #[inline(always)]
    pub const fn padded(self) -> Fp128 {
        match self {
            Self::Narrow(lo) => Fp128 { lo, hi: 0 },
            Self::Wide(key) => key,
        }
    }

    /// The whole key as the signed number a dumped graph names its state by, as TLC writes
    /// its 64-bit fingerprints
    pub fn signed(self) -> i128 {
        match self {
            Self::Narrow(lo) => i128::from(lo as i64),
            Self::Wide(Fp128 { lo, hi }) => ((u128::from(hi) << 64) | u128::from(lo)) as i128,
        }
    }
}

/// A state fingerprint as a visited set keys on it. Never all zeros, which marks an empty slot
pub trait FpKey: Copy + Eq + Ord + Hash + Send + Sync + fmt::Debug + 'static {
    /// Bits in the key: 64 or 128
    const BITS: u32;
    /// 64-bit words the key takes
    const WORDS: usize;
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
    const BITS: u32 = FpWidth::Narrow.bits();
    const WORDS: usize = FpWidth::Narrow.words();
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
    const BITS: u32 = FpWidth::Wide.bits();
    const WORDS: usize = FpWidth::Wide.words();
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_round_trip_through_their_words() {
        let k = Fp128 {
            lo: 0x0123_4567_89ab_cdef,
            hi: 0xfedc_ba98_7654_3210,
        };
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
        let mut v = [
            Fp128 { lo: 2, hi: 1 },
            Fp128 { lo: 1, hi: 9 },
            Fp128 { lo: 1, hi: 3 },
        ];
        v.sort();
        assert_eq!(
            v,
            [
                Fp128 { lo: 1, hi: 3 },
                Fp128 { lo: 1, hi: 9 },
                Fp128 { lo: 2, hi: 1 }
            ]
        );
    }

    #[test]
    fn a_wide_key_keeps_apart_what_shares_a_low_word() {
        let (a, b) = (FpWidth::Wide.key(7, || 1), FpWidth::Wide.key(7, || 2));
        assert_ne!(a, b);
        assert_ne!(a.signed(), b.signed());
        assert_eq!(a.signed(), (1i128 << 64) | 7);
        assert_eq!(FpWidth::Wide.key(u64::MAX, || u64::MAX).signed(), -1);
        assert_eq!(
            FpWidth::Narrow.key(u64::MAX, || unreachable!()).signed(),
            -1
        );
    }
}
