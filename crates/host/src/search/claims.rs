//! Which of the successors met at once came first
//!
//! TLC's one worker finds states by parent, then by place among that parent's successors.
//! Workers meet the same state in any order, so each claims it at its place in that order and
//! the lowest place wins, whoever got there first

use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::Result;

use crate::generated::{Fp128, zeroed_atomics};

/// Bits of a place that count the kept successors of its row
const KEPT_BITS: u32 = 40;
/// Rows a span may hold
pub(crate) const MAX_ROWS: usize = 1 << (64 - KEPT_BITS);
/// Slots a claim looks at before it reports the table full
const PROBES: u32 = 128;

/// Asks for the cache line of `word`, to write it soon. It changes no answer
#[inline(always)]
pub(crate) fn fetch(word: &AtomicU64) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch of any address has no effect but on the caches, and this one is valid
    unsafe {
        use std::arch::x86_64::{_MM_HINT_ET0, _mm_prefetch};
        _mm_prefetch::<_MM_HINT_ET0>(std::ptr::from_ref(word).cast());
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = word;
}

/// A successor's place in a span: its row, then its ordinal among the row's kept successors,
/// repeats included
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Pos(u64);

impl Pos {
    /// None past what a place can hold, which makes the row suspect rather than wrap
    #[inline(always)]
    pub(crate) fn new(row: u32, kept: u64) -> Option<Self> {
        // the last place stays free, as `SpanClaims` keeps places inverted with 0 for none
        (u64::from(row) < MAX_ROWS as u64 && kept < (1 << KEPT_BITS) - 1).then_some(Self(u64::from(row) << KEPT_BITS | kept))
    }

    #[inline(always)]
    pub(crate) fn row(self) -> u32 {
        (self.0 >> KEPT_BITS) as u32
    }

    #[inline(always)]
    pub(crate) fn kept(self) -> u64 {
        self.0 & ((1 << KEPT_BITS) - 1)
    }
}

/// A key's place in the claims table
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Slot(u32);

/// What claiming a key at a place did
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Claim {
    /// No claim so far has a lower place
    First(Slot),
    /// A claim at a lower place holds the key
    Seen(Slot),
    /// The table has no room for the key
    Full,
}

/// Words of a slot: a key and its first place side by side, so a claim touches one cache line
const NARROW: usize = 2;
/// A 128-bit key takes a line's quarter, its last word unused
const WIDE: usize = 4;

/// First place of each key met in one span
pub(crate) struct SpanClaims {
    /// Each slot's low key word, 0 for none, its high word where keys are wide, and the lowest
    /// place that claimed it with its bits inverted, 0 for none
    words: Box<[AtomicU64]>,
    slots: u32,
    wide: bool,
}

impl SpanClaims {
    /// An empty table of `slots` slots, for 128-bit keys when `wide`
    pub(crate) fn new(slots: u32, wide: bool) -> Result<Self> {
        let words = zeroed_atomics(u64::from(slots), (if wide { WIDE } else { NARROW }) as u64, "the table of a span's claims")?;
        Ok(Self { words, slots, wide })
    }

    /// Number of slots in this claims table
    pub(crate) fn slots(&self) -> u32 {
        self.slots
    }

    #[inline(always)]
    fn start(&self, key: Fp128) -> u32 {
        (((key.lo >> 32) * u64::from(self.slots)) >> 32) as u32
    }

    /// Where the words of `slot` begin, which hold its key first
    #[inline(always)]
    fn at(&self, slot: u32) -> usize {
        slot as usize * if self.wide { WIDE } else { NARROW }
    }

    /// Fetches the line a claim of `key` starts at, which another worker may hold
    #[inline(always)]
    pub(crate) fn expect(&self, key: Fp128) {
        fetch(&self.words[self.at(self.start(key))]);
    }

    /// Fetches a claimed slot
    #[inline(always)]
    pub(crate) fn expect_slot(&self, slot: Slot) {
        fetch(&self.words[self.at(slot.0)]);
    }

    #[inline(always)]
    pub(crate) fn claim(&self, key: Fp128, at: Pos) -> Claim {
        let mut slot = self.start(key);
        for _ in 0..PROBES.min(self.slots) {
            if self.holds(slot, key) {
                let first = self.first(slot);
                let inverted = !at.0;
                // most repeats come later, and a load leaves the line shared
                return if first.load(Ordering::Relaxed) >= inverted || first.fetch_max(inverted, Ordering::Relaxed) >= inverted {
                    Claim::Seen(Slot(slot))
                } else {
                    Claim::First(Slot(slot))
                };
            }
            slot = if slot + 1 == self.slots { 0 } else { slot + 1 };
        }
        Claim::Full
    }

    /// Whether `slot` holds `key`, which an empty one takes
    #[inline(always)]
    fn holds(&self, slot: u32, key: Fp128) -> bool {
        let at = self.at(slot);
        let low = &self.words[at];
        let mut held = low.load(Ordering::Relaxed);
        if held == 0 {
            match low.compare_exchange(0, key.lo, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => {
                    if self.wide {
                        self.words[at + 1].store(key.hi, Ordering::Release);
                    }
                    return true;
                }
                Err(other) => held = other,
            }
        }
        if held != key.lo || !self.wide {
            return held == key.lo;
        }
        // a high word is never 0, so 0 is one its worker is about to store
        loop {
            match self.words[at + 1].load(Ordering::Acquire) {
                0 => std::hint::spin_loop(),
                high => return high == key.hi,
            }
        }
    }

    #[inline(always)]
    fn first(&self, slot: u32) -> &AtomicU64 {
        &self.words[self.at(slot) + if self.wide { 2 } else { 1 }]
    }

    /// The lowest place that claimed the key in `slot`, None once the slot is cleared. No claim
    /// may run at the same time
    #[inline(always)]
    pub(crate) fn winner(&self, slot: Slot) -> Option<Pos> {
        let inverted = self.first(slot.0).load(Ordering::Relaxed);
        (inverted != 0).then_some(Pos(!inverted))
    }

    /// Notes that the key in `slot` became discovery `id`, in place of who claimed it
    pub(crate) fn number(&self, slot: Slot, id: u64) {
        self.first(slot.0).store(id + 1, Ordering::Relaxed);
    }

    /// The discovery [noted](Self::number) for the key in `slot`
    pub(crate) fn numbered(&self, slot: Slot) -> Option<u32> {
        self.first(slot.0).load(Ordering::Relaxed).checked_sub(1).and_then(|id| u32::try_from(id).ok())
    }

    /// Empties `slot`. No claim may run until every slot is empty
    #[inline(always)]
    pub(crate) fn clear(&self, slot: Slot) {
        self.first(slot.0).store(0, Ordering::Relaxed);
        let at = self.at(slot.0);
        if self.wide {
            self.words[at + 1].store(0, Ordering::Relaxed);
        }
        self.words[at].store(0, Ordering::Relaxed);
    }
}
