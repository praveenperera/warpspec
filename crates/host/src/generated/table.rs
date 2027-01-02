//! The concurrent fingerprint tables a search keys its states in: [`FpTable`] exact, [`CSet`]
//! compact

use super::*;

/// Optional custom slot-hash callback for [`FpTable`]; `None` uses the standard shift-multiply
/// hash `((fp >> 32) * cap) >> 32`
pub(crate) type SlotHash = Option<fn(u64, u64) -> u64>;

/// The [`SlotHash`] for `P`
#[inline(always)]
pub(crate) fn slot_hash<P: Spec>() -> SlotHash {
    (!P::STANDARD_SLOT_HASH).then_some(P::slot_of)
}

/// Fingerprint keys in slots, each found by probing from the slot its low word gives: the CPU
/// twin of the kernel's set, with one 64-bit word a slot for the 64-bit fingerprint and two
/// (`lo`, `hi`) for a 128-bit one
///
/// A 128-bit insert claims a slot by a compare-and-swap of its `lo` word from 0, then publishes
/// `hi`. Neither word of a key is ever 0, so a claimed slot whose `hi` still reads 0 is one
/// another insert is about to publish: an insert that meets its own `lo` there waits for `hi`,
/// and only then knows whether the slot holds its key or one that shares its `lo`, past which it
/// probes on. Every insert of one key walks the same slots in the same order, so one claims a
/// slot for it and the others find it there. Reads with no insert running beside them see every
/// key whole
pub(crate) struct FpTable<K: FpKey> {
    words: Box<[AtomicU64]>,
    slot_hash: SlotHash,
    _key: std::marker::PhantomData<K>,
}

/// `n` zeroed entries of `words` atomic words, `what` naming them in the error the system's
/// refusal gives, since the in-process runner cannot report an allocation that aborts
pub(crate) fn zeroed_atomics(n: u64, words: u64, what: &str) -> Result<Box<[AtomicU64]>> {
    // a zeroed allocation leaves untouched pages unmapped, so a generous table costs what it holds
    let zeros = crate::fair::zeroed::<u64>(n, words, what)?.into_boxed_slice();
    // SAFETY: AtomicU64 has the size and alignment of u64, and the box owns the slice
    Ok(unsafe { Box::from_raw(Box::into_raw(zeros) as *mut [AtomicU64]) })
}

/// What [`FpTable::insert`] did with a key
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Inserted {
    /// The table held it already, in this slot
    Present(usize),
    /// It went into this slot
    Added(usize),
    /// Every slot holds another key
    Full,
}

impl<K: FpKey> FpTable<K> {
    pub(crate) fn new(cap: u64, slot_hash: SlotHash) -> Result<Self> {
        const { assert!(K::WORDS == 1 || K::WORDS == 2, "a slot holds a key of one or two words") };
        Ok(Self {
            words: zeroed_atomics(cap, K::WORDS as u64, "the fingerprint table")?,
            slot_hash,
            _key: std::marker::PhantomData,
        })
    }

    #[inline(always)]
    pub(crate) fn slot_hash(&self) -> SlotHash {
        self.slot_hash
    }

    #[inline(always)]
    fn slot_of(&self, fp: u64, cap: u64) -> u64 {
        match self.slot_hash {
            None => ((fp >> 32) * cap) >> 32,
            Some(f) => f(fp, cap),
        }
    }

    /// Bytes one slot takes
    pub(crate) const SLOT_BYTES: u64 = 8 * K::WORDS as u64;

    /// Slots it has
    #[inline(always)]
    pub(crate) fn cap(&self) -> u64 {
        (self.words.len() / K::WORDS) as u64
    }

    /// The key in slot `i`, None for an empty one; no insert may run concurrently
    #[inline(always)]
    pub(crate) fn key_at(&self, i: usize) -> Option<K> {
        let at = i * K::WORDS;
        let mut w = [0u64; 2];
        for (k, x) in w[..K::WORDS].iter_mut().enumerate() {
            *x = self.words[at + k].load(Ordering::Relaxed);
        }
        (w[0] != 0).then(|| K::get(&w))
    }

    /// Empties slot `i`; no insert may run concurrently on that slot
    pub(crate) fn clear(&self, i: usize) {
        for w in &self.words[i * K::WORDS..(i + 1) * K::WORDS] {
            w.store(0, Ordering::Relaxed);
        }
    }

    /// Puts `fp` in the table, unless it is there
    #[inline(always)]
    pub(crate) fn insert(&self, fp: K) -> Inserted {
        self.insert_waiting(fp, back_off)
    }

    /// [`Self::insert`], calling `wait` each time it reads a claimed slot, at the word given,
    /// whose key is not yet published
    #[inline(always)]
    fn insert_waiting(&self, fp: K, mut wait: impl FnMut(usize, u32)) -> Inserted {
        let words = &self.words;
        let cap = self.cap();
        let lo = fp.lo();
        let mut i = self.slot_of(lo, cap);
        for _ in 0..cap {
            let at = i as usize * K::WORDS;
            let slot = &words[at];
            let mut cur = slot.load(Ordering::Relaxed);
            if cur == 0 {
                match slot.compare_exchange(0, lo, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => {
                        Self::publish(words, at, fp);
                        return Inserted::Added(i as usize);
                    }
                    Err(actual) => cur = actual,
                }
            }
            if cur == lo && Self::rest_is(words, at, fp, &mut wait) {
                return Inserted::Present(i as usize);
            }

            i += 1;
            if i == cap {
                i = 0;
            }
        }

        Inserted::Full
    }

    /// Writes the words of `fp` past its `lo` into the slot at word `at`, whose `lo` this
    /// insert has just claimed
    #[inline(always)]
    fn publish(words: &[AtomicU64], at: usize, fp: K) {
        if K::WORDS > 1 {
            let mut w = [0u64; 2];
            fp.put(&mut w);
            words[at + 1].store(w[1], Ordering::Release);
        }
    }

    /// Whether the slot at word `at`, whose `lo` is `fp`'s, holds `fp`, waiting for an insert
    /// that claimed it to publish the rest of its key
    #[inline(always)]
    fn rest_is(words: &[AtomicU64], at: usize, fp: K, wait: &mut impl FnMut(usize, u32)) -> bool {
        if K::WORDS == 1 {
            return true;
        }
        let mut w = [0u64; 2];
        fp.put(&mut w);
        let mut spins = 0u32;
        loop {
            match words[at + 1].load(Ordering::Acquire) {
                // claimed, not yet published: the insert that claimed it stores hi next
                0 => {
                    spins = spins.saturating_add(1);
                    wait(at, spins);
                }
                hi => return hi == w[1],
            }
        }
    }

    /// The slot a probe for `fp` starts at
    #[inline(always)]
    pub(crate) fn first_slot(&self, fp: K) -> usize {
        self.slot_of(fp.lo(), self.cap()) as usize
    }

    /// The word a probe for `fp` starts at
    #[inline(always)]
    pub(crate) fn first_word(&self, fp: K) -> Option<&AtomicU64> {
        self.words.get(self.first_slot(fp) * K::WORDS)
    }

    /// The slot that holds `fp`; no insert may run concurrently
    #[inline(always)]
    pub(crate) fn find_slot(&self, fp: K) -> Option<usize> {
        let words = &self.words;
        let cap = self.cap();
        let lo = fp.lo();
        let mut i = self.slot_of(lo, cap);
        for _ in 0..cap {
            let at = i as usize * K::WORDS;
            match words[at].load(Ordering::Relaxed) {
                0 => return None,
                cur if cur == lo && Self::rest_is(words, at, fp, &mut back_off) => return Some(i as usize),
                _ => {}
            }
            i += 1;
            if i == cap {
                i = 0;
            }
        }
        None
    }
}

/// Waits for the insert publishing the slot at a word, `spins` reads in
#[inline(always)]
fn back_off(_: usize, spins: u32) {
    if spins < 64 {
        std::hint::spin_loop();
    } else {
        std::thread::yield_now();
    }
}

/// The compact visited set (store/src/cset.rs) in host memory
pub(crate) struct CSet {
    pub(crate) g: cset::Geo,
    pub(crate) w: Box<[AtomicU64]>,
}

// the drivers call these once a state from a runner, another crate, so they carry #[inline]
impl CSet {
    pub(crate) fn from_buckets(count: crate::BucketCount) -> Result<Self> {
        let nb = count.get();
        let w = zeroed_atomics(nb, cset::WORDS as u64, "the --compact set")?;
        Ok(Self { g: cset::Geo::new(nb), w })
    }

    #[inline]
    pub(crate) fn word(&self, j: u64, k: usize) -> &AtomicU64 {
        &self.w[j as usize * cset::WORDS + k]
    }

    /// Whether the set holds `fp`; no insert may run concurrently
    #[inline]
    pub(crate) fn has(&self, fp: u64) -> bool {
        self.g.has(|j| std::array::from_fn(|k| self.word(j, k).load(Ordering::Relaxed)), fp)
    }

    /// Adds `fp`, absent and distinct from every concurrent insert; false when full
    #[inline]
    pub(crate) fn add(&self, fp: u64) -> bool {
        self.g.add(
            |j| cset::count(self.word(j, 7).load(Ordering::Relaxed)),
            |j| {
                let a = self.word(j, 7);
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
                self.word(j, k).fetch_or(bits, Ordering::Relaxed);
            },
            fp,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const KEY: Fp128 = Fp128 { lo: 7, hi: 11 };

    /// A table whose first slot `KEY` has claimed without publishing the rest of itself
    fn claimed() -> FpTable<Fp128> {
        let table = FpTable::new(2, None).unwrap();
        assert_eq!(table.words[0].compare_exchange(0, KEY.lo, Ordering::Relaxed, Ordering::Relaxed), Ok(0));
        table
    }

    #[test]
    fn an_insert_that_meets_a_claimed_slot_waits_for_its_publisher() {
        let collision = Fp128 { hi: 12, ..KEY };
        for (contender, met, second) in [
            (KEY, Inserted::Present(0), Inserted::Added(1)),
            (collision, Inserted::Added(1), Inserted::Present(1)),
        ] {
            let table = claimed();
            let mut waits = Vec::new();
            // the stalled publisher runs at the contender's first read of the unpublished word
            let outcome = table.insert_waiting(contender, |at, spins| {
                waits.push((at, spins));
                FpTable::publish(&table.words, at, KEY);
            });
            assert_eq!((outcome, waits), (met, vec![(0, 1)]));
            assert_eq!(table.insert(KEY), Inserted::Present(0));
            assert_eq!(table.insert(collision), second);
            assert_eq!(table.insert(Fp128 { hi: 13, ..KEY }), Inserted::Full);
            assert_eq!([table.key_at(0), table.key_at(1)], [Some(KEY), Some(collision)]);
        }
    }

    /// The fault the wait prevents: an insert that reads the unpublished word as another key's
    /// claims a second slot for its own
    #[test]
    fn skipping_an_unpublished_high_word_duplicates_the_key() {
        let table = claimed();
        let words = &table.words;
        assert_eq!((words[0].load(Ordering::Relaxed), words[1].load(Ordering::Relaxed)), (KEY.lo, 0));
        assert_eq!(words[2].compare_exchange(0, KEY.lo, Ordering::Relaxed, Ordering::Relaxed), Ok(0));
        FpTable::publish(words, 2, KEY);
        FpTable::publish(words, 0, KEY);
        assert_eq!([table.key_at(0), table.key_at(1)], [Some(KEY); 2]);
        assert_eq!(table.insert(Fp128 { hi: 12, ..KEY }), Inserted::Full);
    }
}
