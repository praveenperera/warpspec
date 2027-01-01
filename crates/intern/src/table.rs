//! A sharded, append-only, concurrent intern table
//!
//! Each shard holds its entries in buckets that double in size and never move, and an
//! open-addressed index of atomic slots over them. Resolving an id and looking up content
//! already held are lock-free reads; only inserting takes the shard's mutex, which orders
//! the shard's inserts. An id is `(index << shard_bits) | shard`, where the shard is the
//! top bits of the entry's content hash and the index counts the shard's entries in the
//! order they were inserted
//!
//! A full index is replaced by one twice its size; the old one stays allocated until the
//! table is dropped, so a reader still probing it reads valid memory, and at worst misses
//! an entry and retries under the lock. The retired indexes together are smaller than the
//! live one

use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};

/// The first bucket holds `2^FIRST_BITS` entries and each later one twice the one before
const FIRST_BITS: u32 = 5;

/// Enough buckets for every index a `u32` id can hold
const BUCKETS: usize = (32 - FIRST_BITS + 1) as usize;

/// An entry: its content hash, kept so the index can grow without rehashing content, and
/// the value
pub(crate) struct Entry<T> {
    pub(crate) hash: u64,
    pub(crate) value: T,
}

/// A shard's open-addressed index. Each slot is 0 when empty, or else the entry's index
/// plus one in its low 32 bits under a 32-bit fragment of its hash, which filters probes
/// before the entry is read. A slot is written once, under the shard's lock, after its
/// entry, and is never cleared
struct Slots(Box<[AtomicU64]>);

impl Slots {
    fn new(n: usize) -> *mut Slots {
        Box::into_raw(Box::new(Slots((0..n).map(|_| AtomicU64::new(0)).collect())))
    }
}

/// What an entry holds outside its slot in the table
pub(crate) trait Payload {
    /// The bytes of the entry's own allocations
    fn payload_bytes(&self) -> usize;
}

/// What a table holds and the memory it takes, counted where entries are inserted so a lookup
/// pays nothing for it
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Usage {
    pub(crate) entries: u64,
    pub(crate) payload_bytes: u64,
    /// The buckets and indexes, replaced indexes included
    pub(crate) table_bytes: u64,
}

/// What the shard's lock guards: how many entries it holds, the bytes they allocated and the
/// indexes it replaced
struct Writer {
    len: u32,
    payload_bytes: u64,
    retired: Vec<Retired>,
}

/// An index replaced by a larger one, freed with the table
struct Retired(*mut Slots);

// SAFETY: a retired index is only read through shared references to atomics, and freed
// once, when the table is dropped
unsafe impl Send for Retired {}

/// One shard, aligned so neighbouring shards do not share a cache line
#[repr(align(128))]
struct Shard<T> {
    writer: Mutex<Writer>,
    /// The live index, from `Slots::new`; only replaced under `writer`
    index: AtomicPtr<Slots>,
    buckets: [OnceLock<Bucket<T>>; BUCKETS],
}

/// A bucket of entries, each written once
type Bucket<T> = Box<[OnceLock<Entry<T>>]>;

impl<T> Drop for Shard<T> {
    fn drop(&mut self) {
        let w = self
            .writer
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner);
        for r in w.retired.drain(..) {
            // SAFETY: each retired index came from `Slots::new` and is freed only here
            drop(unsafe { Box::from_raw(r.0) });
        }
        // SAFETY: the live index came from `Slots::new`, and no reader outlives the table
        drop(unsafe { Box::from_raw(*self.index.get_mut()) });
    }
}

/// The table is full: a shard holds as many entries as its ids can name
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Full;

pub(crate) struct Table<T> {
    shards: Box<[Shard<T>]>,
    shard_bits: u32,
    /// The most entries one shard may hold
    cap: u32,
}

/// Where index `i` lives: its bucket and its offset in that bucket
fn locate(i: u32) -> (usize, usize) {
    let p = u64::from(i) + (1 << FIRST_BITS);
    let b = 63 - p.leading_zeros() - FIRST_BITS;
    (b as usize, (p - (1u64 << (b + FIRST_BITS))) as usize)
}

fn lock(m: &Mutex<Writer>) -> MutexGuard<'_, Writer> {
    // the shard stays consistent across a panic elsewhere: every write to it completes
    // before anything that can panic
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Where a probe for `hash` ended: on the matching entry's index, or on an empty slot
enum Probe {
    Found(u32),
    Empty(usize),
}

impl<T> Shard<T> {
    fn new() -> Self {
        Shard {
            writer: Mutex::new(Writer {
                len: 0,
                payload_bytes: 0,
                retired: Vec::new(),
            }),
            index: AtomicPtr::new(Slots::new(64)),
            buckets: std::array::from_fn(|_| OnceLock::new()),
        }
    }

    /// The entry at `i` when this thread already sees it
    fn try_entry(&self, i: u32) -> Option<&Entry<T>> {
        let (b, off) = locate(i);
        self.buckets[b].get()?.get(off)?.get()
    }

    fn slots(&self) -> &Slots {
        // SAFETY: every index the pointer has held stays allocated until the shard drops
        unsafe { &*self.index.load(Ordering::Acquire) }
    }

    /// Probes `slots` for an entry with `hash` that `eq` accepts. The slot's acquire load
    /// makes its entry visible, as the entry is written before the slot's release store
    fn probe(&self, slots: &Slots, hash: u64, eq: impl Fn(&T) -> bool) -> Probe {
        let frag = frag(hash);
        let mask = slots.0.len() - 1;
        let mut pos = hash as usize & mask;
        loop {
            let slot = slots.0[pos].load(Ordering::Acquire);
            if slot == 0 {
                return Probe::Empty(pos);
            }
            if (slot >> 32) as u32 == frag {
                let i = (slot as u32) - 1;
                if let Some(e) = self.try_entry(i)
                    && e.hash == hash
                    && eq(&e.value)
                {
                    return Probe::Found(i);
                }
            }
            pos = (pos + 1) & mask;
        }
    }
}

/// The most entries a shard's ids can name, one fewer than the index bits allow so no id is
/// the failed handle
pub(crate) const fn nameable(shard_bits: u32) -> u32 {
    if shard_bits == 0 {
        u32::MAX
    } else {
        (1u32 << (32 - shard_bits)) - 1
    }
}

fn frag(hash: u64) -> u32 {
    (hash >> 16) as u32
}

impl<T: Payload> Table<T> {
    /// A table of `2^shard_bits` shards, each holding at most `cap` entries (and never more
    /// than its ids can name)
    pub(crate) fn new(shard_bits: u32, cap: u32) -> Self {
        assert!(shard_bits <= 16, "at most 2^16 shards");
        Table {
            shards: (0..1usize << shard_bits).map(|_| Shard::new()).collect(),
            shard_bits,
            cap: cap.min(nameable(shard_bits)),
        }
    }

    pub(crate) fn shard_bits(&self) -> u32 {
        self.shard_bits
    }

    /// The most entries one shard holds
    pub(crate) fn cap(&self) -> u32 {
        self.cap
    }

    pub(crate) fn shard_count(&self) -> usize {
        self.shards.len()
    }

    /// The shard content with `hash` goes in
    pub(crate) fn shard_of(&self, hash: u64) -> usize {
        if self.shard_bits == 0 {
            0
        } else {
            (hash >> (64 - self.shard_bits)) as usize
        }
    }

    fn id(&self, shard: usize, i: u32) -> u32 {
        (i << self.shard_bits) | shard as u32
    }

    /// The shard and index an id names
    pub(crate) fn split(&self, id: u32) -> (usize, u32) {
        let mask = (1u32 << self.shard_bits) - 1;
        ((id & mask) as usize, id >> self.shard_bits)
    }

    /// The entry an id names. An id reaches this thread only after the entry was written,
    /// but through a relaxed channel the write may not be visible yet; taking the shard's
    /// lock then orders this read after the insert's unlock
    ///
    /// # Panics
    ///
    /// When this table never handed out the id
    pub(crate) fn get(&self, id: u32) -> &Entry<T> {
        let (s, i) = self.split(id);
        if let Some(e) = self.shards[s].try_entry(i) {
            return e;
        }
        self.get_slow(id)
    }

    #[cold]
    fn get_slow(&self, id: u32) -> &Entry<T> {
        self.try_get(id)
            .unwrap_or_else(|| panic!("id {id} was not interned in this table"))
    }

    /// The entry an id names, or none when this table never handed it out
    pub(crate) fn try_get(&self, id: u32) -> Option<&Entry<T>> {
        let (s, i) = self.split(id);
        let shard = self.shards.get(s)?;
        if let Some(e) = shard.try_entry(i) {
            return Some(e);
        }
        let len = lock(&shard.writer).len;
        if i < len { shard.try_entry(i) } else { None }
    }

    /// The id of the entry equal to `key`, inserting `make()` with `hash` when there is
    /// none, and whether it was inserted. `eq` must hold only between entries and keys of
    /// equal content, and equal content must have equal hashes
    pub(crate) fn intern<K: ?Sized>(
        &self,
        hash: u64,
        key: &K,
        eq: impl Fn(&T, &K) -> bool,
        make: impl FnOnce() -> T,
    ) -> Result<(u32, bool), Full> {
        let s = self.shard_of(hash);
        let shard = &self.shards[s];
        // content already held is found without the lock
        if let Probe::Found(i) = shard.probe(shard.slots(), hash, |v| eq(v, key)) {
            return Ok((self.id(s, i), false));
        }
        let mut w = lock(&shard.writer);
        // only this thread changes the index while it holds the lock
        let slots = shard.slots();
        let pos = match shard.probe(slots, hash, |v| eq(v, key)) {
            Probe::Found(i) => return Ok((self.id(s, i), false)),
            Probe::Empty(pos) => pos,
        };
        let i = w.len;
        if i >= self.cap {
            return Err(Full);
        }
        let (b, off) = locate(i);
        let bucket = shard.buckets[b].get_or_init(|| {
            (0..1usize << (b as u32 + FIRST_BITS))
                .map(|_| OnceLock::new())
                .collect()
        });
        let value = make();
        let payload = value.payload_bytes() as u64;
        if bucket[off].set(Entry { hash, value }).is_err() {
            unreachable!("an index is written once");
        }
        slots.0[pos].store(
            (u64::from(frag(hash)) << 32) | (u64::from(i) + 1),
            Ordering::Release,
        );
        w.len = i + 1;
        w.payload_bytes = w.payload_bytes.saturating_add(payload);
        if (w.len as usize) * 4 > slots.0.len() * 3 {
            grow(shard, &mut w, slots);
        }
        Ok((self.id(s, i), true))
    }

    /// How many entries the table holds
    pub(crate) fn len(&self) -> usize {
        self.shards
            .iter()
            .map(|s| lock(&s.writer).len as usize)
            .sum()
    }

    /// What each shard holds, summed. Shards are read one after another, so inserts made
    /// meanwhile may be counted in part
    pub(crate) fn usage(&self) -> Usage {
        let mut sum = Usage {
            table_bytes: size_of_val(&*self.shards) as u64,
            ..Usage::default()
        };
        for shard in &self.shards {
            let w = lock(&shard.writer);
            let slots = |s: &Slots| size_of_val(&*s.0) as u64;
            let indexes = w.retired.iter().fold(slots(shard.slots()), |n, r| {
                // SAFETY: a retired index stays allocated until the shard drops
                n.saturating_add(slots(unsafe { &*r.0 }))
            });
            let buckets = shard
                .buckets
                .iter()
                .filter_map(OnceLock::get)
                .map(|b| size_of_val(&**b) as u64)
                .fold(0, u64::saturating_add);
            sum.entries = sum.entries.saturating_add(u64::from(w.len));
            sum.payload_bytes = sum.payload_bytes.saturating_add(w.payload_bytes);
            sum.table_bytes = sum
                .table_bytes
                .saturating_add(indexes)
                .saturating_add(buckets);
        }
        sum
    }

    /// Locks every shard; while the guard lives no entry is added
    pub(crate) fn freeze(&self) -> Frozen<'_> {
        Frozen(self.shards.iter().map(|s| lock(&s.writer)).collect())
    }

    /// The entries of one shard below `len`, in index order
    pub(crate) fn shard_entries(&self, shard: usize, len: u32) -> impl Iterator<Item = &Entry<T>> {
        let sh = &self.shards[shard];
        (0..len).map(move |i| {
            sh.try_entry(i)
                .expect("an entry below a frozen length is written")
        })
    }
}

/// Every shard locked at once
pub(crate) struct Frozen<'a>(Vec<MutexGuard<'a, Writer>>);

impl Frozen<'_> {
    /// Each shard's length when frozen
    pub(crate) fn lens(&self) -> Vec<u32> {
        self.0.iter().map(|g| g.len).collect()
    }
}

/// Replaces a shard's index with one twice its size, placing each entry again by its
/// stored hash, and retires the old one
fn grow<T>(shard: &Shard<T>, w: &mut Writer, old: &Slots) {
    let n = old.0.len() * 2;
    let mask = n - 1;
    let new = Slots::new(n);
    // SAFETY: just allocated and not yet shared
    let fresh = unsafe { &*new };
    for slot in old
        .0
        .iter()
        .map(|s| s.load(Ordering::Relaxed))
        .filter(|&s| s != 0)
    {
        let i = (slot as u32) - 1;
        let hash = shard
            .try_entry(i)
            .expect("an indexed entry is written")
            .hash;
        let mut pos = hash as usize & mask;
        while fresh.0[pos].load(Ordering::Relaxed) != 0 {
            pos = (pos + 1) & mask;
        }
        fresh.0[pos].store(slot, Ordering::Relaxed);
    }
    let prev = shard.index.swap(new, Ordering::AcqRel);
    w.retired.push(Retired(prev));
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Payload for u64 {
        fn payload_bytes(&self) -> usize {
            0
        }
    }

    #[test]
    fn locate_covers_every_index_once() {
        assert_eq!(locate(0), (0, 0));
        assert_eq!(locate(31), (0, 31));
        assert_eq!(locate(32), (1, 0));
        assert_eq!(locate(95), (1, 63));
        assert_eq!(locate(96), (2, 0));
        let (b, _) = locate(u32::MAX);
        assert!(b < BUCKETS);
    }

    #[test]
    fn interns_and_grows() {
        let t: Table<u64> = Table::new(2, u32::MAX);
        let mut ids = Vec::new();
        for v in 0..10_000u64 {
            let h = v.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let (id, new) = t.intern(h, &v, |a, b| a == b, || v).unwrap();
            assert!(new);
            ids.push(id);
        }
        for (v, &id) in ids.iter().enumerate() {
            let v = v as u64;
            let h = v.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            assert_eq!(t.intern(h, &v, |a, b| a == b, || v).unwrap(), (id, false));
            assert_eq!(t.get(id).value, v);
        }
        assert_eq!(t.len(), 10_000);
        assert!(t.try_get(u32::MAX).is_none());
    }

    #[test]
    fn a_full_shard_refuses_new_entries() {
        let t: Table<u64> = Table::new(0, 3);
        for v in 0..3u64 {
            t.intern(v, &v, |a, b| a == b, || v).unwrap();
        }
        assert_eq!(t.intern(9, &9, |a, b| a == b, || 9), Err(Full));
        // existing content still resolves
        assert_eq!(t.intern(1, &1, |a, b| a == b, || 1), Ok((1, false)));
    }

    #[test]
    fn colliding_hashes_stay_distinct() {
        let t: Table<u64> = Table::new(1, u32::MAX);
        let ids: Vec<u32> = (0..500u64)
            .map(|v| t.intern(42, &v, |a, b| a == b, || v).unwrap().0)
            .collect();
        for (v, &id) in ids.iter().enumerate() {
            assert_eq!(t.get(id).value, v as u64);
            assert_eq!(
                t.intern(42, &(v as u64), |a, b| a == b, || 0),
                Ok((id, false))
            );
        }
    }

    #[test]
    fn a_full_last_shard_never_hands_out_the_failed_id() {
        // the last shard's last index would be u32::MAX, the arena's failed handle; a shard
        // holds one entry fewer than its ids can name, so the table is full before it
        let t: Table<u64> = Table::new(16, u32::MAX);
        let last = u64::from(u16::MAX) << 48;
        let mut top = 0;
        for v in 0..u64::from(u16::MAX) {
            let (id, new) = t.intern(last | v, &v, |a, b| a == b, || v).unwrap();
            assert!(new);
            top = top.max(id);
        }
        assert_eq!(top, u32::MAX - (1 << 16));
        assert_eq!(t.intern(last | 1 << 40, &0, |a, b| a == b, || 0), Err(Full));
        assert_eq!(crate::value::Handle::FAILED.raw(), u32::MAX);
    }
}
