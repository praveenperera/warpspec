//! The keys of the states a search discovered
//!
//! Workers look keys up together and add keys together, never both at once, and a key added is
//! absent and distinct from every key added beside it. That is what the compact set needs, and
//! it lets no store decide which of two equal states came first: [`super::claims`] does

use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Report, Result, ensure, eyre};
use warpspec_abi::CapacityKind;
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::wire::VisitedIndex;
use warpspec_store::dense::{AtomicBitmap, DenseKey, Insert};
use warpspec_store::spill::{Config, DiscoveryRuns, Entry as Filed, FindScratch};

use super::Discoveries;
use super::claims::fetch;
use super::pool::{Pool, WorkerId};
use crate::Storage;
use crate::storage::Table as Policy;
use crate::generated::{CSet, Fp128, FpKey, FpTable, Inserted, SlotHash, Spec, Wide, slot_hash, zeroed_atomics};

/// Slots a table starts with
const START: u64 = 1 << 12;
/// Slots a worker moves at once to a larger table
const MOVED: usize = 1 << 14;

/// Why a search can admit no state
#[derive(Debug)]
pub(crate) enum IndexStop {
    /// The index recorded a new key beyond the requested slot count
    PastSlots,
    Full(CapacityKind),
    Error(Report),
    /// A depth-first search met a VIEW class through two distinct states
    MergedView,
}

impl From<Report> for IndexStop {
    fn from(error: Report) -> Self {
        Self::Error(error)
    }
}

/// Whether a state is new to the search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Admitted {
    /// It takes the next discovery number
    New,
    /// An earlier discovery has its key: its number, where the store keeps numbers
    Repeat(Option<u64>),
}

/// A discovery can supply failure evidence even when it cannot enter the queue
#[must_use = "finish the admission before continuing the search"]
pub(super) enum Pending {
    Stored(Admitted),
    PastSlots,
}

impl Pending {
    pub(super) fn admission(&self) -> Admitted {
        match self {
            Self::Stored(admitted) => *admitted,
            Self::PastSlots => Admitted::New,
        }
    }

    pub(super) fn into_failed_admission(self) -> Admitted {
        self.admission()
    }

    /// A passing state needs a slot before the search can take another step
    pub(super) fn finish(self) -> Result<(), IndexStop> {
        match self {
            Self::Stored(_) => Ok(()),
            Self::PastSlots => Err(IndexStop::PastSlots),
        }
    }
}

impl<P: Spec> Discoveries<P> {
    pub(super) fn admit_for_check(&mut self, table: &mut Visited, mode: CheckMode, state: P::St) -> Result<Pending, IndexStop> {
        match self.admit(table, mode, state) {
            Ok(admitted) => Ok(Pending::Stored(admitted)),
            Err(IndexStop::PastSlots) => {
                // the key already has its discovery number. Keep its state for replay, too
                self.states.push(&state)?;
                Ok(Pending::PastSlots)
            }
            Err(stop) => Err(stop),
        }
    }
}

/// Whether a store can say which discovery a repeated key stands for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Numbering {
    Numbered,
    KeysAlone,
}

/// How a state gives its key
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Keying {
    /// The state's one word beside its fingerprint, which needs no call into the model
    Dense(DenseKey),
    Narrow,
    Wide,
    /// Concrete raw-word hash (no SYMMETRY canonicalization), for full-state liveness
    ConcreteNarrow,
    ConcreteWide,
}

/// Keys in a table at most three quarters full, each beside its discovery where it is numbered
struct Hashed<K: FpKey> {
    keys: FpTable<K>,
    ids: Option<Box<[AtomicU64]>>,
    len: u64,
}

impl<K: FpKey> Hashed<K> {
    fn new(slots: u64, numbering: Numbering, hash: SlotHash) -> Result<Self> {
        let keys = FpTable::new(slots, hash)?;
        let ids = match numbering {
            Numbering::Numbered => Some(zeroed_atomics(slots, 1, "the discovery numbers")?),
            Numbering::KeysAlone => None,
        };
        Ok(Self { keys, ids, len: 0 })
    }

    fn slots(&self) -> u64 {
        self.keys.cap()
    }

    fn slot_bytes(&self) -> u64 {
        FpTable::<K>::SLOT_BYTES + if self.ids.is_some() { 8 } else { 0 }
    }

    /// Keys it takes before it grows. One slot always stays empty, so a lookup ends
    fn room(&self) -> u64 {
        (self.slots() / 4 * 3).max(1).saturating_sub(self.len)
    }

    #[inline(always)]
    fn find(&self, key: K) -> Option<Option<u64>> {
        let slot = self.keys.find_slot(key)?;
        Some(self.ids.as_ref().map(|ids| ids[slot].load(Ordering::Relaxed)))
    }

    /// The number beside the slot a probe for `key` starts at
    #[inline(always)]
    fn first_id(&self, key: K) -> Option<&AtomicU64> {
        self.ids.as_ref()?.get(self.keys.first_slot(key))
    }

    /// Adds an absent `key` to a table with room for it, as any worker may
    #[inline(always)]
    fn add(&self, key: K, id: u64) -> usize {
        let slot = match self.keys.insert(key) {
            Inserted::Added(slot) => slot,
            Inserted::Present(_) | Inserted::Full => unreachable!("checker error: a key was claimed new twice"),
        };
        if let Some(ids) = &self.ids {
            ids[slot].store(id, Ordering::Relaxed);
        }
        slot
    }

    /// The number of `key`, or None once it is added as `id`, in a table with room for it that
    /// no other thread uses
    #[inline(always)]
    fn find_or_add(&mut self, key: K, id: u64) -> Option<Option<u64>> {
        let (slot, known) = match self.keys.insert(key) {
            Inserted::Added(slot) => (slot, false),
            Inserted::Present(slot) => (slot, true),
            Inserted::Full => unreachable!("checker error: a table with room is full"),
        };
        if known {
            return Some(self.ids.as_ref().map(|ids| ids[slot].load(Ordering::Relaxed)));
        }
        if let Some(ids) = &self.ids {
            ids[slot].store(id, Ordering::Relaxed);
        }
        self.len += 1;
        None
    }

    /// The slots it needs to hold `more` keys more, None where it has them
    fn grown(&self, more: u64) -> Option<u64> {
        let mut slots = self.slots();
        while (slots / 4 * 3).max(1) < self.len.saturating_add(more) {
            slots = slots.checked_mul(2)?;
        }
        (slots > self.slots()).then_some(slots)
    }

    /// The most memory it holds while it makes room for `more` keys, its old slots beside the
    /// new ones
    fn peak(&self, more: u64) -> u64 {
        let slots = self.slots().saturating_add(self.grown(more).unwrap_or(0));
        slots.saturating_mul(self.slot_bytes())
    }

    /// Moves to a table with room for `more` keys, on the workers of `pool` or this thread
    fn make_room(&mut self, more: u64, pool: Option<&mut Pool<'_, '_>>) -> Result<()> {
        let Some(slots) = self.grown(more) else { return Ok(()) };
        let numbering = if self.ids.is_some() { Numbering::Numbered } else { Numbering::KeysAlone };
        let mut larger = Self::new(slots, numbering, self.keys.slot_hash())?;
        larger.len = self.len;
        let old = self.slots() as usize;
        let next = std::sync::atomic::AtomicUsize::new(0);
        let parts = old.div_ceil(MOVED);
        let work = |_: WorkerId, took: &std::cell::Cell<bool>| {
            loop {
                let from = next.fetch_add(MOVED, Ordering::Relaxed);
                if from >= old {
                    return;
                }
                took.set(true);
                for slot in from..old.min(from + MOVED) {
                    if let Some(key) = self.keys.key_at(slot) {
                        let id = self.ids.as_ref().map_or(0, |ids| ids[slot].load(Ordering::Relaxed));
                        larger.add(key, id);
                    }
                }
            }
        };
        match pool {
            Some(pool) => pool.share(parts, &work),
            None => work(WorkerId::CALLER, &std::cell::Cell::new(false)),
        }
        *self = larger;
        Ok(())
    }
}

enum Store {
    /// One bit for each value of a state's one word
    Bitmap { bits: AtomicBitmap, numbers: Option<Hashed<u64>> },
    Narrow(Hashed<u64>),
    Wide(Hashed<Fp128>),
    /// Short keys in buckets of a fixed number
    Compact { set: CSet, numbers: Option<Hashed<u64>> },
    /// Keys beside their discoveries in sorted runs, past a memory budget in files
    Runs(Box<DiscoveryRuns>),
    /// Backing storage released after Pass 1 of a two-pass search; retains only the closing summary
    Released(VisitedIndex),
}

/// The most states a search may find: a run's `--slots` and `--frontier`
#[derive(Clone, Copy, Debug, Default)]
struct Limits {
    total: Option<u64>,
    /// Table slots the successors of a level may take, and how many there may be
    level: Option<u64>,
    frontier: Option<u64>,
    /// Table slots the successors of one state may take
    row: Option<u64>,
}

/// The states a search may still find before it meets a limit
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Room {
    pub(crate) states: u64,
    /// Those of one row
    pub(crate) row: u64,
}

/// A place a one-worker search put a key in, to take it back from
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry(u64);

/// What a one-worker search made of a state
pub(crate) enum Entered {
    New(Entry),
    Repeat,
    /// The store has to grow, or a limit is near
    NoRoom,
}

/// The visited keys of one search
pub(crate) struct Visited {
    keying: Keying,
    numbering: Numbering,
    store: Store,
    spill: Option<Config>,
    limits: Limits,
    /// Discoveries when the current level's successors and the current row began
    level_start: u64,
    row_start: u64,
}

impl Visited {
    pub(crate) fn new<P: Spec>(policy: &Storage, numbering: Numbering) -> Result<Self> {
        let meta = P::meta();
        let spill = policy.index_spill();
        if matches!(policy.table, Policy::Wide) {
            P::fp128_support()?;
        }
        let dense = if matches!(policy.table, Policy::Automatic) {
            DenseKey::new(meta.dense_key_bits).filter(|key| {
                policy.slots.is_none()
                    && spill.as_ref().is_none_or(|cfg| key.bytes() <= cfg.ram / 2)
                    && P::words() == 1
                    && !meta.symmetry
                    && !meta.view
                    && meta.intern.is_none()
                    && P::init().iter().all(|s| key.fingerprints(s.as_ref()[0], P::fp(s).lo()))
            })
        } else {
            None
        };
        Self::init_store(policy, numbering, dense, slot_hash::<P>(), false)
    }

    /// A visited set keyed on raw concrete state words (without SYMMETRY canonicalization),
    /// for full-state temporal checks under SYMMETRY
    pub(crate) fn new_concrete(policy: &Storage, numbering: Numbering) -> Result<Self> {
        Self::init_store(policy, numbering, None, None, true)
    }

    fn init_store(
        policy: &Storage,
        numbering: Numbering,
        dense: Option<DenseKey>,
        hash: SlotHash,
        concrete: bool,
    ) -> Result<Self> {
        let spill = policy.index_spill();
        let numbers = || match numbering {
            Numbering::Numbered => Hashed::new(START, numbering, hash).map(Some),
            Numbering::KeysAlone => Ok(None),
        };
        // a run that names its slots gets them at once, so one the system refuses ends here
        let slots = policy.slots.map_or(START, |n| n.get().max(4));
        let runs = |cfg: &Config| DiscoveryRuns::new(cfg).map(|runs| Store::Runs(Box::new(runs)));
        let fits = |slot: u64| spill.as_ref().filter(|cfg| slots.saturating_mul(slot) >= cfg.ram);
        let narrow = || match fits(16) {
            Some(cfg) => runs(cfg),
            None => Hashed::new(slots, numbering, hash).map(Store::Narrow),
        };
        let narrow_key = if concrete { Keying::ConcreteNarrow } else { Keying::Narrow };
        let wide_key = if concrete { Keying::ConcreteWide } else { Keying::Wide };
        let (keying, store) = match policy.table {
            Policy::Automatic if !concrete => match dense {
                Some(key) => (Keying::Dense(key), Store::Bitmap { bits: AtomicBitmap::new(key), numbers: numbers()? }),
                None => (narrow_key, narrow()?),
            },
            Policy::Automatic | Policy::Exact => (narrow_key, narrow()?),
            Policy::Wide => {
                let store = match fits(24) {
                    Some(cfg) => runs(cfg)?,
                    None => Store::Wide(Hashed::new(slots, numbering, hash)?),
                };
                (wide_key, store)
            }
            Policy::Compact(n) => {
                let store = match &spill {
                    Some(cfg) if crate::cset::Geo::new(n.get()).bytes() >= cfg.ram => runs(cfg)?,
                    _ => Store::Compact { set: CSet::from_buckets(n)?, numbers: numbers()? },
                };
                (narrow_key, store)
            }
        };
        let limit = policy.slots.map(|n| n.get());
        let limits = Limits { frontier: policy.frontier.map(|n| n.get()), ..Limits::default() };
        let limits = match (policy.table, &spill) {
            (Policy::Automatic | Policy::Exact | Policy::Wide, _) => Limits { total: limit, ..limits },
            (Policy::Compact(_), None) => Limits { level: limit, ..limits },
            // the tier takes a level past its level table in parts, the least of them one
            // state's successors
            (Policy::Compact(_), Some(_)) => Limits { row: limit, ..limits },
        };
        Ok(Self { keying, numbering, store, spill, limits, level_start: 0, row_start: 0 })
    }

    /// The lock-free atomic bitmap when this visited set is an unnumbered dense bitmap
    pub(crate) fn bitmap(&self) -> Option<&AtomicBitmap> {
        match &self.store {
            Store::Bitmap { bits, numbers: None } => Some(bits),
            _ => None,
        }
    }

    pub(crate) fn summary(&self) -> VisitedIndex {
        match &self.store {
            Store::Bitmap { .. } => VisitedIndex::Bitmap,
            Store::Compact { .. } => VisitedIndex::Compact,
            Store::Narrow(_) => VisitedIndex::Narrow,
            Store::Wide(_) => VisitedIndex::Wide,
            Store::Runs(runs) => {
                let (flushes, file_runs) = runs.run_counts();
                VisitedIndex::Spill { flushes, file_runs }
            }
            Store::Released(summary) => *summary,
        }
    }

    /// Drops the backing visited storage while keeping its closing summary
    pub(crate) fn release(&mut self) {
        let summary = self.summary();
        self.store = Store::Released(summary);
    }

    pub(crate) fn start_level(&mut self, start: usize) {
        self.level_start = start as u64;
    }

    pub(crate) fn start_row(&mut self, start: usize) {
        self.row_start = start as u64;
    }

    /// Whether keys are 128 bits wide
    pub(crate) fn wide(&self) -> bool {
        matches!(self.keying, Keying::Wide | Keying::ConcreteWide)
    }

    /// The key that tells `state` apart from the others
    #[inline(always)]
    pub(crate) fn key<P: Spec>(&self, state: &P::St) -> Fp128 {
        match self.keying {
            // the word itself beside its hash saves the bitmap inverting it
            Keying::Dense(_) => Fp128 { lo: DenseKey::fingerprint(state.as_ref()[0]), hi: state.as_ref()[0] },
            Keying::Narrow => Fp128 { lo: P::fp(state).lo(), hi: 0 },
            Keying::Wide => Wide::<P>::fp(state),
            Keying::ConcreteNarrow => {
                Fp128 { lo: crate::check_order::state_key::<u64>(&state.as_ref()[..P::words()]), hi: 0 }
            }
            Keying::ConcreteWide => crate::check_order::state_key::<Fp128>(&state.as_ref()[..P::words()]),
        }
    }

    /// Fetches the line a look-up of `key` reads, or `insert` writes
    #[inline(always)]
    pub(crate) fn expect(&self, key: Fp128) {
        let word = match &self.store {
            Store::Bitmap { bits, .. } => bits.words().get((key.hi >> 6) as usize),
            Store::Narrow(table) => table.keys.first_word(key.lo),
            Store::Wide(table) => table.keys.first_word(key),
            Store::Compact { .. } | Store::Runs(_) | Store::Released(_) => None,
        };
        if let Some(word) = word {
            fetch(word);
        }
        let number = match &self.store {
            Store::Narrow(table) => table.first_id(key.lo),
            Store::Wide(table) => table.first_id(key),
            Store::Bitmap { numbers, .. } => numbers.as_ref().and_then(|table| table.first_id(key.lo)),
            Store::Compact { .. } | Store::Runs(_) | Store::Released(_) => None,
        };
        if let Some(number) = number {
            fetch(number);
        }
    }

    /// Looks up `keys`, telling `each` for every one, in order, whether an earlier row
    /// discovered it, and as which discovery where the store numbers them. No worker may add a
    /// key at the same time
    #[inline(always)]
    pub(crate) fn look(&self, keys: &[Fp128], scratch: &mut FindScratch, mut each: impl FnMut(usize, Option<Option<u64>>)) -> Result<()> {
        match &self.store {
            Store::Bitmap { bits, numbers: None } => {
                for (i, key) in keys.iter().enumerate() {
                    each(i, bits.contains(key.hi).then_some(None));
                }
            }
            Store::Compact { set, numbers: None } => {
                for (i, key) in keys.iter().enumerate() {
                    each(i, set.has(key.lo).then_some(None));
                }
            }
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => {
                for (i, key) in keys.iter().enumerate() {
                    each(i, table.find(key.lo));
                }
            }
            Store::Wide(table) => {
                for (i, key) in keys.iter().enumerate() {
                    each(i, table.find(*key));
                }
            }
            Store::Runs(runs) => {
                let numbered = self.numbering == Numbering::Numbered;
                for (i, key) in keys.iter().enumerate() {
                    each(i, runs.find(*key, scratch)?.map(|id| numbered.then_some(id)));
                }
            }
            Store::Released(_) => return Err(eyre!("visited set was already released")),
        }
        Ok(())
    }

    /// Adds `key`, absent and distinct from every key added at the same time, to a store in
    /// memory with [room](Self::reserve) for it. No worker may look a key up meanwhile. A key
    /// the store cannot take is an error, after which [`Self::overflowed`] may help
    #[inline(always)]
    pub(crate) fn insert(&self, key: Fp128, id: u64) -> Result<(), CapacityKind> {
        let number = |table: &Option<Hashed<u64>>| {
            if let Some(table) = table {
                table.add(key.lo, id);
            }
        };
        match &self.store {
            Store::Bitmap { bits, numbers } => {
                number(numbers);
                match bits.insert(key.hi) {
                    Insert::Added => Ok(()),
                    Insert::Present => unreachable!("checker error: a state was claimed new twice"),
                    Insert::Outside => Err(CapacityKind::TableFull),
                }
            }
            Store::Narrow(table) => {
                table.add(key.lo, id);
                Ok(())
            }
            Store::Wide(table) => {
                table.add(key, id);
                Ok(())
            }
            Store::Compact { set, numbers } => {
                if !set.add(key.lo) {
                    return Err(CapacityKind::CompactSetFull);
                }
                number(numbers);
                Ok(())
            }
            Store::Runs(_) => unreachable!("checker error: a worker added a key to a store of runs"),
            Store::Released(_) => unreachable!("checker error: insert into a released visited set"),
        }
    }

    /// Whether the store takes keys as [sorted batches](Self::file) rather than from workers
    pub(crate) fn files(&self) -> bool {
        matches!(self.store, Store::Runs(_))
    }

    /// Tells `each` the discovery of every one of `keys`, which ascend, that a store which
    /// [files](Self::files) its keys holds. No worker may add a key at the same time
    pub(crate) fn look_sorted(&self, keys: &[Fp128], scratch: &mut FindScratch, each: impl FnMut(usize, u64)) -> Result<()> {
        let Store::Runs(runs) = &self.store else { return Err(eyre!("a store in memory was looked up as one of runs")) };
        runs.find_sorted(keys, scratch, each)
    }

    /// Adds the keys of `entries`, which the store lacks, to one that [files](Self::files) them
    pub(crate) fn file(&mut self, mut entries: Vec<Filed>) -> Result<()> {
        let Store::Runs(runs) = &mut self.store else { return Err(eyre!("a store in memory was given a run")) };
        entries.sort_unstable();
        runs.add_run(entries)
    }

    /// Whether a repeat is told which discovery it repeats
    pub(crate) fn numbers(&self) -> bool {
        self.numbering == Numbering::Numbered
    }

    /// Whether the store holds `key`
    pub(crate) fn contains(&self, key: Fp128) -> Result<bool> {
        let mut found = false;
        self.look(&[key], &mut FindScratch::default(), |_, hit| found = hit.is_some())?;
        Ok(found)
    }

    /// Calls `f` with every key currently in the visited set. For `Compact`, iterates
    /// slot-major across buckets so re-insertion preserves load balance; for `Runs`, permutes
    /// chunks by bit-reversed low word so sorted runs never cluster into one compact bucket
    pub(crate) fn for_each_key(&self, mut f: impl FnMut(Fp128) -> Result<()>) -> Result<()> {
        match &self.store {
            Store::Bitmap { bits, .. } => {
                for (wi, atom) in bits.words().iter().enumerate() {
                    let mut word = atom.load(Ordering::Relaxed);
                    while word != 0 {
                        let b = word.trailing_zeros() as u64;
                        word &= word - 1;
                        let w = ((wi as u64) << 6) | b;
                        f(Fp128 { lo: DenseKey::fingerprint(w), hi: w })?;
                    }
                }
            }
            Store::Narrow(table) => {
                for slot in 0..table.slots() as usize {
                    if let Some(lo) = table.keys.key_at(slot) {
                        f(Fp128 { lo, hi: 0 })?;
                    }
                }
            }
            Store::Wide(table) => {
                for slot in 0..table.slots() as usize {
                    if let Some(key) = table.keys.key_at(slot) {
                        f(key)?;
                    }
                }
            }
            Store::Compact { set, .. } => {
                let g = set.g;
                let mask = if g.wbits >= 64 { u64::MAX } else { (1u64 << g.wbits) - 1 };
                for slot in 0..g.per {
                    let p = slot * g.wbits;
                    let (lo, sh) = ((p / 64) as usize, p % 64);
                    for j in 0..g.nb {
                        let w7 = set.word(j, 7).load(Ordering::Relaxed);
                        if slot >= crate::cset::count(w7).min(g.per) {
                            continue;
                        }
                        let mut v = set.word(j, lo).load(Ordering::Relaxed) >> sh;
                        if sh + g.wbits > 64 {
                            v |= set.word(j, lo + 1).load(Ordering::Relaxed) << (64 - sh);
                        }
                        f(Fp128 { lo: g.key(j, v & mask), hi: 0 })?;
                    }
                }
            }
            Store::Runs(runs) => {
                const CHUNK: usize = 65_536;
                let mut buf: Vec<Fp128> = Vec::with_capacity(CHUNK);
                let mut flush = |buf: &mut Vec<Fp128>| -> Result<()> {
                    buf.sort_unstable_by_key(|k| k.lo.reverse_bits());
                    for &key in buf.iter() {
                        f(key)?;
                    }
                    buf.clear();
                    Ok(())
                };
                runs.for_each(|(key, _)| {
                    buf.push(key);
                    if buf.len() == CHUNK {
                        flush(&mut buf)?;
                    }
                    Ok(())
                })?;
                if !buf.is_empty() {
                    flush(&mut buf)?;
                }
            }
            Store::Released(_) => return Err(eyre!("visited set was already released")),
        }
        Ok(())
    }

    /// Saves this visited set into `stage`: compact sets save their raw buckets so a resume of
    /// the same geometry restores word-for-word, and other stores save their fingerprint keys
    pub(crate) fn save_checkpoint(&self, stage: &mut crate::checkpoint::Stage) -> Result<()> {
        if let Store::Compact { set, .. } = &self.store {
            return stage.visited_buckets(set.g.nb, |out| {
                let mut buf = Vec::with_capacity(1 << 16);
                for chunk in set.w.chunks(1 << 16) {
                    buf.clear();
                    buf.extend(chunk.iter().map(|a| a.load(Ordering::Relaxed)));
                    out.put(&buf)?;
                }
                Ok(())
            });
        }
        let wide = self.wide();
        stage.visited(|out| {
            self.for_each_key(|key| {
                if wide { out.put(&[key.lo, key.hi]) } else { out.put(&[key.lo]) }
            })
        })
    }

    /// Restores the empty visited set from a v2 checkpoint, copying compact buckets directly
    /// when the geometry matches so nearly full compact sets fit identically on resume
    pub(crate) fn restore_checkpoint(&mut self, saved: &crate::checkpoint::Loaded) -> Result<(), IndexStop> {
        if self.numbering != Numbering::KeysAlone {
            return Err(eyre!("checkpoint restore requires unnumbered visited set").into());
        }
        if self.limits.total.is_some_and(|n| saved.tot.distinct > n) {
            return Err(IndexStop::Full(CapacityKind::TableFull));
        }
        if let (Store::Compact { set, numbers: None }, Some(nb)) = (&mut self.store, saved.visited_buckets())
            && set.g.nb == nb
        {
            let mut at = 0usize;
            let mut entries = 0u64;
            let per = set.g.per;
            saved.read_visited_buckets(|words| {
                ensure!(at + words.len() <= set.w.len(), "corrupt checkpoint compact bucket length");
                for (dst, &w) in set.w[at..at + words.len()].iter().zip(words) {
                    dst.store(w, Ordering::Relaxed);
                }
                for chunk in words.as_chunks::<{ crate::cset::WORDS }>().0 {
                    let n = crate::cset::count(chunk[7]);
                    ensure!(n <= per, "corrupt checkpoint compact bucket count {n} > {per}");
                    entries += u64::from(n);
                }
                at += words.len();
                Ok(())
            })?;
            if at != set.w.len() || entries != saved.tot.distinct {
                return Err(eyre!(
                    "checkpoint compact buckets hold {entries} keys where totals expect {}",
                    saved.tot.distinct
                )
                .into());
            }
            self.added(saved.tot.distinct);
            return Ok(());
        }
        let wide = self.wide();
        self.restore_keys(saved.tot.distinct, |feed| saved.read_visited(wide, feed))
    }

    /// Replaces the empty visited set with `count` keys streamed from a checkpoint
    pub(crate) fn restore_keys(
        &mut self,
        count: u64,
        read: impl FnOnce(&mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()>,
    ) -> Result<(), IndexStop> {
        if self.numbering != Numbering::KeysAlone {
            return Err(eyre!("checkpoint restore requires unnumbered visited set").into());
        }
        if self.limits.total.is_some_and(|n| count > n) {
            return Err(IndexStop::Full(CapacityKind::TableFull));
        }
        self.reserve(None, count)?;
        let wide = self.wide();
        let stride = if wide { 2 } else { 1 };
        let mut seen = 0u64;
        let mut stop: Option<IndexStop> = None;
        let mut feed = |words: &[u64]| -> Result<()> {
            if stop.is_some() {
                return Ok(());
            }
            ensure!(words.len().is_multiple_of(stride), "corrupt checkpoint visited words");
            for chunk in words.chunks_exact(stride) {
                let key = if wide {
                    Fp128 { lo: chunk[0], hi: chunk[1] }
                } else {
                    match self.keying {
                        Keying::Dense(dense) => {
                            let w = DenseKey::of_fingerprint(chunk[0]);
                            ensure!(dense.holds(w), "corrupt checkpoint dense key");
                            Fp128 { lo: chunk[0], hi: w }
                        }
                        Keying::Narrow | Keying::ConcreteNarrow => Fp128 { lo: chunk[0], hi: 0 },
                        Keying::Wide | Keying::ConcreteWide => unreachable!("wide handled above"),
                    }
                };
                if !self.files() {
                    let dup = match &self.store {
                        Store::Bitmap { bits, .. } => match bits.insert(key.hi) {
                            Insert::Added => false,
                            Insert::Present => true,
                            Insert::Outside => {
                                stop = Some(IndexStop::Full(CapacityKind::TableFull));
                                return Ok(());
                            }
                        },
                        Store::Narrow(table) => match table.keys.insert(key.lo) {
                            Inserted::Added(_) => false,
                            Inserted::Present(_) => true,
                            Inserted::Full => {
                                stop = Some(IndexStop::Full(CapacityKind::TableFull));
                                return Ok(());
                            }
                        },
                        Store::Wide(table) => match table.keys.insert(key) {
                            Inserted::Added(_) => false,
                            Inserted::Present(_) => true,
                            Inserted::Full => {
                                stop = Some(IndexStop::Full(CapacityKind::TableFull));
                                return Ok(());
                            }
                        },
                        Store::Compact { set, .. } => {
                            if set.has(key.lo) {
                                true
                            } else if !set.add(key.lo) {
                                if let Err(err) = self.overflowed(CapacityKind::CompactSetFull) {
                                    stop = Some(err);
                                    return Ok(());
                                }
                                let Store::Runs(runs) = &mut self.store else { unreachable!("just spilled") };
                                runs.insert(key, 0)?;
                                seen += 1;
                                continue;
                            } else {
                                false
                            }
                        }
                        Store::Runs(_) => unreachable!("checked !files"),
                        Store::Released(_) => return Err(eyre!("visited set was already released")),
                    };
                    ensure!(!dup, "duplicate key in checkpoint visited set");
                    self.added(1);
                } else if let Store::Runs(runs) = &mut self.store {
                    runs.insert(key, 0)?;
                }
                seen += 1;
            }
            Ok(())
        };
        read(&mut feed)?;
        if let Some(err) = stop {
            return Err(err);
        }
        if seen != count {
            return Err(eyre!("checkpoint visited key count {seen} differs from distinct {count}").into());
        }
        Ok(())
    }

    /// Whether reserving `more` keys would grow a table or move the store to files
    pub(crate) fn needs_reserve(&self, more: u64) -> bool {
        if more == 0 {
            return false;
        }
        let peak = match &self.store {
            Store::Bitmap { bits, numbers } => bits.bytes() + numbers.as_ref().map_or(0, |n| n.peak(more)),
            Store::Compact { set, numbers } => set.g.bytes() + numbers.as_ref().map_or(0, |n| n.peak(more)),
            Store::Narrow(table) => table.peak(more),
            Store::Wide(table) => table.peak(more),
            Store::Runs(_) | Store::Released(_) => return false,
        };
        if self.spill.as_ref().is_some_and(|cfg| peak >= cfg.ram) {
            return true;
        }
        match &self.store {
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => {
                table.grown(more).is_some()
            }
            Store::Wide(table) => table.grown(more).is_some(),
            Store::Bitmap { numbers: None, .. } | Store::Compact { numbers: None, .. } | Store::Runs(_) | Store::Released(_) => false,
        }
    }

    /// Makes room for `more` keys, which [`Self::insert`] then takes, or moves the keys it
    /// already holds to files where that would pass the budget
    pub(crate) fn reserve(&mut self, pool: Option<&mut Pool<'_, '_>>, more: u64) -> Result<(), IndexStop> {
        if more == 0 {
            return Ok(());
        }
        let peak = match &self.store {
            Store::Bitmap { bits, numbers } => bits.bytes() + numbers.as_ref().map_or(0, |n| n.peak(more)),
            Store::Compact { set, numbers } => set.g.bytes() + numbers.as_ref().map_or(0, |n| n.peak(more)),
            Store::Narrow(table) => table.peak(more),
            Store::Wide(table) => table.peak(more),
            Store::Runs(_) => return Ok(()),
            Store::Released(_) => return Err(eyre!("visited set was already released").into()),
        };
        if self.spill.as_ref().is_some_and(|cfg| peak >= cfg.ram) {
            return self.move_to_files();
        }
        match &mut self.store {
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => table.make_room(more, pool)?,
            Store::Wide(table) => table.make_room(more, pool)?,
            Store::Bitmap { numbers: None, .. } | Store::Compact { numbers: None, .. } | Store::Runs(_) | Store::Released(_) => {}
        }
        Ok(())
    }

    /// Moves the store to files where it has a directory for them, when an in-memory store
    /// could not take another key. A stop where it has none
    pub(crate) fn overflowed(&mut self, full: CapacityKind) -> Result<(), IndexStop> {
        if self.spill.is_some() && matches!(self.store, Store::Compact { .. }) { self.move_to_files() } else { Err(IndexStop::Full(full)) }
    }

    /// Streams every key (and discovery ID when numbered) directly from the current store into
    /// sorted runs bounded to the remaining RAM headroom (`cfg.ram - old_bytes`), flushing any
    /// excess straight to disk while the old store is still alive so peak index memory stays
    /// within the configured budget, then drops the old store and restores `cfg.ram`
    fn move_to_files(&mut self) -> Result<(), IndexStop> {
        if matches!(self.store, Store::Runs(_)) {
            return Ok(());
        }
        if matches!(self.store, Store::Released(_)) {
            return Err(eyre!("visited set was already released").into());
        }
        let cfg = self.spill.as_ref().ok_or_else(|| eyre!("a store with no directory moved to files"))?.clone();
        let old_bytes = match &self.store {
            Store::Bitmap { bits, numbers } => bits.bytes() + numbers.as_ref().map_or(0, |n| n.slots().saturating_mul(n.slot_bytes())),
            Store::Compact { set, numbers } => set.g.bytes() + numbers.as_ref().map_or(0, |n| n.slots().saturating_mul(n.slot_bytes())),
            Store::Narrow(table) => table.slots().saturating_mul(table.slot_bytes()),
            Store::Wide(table) => table.slots().saturating_mul(table.slot_bytes()),
            Store::Runs(_) | Store::Released(_) => 0,
        };
        let transfer_ram = cfg.ram.saturating_sub(old_bytes);
        let mut runs = DiscoveryRuns::new_for_transfer(&cfg.dir, transfer_ram)?;
        match &self.store {
            Store::Bitmap { numbers: Some(table), .. } => {
                for slot in 0..table.slots() as usize {
                    if let Some(lo) = table.keys.key_at(slot) {
                        let id = table.ids.as_ref().map_or(0, |ids| ids[slot].load(Ordering::Relaxed));
                        runs.insert(Fp128 { lo, hi: DenseKey::of_fingerprint(lo) }, id)?;
                    }
                }
            }
            Store::Bitmap { bits, numbers: None } => {
                for (wi, atom) in bits.words().iter().enumerate() {
                    let mut word = atom.load(Ordering::Relaxed);
                    while word != 0 {
                        let b = word.trailing_zeros() as u64;
                        word &= word - 1;
                        let w = ((wi as u64) << 6) | b;
                        runs.insert(Fp128 { lo: DenseKey::fingerprint(w), hi: w }, 0)?;
                    }
                }
            }
            Store::Narrow(table) | Store::Compact { numbers: Some(table), .. } => {
                for slot in 0..table.slots() as usize {
                    if let Some(lo) = table.keys.key_at(slot) {
                        let id = table.ids.as_ref().map_or(0, |ids| ids[slot].load(Ordering::Relaxed));
                        runs.insert(Fp128 { lo, hi: 0 }, id)?;
                    }
                }
            }
            Store::Wide(table) => {
                for slot in 0..table.slots() as usize {
                    if let Some(key) = table.keys.key_at(slot) {
                        let id = table.ids.as_ref().map_or(0, |ids| ids[slot].load(Ordering::Relaxed));
                        runs.insert(key, id)?;
                    }
                }
            }
            Store::Compact { set, numbers: None } => {
                for j in 0..set.g.nb {
                    let b: [u64; crate::cset::WORDS] = std::array::from_fn(|k| set.word(j, k).load(Ordering::Relaxed));
                    let mut err = Ok(());
                    set.g.keys(j, &b, |lo| {
                        if err.is_ok() {
                            err = runs.insert(Fp128 { lo, hi: 0 }, 0);
                        }
                    });
                    err?;
                }
            }
            Store::Runs(_) | Store::Released(_) => unreachable!("checked above"),
        }
        if transfer_ram == 0 {
            runs.flush_pending()?;
        }
        // drop the old in-memory backing before restoring the full run RAM budget
        self.store = Store::Runs(Box::new(runs));
        if let Store::Runs(runs) = &mut self.store {
            runs.set_budget(cfg.ram);
        }
        Ok(())
    }

    /// The bytes a run may keep in memory of what it spills, None for a run that does not
    pub(crate) fn budget(&self) -> Option<u64> {
        self.spill.as_ref().map(|cfg| cfg.ram)
    }

    /// The states the search, which discovered `len`, may still find
    pub(crate) fn room(&self, len: usize) -> Room {
        let len = len as u64;
        let left = |limit: Option<u64>, start: u64| limit.map_or(u64::MAX, |n| n.saturating_sub(len - start));
        Room {
            states: left(self.limits.total, 0).min(left(self.limits.level, self.level_start)).min(left(self.limits.frontier, self.level_start)),
            row: self.limits.row.unwrap_or(u64::MAX),
        }
    }

    /// The limit that discovery `id`, the row's newest, passes
    fn limit(&self, id: u64) -> Option<IndexStop> {
        let passed = |limit: Option<u64>, start: u64| limit.is_some_and(|n| id - start >= n);
        if passed(self.limits.total, 0) || passed(self.limits.level, self.level_start) || passed(self.limits.row, self.row_start) {
            return Some(IndexStop::PastSlots);
        }
        passed(self.limits.frontier, self.level_start).then_some(IndexStop::Full(CapacityKind::FrontierFull))
    }

    /// Whether `state` is new, on the only thread that uses the store. `id` is the next
    /// discovery number
    pub(crate) fn admit<P: Spec>(&mut self, id: u64, state: &P::St) -> Result<Admitted, IndexStop> {
        let key = self.key::<P>(state);
        if let Keying::Dense(dense) = self.keying
            && !dense.fingerprints(state.as_ref()[0], P::fp(state).lo())
        {
            return Err(IndexStop::Error(eyre!("invalid dense key")));
        }
        self.admit_key(id, key)
    }

    fn admit_key(&mut self, id: u64, key: Fp128) -> Result<Admitted, IndexStop> {
        // one probe does for a table that neither grows nor moves for the key
        let ram = self.spill.as_ref().map_or(u64::MAX, |cfg| cfg.ram);
        let entered = match &mut self.store {
            Store::Narrow(table) if table.room() > 0 && table.peak(1) < ram => Some(table.find_or_add(key.lo, id)),
            Store::Wide(table) if table.room() > 0 && table.peak(1) < ram => Some(table.find_or_add(key, id)),
            Store::Narrow(_) | Store::Wide(_) | Store::Bitmap { .. } | Store::Compact { .. } | Store::Runs(_) | Store::Released(_) => None,
        };
        match entered {
            Some(Some(discovery)) => return Ok(Admitted::Repeat(discovery)),
            Some(None) => return self.limit(id).map_or(Ok(Admitted::New), Err),
            None => {}
        }
        let mut known = None;
        self.look(&[key], &mut FindScratch::default(), |_, found| known = found)?;
        if let Some(discovery) = known {
            return Ok(Admitted::Repeat(discovery));
        }
        self.reserve(None, 1)?;
        if !self.files() {
            match self.insert(key, id) {
                Ok(()) => self.added(1),
                Err(full) => self.overflowed(full)?,
            }
        }
        if let Store::Runs(runs) = &mut self.store {
            runs.insert(key, id)?;
        }
        match self.limit(id) {
            Some(stop) => Err(stop),
            None => Ok(Admitted::New),
        }
    }

    /// The discovery that holds `key`, None where the store keeps no numbers
    pub(crate) fn find(&self, key: Fp128) -> Result<Option<u64>> {
        let mut known = None;
        self.look(&[key], &mut FindScratch::default(), |_, found| known = found)?;
        Ok(known.flatten())
    }

    /// Counts keys [`Self::insert`] added since the last call
    pub(crate) fn added(&mut self, n: u64) {
        match &mut self.store {
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => table.len += n,
            Store::Wide(table) => table.len += n,
            Store::Bitmap { numbers: None, .. } | Store::Compact { numbers: None, .. } | Store::Runs(_) | Store::Released(_) => {}
        }
    }

    pub(crate) fn is_bitmap(&self) -> bool {
        matches!(self.store, Store::Bitmap { .. })
    }

    /// Whether [`Self::enter`] works on this store: one that can take a key back
    pub(crate) fn enters(&self) -> bool {
        matches!(self.store, Store::Bitmap { numbers: None, .. } | Store::Narrow(Hashed { ids: None, .. }) | Store::Wide(Hashed { ids: None, .. }))
    }

    /// Adds a state's key on the only worker, unless the store holds it
    #[inline(always)]
    pub(crate) fn enter<P: Spec>(&mut self, state: &P::St) -> Entered {
        fn hashed<K: FpKey>(table: &mut Hashed<K>, key: K) -> Entered {
            if table.room() == 0 {
                return if table.find(key).is_some() { Entered::Repeat } else { Entered::NoRoom };
            }
            match table.keys.insert(key) {
                Inserted::Added(slot) => {
                    table.len += 1;
                    Entered::New(Entry(slot as u64))
                }
                Inserted::Present(_) => Entered::Repeat,
                Inserted::Full => Entered::NoRoom,
            }
        }
        match &mut self.store {
            Store::Bitmap { bits, .. } => {
                let word = state.as_ref()[0];
                match bits.insert(word) {
                    Insert::Added => Entered::New(Entry(word)),
                    Insert::Present => Entered::Repeat,
                    Insert::Outside => Entered::NoRoom,
                }
            }
            Store::Narrow(table) => hashed(table, P::fp(state).lo()),
            Store::Wide(table) => hashed(table, Wide::<P>::fp(state)),
            Store::Compact { .. } | Store::Runs(_) | Store::Released(_) => Entered::NoRoom,
        }
    }

    /// Takes back the keys the last calls of [`Self::enter`] added, given in their order. The
    /// last key in goes out first, which leaves every probe chain as it was
    pub(crate) fn leave(&mut self, entries: &[Entry]) {
        for &Entry(at) in entries.iter().rev() {
            match &mut self.store {
                Store::Bitmap { bits, .. } => {
                    bits.words()[(at >> 6) as usize].fetch_and(!(1 << (at & 63)), Ordering::Relaxed);
                }
                Store::Narrow(table) => {
                    table.keys.clear(at as usize);
                    table.len -= 1;
                }
                Store::Wide(table) => {
                    table.keys.clear(at as usize);
                    table.len -= 1;
                }
                Store::Compact { .. } | Store::Runs(_) | Store::Released(_) => unreachable!("checker error: a store that takes no key back"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generated::trace_hanoi::Params;

    #[test]
    fn automatic_storage_stays_in_memory_and_takes_the_key_the_model_allows() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage::default();
        let dense = Visited::new::<Params>(&storage, Numbering::KeysAlone).unwrap();
        assert!(matches!(dense.store, Store::Bitmap { .. }) && dense.spill.is_none());
        let storage = Storage { table: Policy::Exact, ..storage };
        let exact = Visited::new::<Params>(&storage, Numbering::KeysAlone).unwrap();
        assert!(matches!(exact.store, Store::Narrow(_)) && exact.spill.is_none());
    }

    #[test]
    fn slots_limit_admits_exact_budget_past_load_factor_and_stops_on_next() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage { table: Policy::Exact, slots: std::num::NonZeroU64::new(8), ..Default::default() };
        let mut visited = Visited::new::<Params>(&storage, Numbering::KeysAlone).unwrap();
        // 8 distinct states exceed 75% load of an 8-slot backing table, so the table grows to
        // hold all 8 admitted states, then stops with TableFull on the 9th
        for id in 0..8u64 {
            assert_eq!(visited.admit::<Params>(id, &[id]).unwrap(), Admitted::New);
        }
        assert!(matches!(visited.admit::<Params>(8, &[8]), Err(IndexStop::PastSlots)));
    }

    #[test]
    fn move_to_files_spills_without_duplicating_in_ram_and_preserves_all_keys() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let dir = std::env::temp_dir().join(format!("warpspec-visited-spill-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let compact_nb = 64u64;
        let compact = Policy::Compact(compact_nb.try_into().expect("bucket count"));
        let compact_tight_ram = (crate::cset::Geo::new(compact_nb).bytes() + 256) * 2;
        let cases = [
            ("exact-keys-tight", Policy::Exact, Numbering::KeysAlone, 140 << 10, 3000u64, true),
            ("exact-num-tight", Policy::Exact, Numbering::Numbered, 140 << 10, 1000u64, true),
            ("wide-num-tight", Policy::Wide, Numbering::Numbered, 210 << 10, 1000u64, true),
            ("compact-keys-tight", compact, Numbering::KeysAlone, compact_tight_ram, 300u64, true),
            ("compact-keys-ram", compact, Numbering::KeysAlone, 4 << 20, 300u64, false),
        ];
        for (name, table, numbering, ram, count, expect_file) in cases {
            let sub = dir.join(name);
            let storage = Storage { table, spill: Some((sub, ram)), ..Default::default() };
            let mut visited = Visited::new::<Params>(&storage, numbering).unwrap();
            assert!(!visited.files(), "{name} should begin in memory");
            for id in 0..count {
                assert_eq!(visited.admit::<Params>(id, &[id]).unwrap(), Admitted::New, "{name} {id}");
            }
            visited.move_to_files().unwrap();
            assert!(visited.files(), "{name} should switch to sorted runs");
            let VisitedIndex::Spill { flushes, file_runs } = visited.summary() else {
                panic!("{name}: expected spill summary, got {:?}", visited.summary());
            };
            if expect_file {
                assert!(flushes > 0 && file_runs > 0, "{name}: tight headroom must flush excess runs to disk");
            } else {
                assert_eq!(file_runs, 0, "{name}: ample headroom should keep transferred runs in RAM");
            }
            for id in 0..count {
                let key = visited.key::<Params>(&[id]);
                assert!(visited.contains(key).unwrap(), "{name} missing {id}");
                if numbering == Numbering::Numbered {
                    assert_eq!(visited.find(key).unwrap(), Some(id), "{name} id {id}");
                }
            }
            assert!(!visited.contains(visited.key::<Params>(&[99_999])).unwrap(), "{name} absent");
            // further inserts continue working under the restored budget
            for id in count..count + 64 {
                assert_eq!(visited.admit::<Params>(id, &[id]).unwrap(), Admitted::New, "{name} post {id}");
            }
            assert!(visited.contains(visited.key::<Params>(&[count + 63])).unwrap(), "{name} post last");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn release_preserves_summary_and_drops_spill_backing() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let dir = std::env::temp_dir().join(format!("warpspec-visited-release-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let storage = Storage {
            table: Policy::Exact,
            spill: Some((dir.clone(), 140 << 10)),
            ..Default::default()
        };
        let mut visited = Visited::new::<Params>(&storage, Numbering::KeysAlone).unwrap();
        for id in 0..3000u64 {
            assert_eq!(visited.admit::<Params>(id, &[id]).unwrap(), Admitted::New);
        }
        visited.move_to_files().unwrap();
        let before = visited.summary();
        assert!(matches!(before, VisitedIndex::Spill { flushes, file_runs } if flushes > 0 && file_runs > 0));
        assert!(visited.files());

        visited.release();
        assert_eq!(visited.summary(), before);
        assert!(!visited.files());
        assert!(visited.bitmap().is_none());
        let remaining = std::fs::read_dir(&dir)
            .map(|rd| rd.count())
            .unwrap_or(0);
        assert_eq!(remaining, 0, "released spilled visited set should leave no spill files behind");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
