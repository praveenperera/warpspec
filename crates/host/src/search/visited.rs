//! The keys of the states a search discovered
//!
//! Workers look keys up together and add keys together, never both at once, and a key added is
//! absent and distinct from every key added beside it. That is what the compact set needs, and
//! it lets no store decide which of two equal states came first: [`super::claims`] does

use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Report, Result, eyre};
use warpspec_abi::CapacityKind;
use warpspec_abi::wire::VisitedIndex;
use warpspec_store::dense::{AtomicBitmap, DenseKey, Insert};
use warpspec_store::spill::{Config, DiscoveryRuns, Entry as Filed, FindScratch};

use super::claims::fetch;
use super::frontier::Discovered;
use super::pool::{Pool, WorkerId};
use crate::Storage;
use crate::storage::Table as Policy;
use crate::generated::{CSet, Fp128, FpKey, FpTable, Inserted, Spec, Wide, zeroed_atomics};

/// Slots a table starts with
const START: u64 = 1 << 12;
/// Slots a worker moves at once to a larger table
const MOVED: usize = 1 << 14;

/// Why a search can admit no state
#[derive(Debug)]
pub(crate) enum IndexStop {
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
}

/// Keys in a table at most three quarters full, each beside its discovery where it is numbered
struct Hashed<K: FpKey> {
    keys: FpTable<K>,
    ids: Option<Box<[AtomicU64]>>,
    len: u64,
}

impl<K: FpKey> Hashed<K> {
    fn new(slots: u64, numbering: Numbering) -> Result<Self> {
        let keys = FpTable::new(slots)?;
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
    fn find<P: Spec>(&self, key: K) -> Option<Option<u64>> {
        let slot = self.keys.find_slot::<P>(key)?;
        Some(self.ids.as_ref().map(|ids| ids[slot].load(Ordering::Relaxed)))
    }

    /// Adds an absent `key` to a table with room for it, as any worker may
    #[inline(always)]
    fn add<P: Spec>(&self, key: K, id: u64) -> usize {
        let slot = match self.keys.insert::<P>(key) {
            Inserted::Added(slot) => slot,
            Inserted::Present(_) | Inserted::Full => unreachable!("checker error: a key was claimed new twice"),
        };
        if let Some(ids) = &self.ids {
            ids[slot].store(id, Ordering::Relaxed);
        }
        slot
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
    fn make_room<P: Spec>(&mut self, more: u64, pool: Option<&mut Pool<'_>>) -> Result<()> {
        let Some(slots) = self.grown(more) else { return Ok(()) };
        let numbering = if self.ids.is_some() { Numbering::Numbered } else { Numbering::KeysAlone };
        let mut larger = Self::new(slots, numbering)?;
        larger.len = self.len;
        let old = self.slots() as usize;
        let next = std::sync::atomic::AtomicUsize::new(0);
        let parts = old.div_ceil(MOVED);
        let work = |_| {
            loop {
                let from = next.fetch_add(MOVED, Ordering::Relaxed);
                if from >= old {
                    return;
                }
                for slot in from..old.min(from + MOVED) {
                    if let Some(key) = self.keys.key_at(slot) {
                        let id = self.ids.as_ref().map_or(0, |ids| ids[slot].load(Ordering::Relaxed));
                        larger.add::<P>(key, id);
                    }
                }
            }
        };
        match pool {
            Some(pool) => pool.run(parts, &work),
            None => work(WorkerId::CALLER),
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
        let dense = || {
            DenseKey::new(meta.dense_key_bits).filter(|key| {
                policy.slots.is_none()
                    && spill.as_ref().is_none_or(|cfg| key.bytes() <= cfg.ram / 2)
                    && P::words() == 1
                    && !meta.symmetry
                    && !meta.view
                    && meta.intern.is_none()
                    && P::init().iter().all(|s| key.fingerprints(s.as_ref()[0], P::fp(s).lo()))
            })
        };
        let numbers = || match numbering {
            Numbering::Numbered => Hashed::new(START, numbering).map(Some),
            Numbering::KeysAlone => Ok(None),
        };
        // a run that names its slots gets them at once, so one the system refuses ends here
        let slots = policy.slots.map_or(START, |n| n.get().max(4));
        let runs = |cfg: &Config| DiscoveryRuns::new(cfg).map(|runs| Store::Runs(Box::new(runs)));
        let fits = |slot: u64| spill.as_ref().filter(|cfg| slots.saturating_mul(slot) >= cfg.ram);
        let narrow = || match fits(16) {
            Some(cfg) => runs(cfg),
            None => Hashed::new(slots, numbering).map(Store::Narrow),
        };
        let (keying, store) = match policy.table {
            Policy::Automatic => match dense() {
                Some(key) => (Keying::Dense(key), Store::Bitmap { bits: AtomicBitmap::new(key), numbers: numbers()? }),
                None => (Keying::Narrow, narrow()?),
            },
            Policy::Exact => (Keying::Narrow, narrow()?),
            Policy::Wide => {
                P::fp128_support()?;
                let store = match fits(24) {
                    Some(cfg) => runs(cfg)?,
                    None => Store::Wide(Hashed::new(slots, numbering)?),
                };
                (Keying::Wide, store)
            }
            Policy::Compact(n) => {
                let store = match &spill {
                    Some(cfg) if crate::cset::Geo::new(n.get()).bytes() >= cfg.ram => runs(cfg)?,
                    _ => Store::Compact { set: CSet::from_buckets(n)?, numbers: numbers()? },
                };
                (Keying::Narrow, store)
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
        Ok(Self { keying, store, spill, limits, level_start: 0, row_start: 0 })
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
        }
    }

    pub(crate) fn start_level(&mut self, start: usize) {
        self.level_start = start as u64;
    }

    pub(crate) fn start_row(&mut self, start: usize) {
        self.row_start = start as u64;
    }

    /// Whether keys are 128 bits wide
    pub(crate) fn wide(&self) -> bool {
        self.keying == Keying::Wide
    }

    /// The key that tells `state` apart from the others
    #[inline(always)]
    pub(crate) fn key<P: Spec>(&self, state: &P::St) -> Fp128 {
        match self.keying {
            // the word itself beside its hash saves the bitmap inverting it
            Keying::Dense(_) => Fp128 { lo: DenseKey::fingerprint(state.as_ref()[0]), hi: state.as_ref()[0] },
            Keying::Narrow => Fp128 { lo: P::fp(state).lo(), hi: 0 },
            Keying::Wide => Wide::<P>::fp(state),
        }
    }

    /// Fetches the line a look-up of `key` reads, or `insert` writes
    #[inline(always)]
    pub(crate) fn expect<P: Spec>(&self, key: Fp128) {
        let word = match &self.store {
            Store::Bitmap { bits, .. } => bits.words().get((key.hi >> 6) as usize),
            Store::Narrow(table) => table.keys.first_word::<P>(key.lo),
            Store::Wide(table) => table.keys.first_word::<P>(key),
            Store::Compact { .. } | Store::Runs(_) => None,
        };
        if let Some(word) = word {
            fetch(word);
        }
    }

    /// Looks up `keys`, telling `each` for every one, in order, whether an earlier row
    /// discovered it, and as which discovery where the store numbers them. No worker may add a
    /// key at the same time
    #[inline(always)]
    pub(crate) fn look<P: Spec>(&self, keys: &[Fp128], scratch: &mut FindScratch, mut each: impl FnMut(usize, Option<Option<u64>>)) -> Result<()> {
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
                    each(i, table.find::<P>(key.lo));
                }
            }
            Store::Wide(table) => {
                for (i, key) in keys.iter().enumerate() {
                    each(i, table.find::<P>(*key));
                }
            }
            Store::Runs(runs) => {
                for (i, key) in keys.iter().enumerate() {
                    each(i, runs.find(*key, scratch)?.map(Some));
                }
            }
        }
        Ok(())
    }

    /// Adds `key`, absent and distinct from every key added at the same time, to a store in
    /// memory with [room](Self::reserve) for it. No worker may look a key up meanwhile. A key
    /// the store cannot take is an error, after which [`Self::overflowed`] may help
    #[inline(always)]
    pub(crate) fn insert<P: Spec>(&self, key: Fp128, id: u64) -> Result<(), CapacityKind> {
        let number = |table: &Option<Hashed<u64>>| {
            if let Some(table) = table {
                table.add::<P>(key.lo, id);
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
                table.add::<P>(key.lo, id);
                Ok(())
            }
            Store::Wide(table) => {
                table.add::<P>(key, id);
                Ok(())
            }
            Store::Compact { set, numbers } => {
                number(numbers);
                if set.add(key.lo) { Ok(()) } else { Err(CapacityKind::CompactSetFull) }
            }
            Store::Runs(_) => unreachable!("checker error: a worker added a key to a store of runs"),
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
        match &self.store {
            Store::Bitmap { numbers, .. } | Store::Compact { numbers, .. } => numbers.is_some(),
            Store::Narrow(table) => table.ids.is_some(),
            Store::Wide(table) => table.ids.is_some(),
            Store::Runs(_) => true,
        }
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
            Store::Runs(_) => return false,
        };
        if self.spill.as_ref().is_some_and(|cfg| peak >= cfg.ram) {
            return true;
        }
        match &self.store {
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => {
                table.grown(more).is_some()
            }
            Store::Wide(table) => table.grown(more).is_some(),
            Store::Bitmap { numbers: None, .. } | Store::Compact { numbers: None, .. } | Store::Runs(_) => false,
        }
    }

    /// Makes room for `more` keys, which [`Self::insert`] then takes, or moves the keys of
    /// `states`, all it holds, to files where that would pass the budget
    pub(crate) fn reserve<P: Spec>(&mut self, pool: Option<&mut Pool<'_>>, states: &Discovered<P>, more: u64) -> Result<(), IndexStop> {
        if more == 0 {
            return Ok(());
        }
        let peak = match &self.store {
            Store::Bitmap { bits, numbers } => bits.bytes() + numbers.as_ref().map_or(0, |n| n.peak(more)),
            Store::Compact { set, numbers } => set.g.bytes() + numbers.as_ref().map_or(0, |n| n.peak(more)),
            Store::Narrow(table) => table.peak(more),
            Store::Wide(table) => table.peak(more),
            Store::Runs(_) => return Ok(()),
        };
        if self.spill.as_ref().is_some_and(|cfg| peak >= cfg.ram) {
            return self.move_to_files(states);
        }
        match &mut self.store {
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => table.make_room::<P>(more, pool)?,
            Store::Wide(table) => table.make_room::<P>(more, pool)?,
            Store::Bitmap { numbers: None, .. } | Store::Compact { numbers: None, .. } | Store::Runs(_) => {}
        }
        Ok(())
    }

    /// Moves the store to files where it has a directory for them, for one that could not take
    /// every key of `states`. A stop where it has none
    pub(crate) fn overflowed<P: Spec>(&mut self, states: &Discovered<P>, full: CapacityKind) -> Result<(), IndexStop> {
        if self.spill.is_some() && matches!(self.store, Store::Compact { .. }) { self.move_to_files(states) } else { Err(IndexStop::Full(full)) }
    }

    /// Reads the keys back off the states, so that both forms are never held at once
    fn move_to_files<P: Spec>(&mut self, states: &Discovered<P>) -> Result<(), IndexStop> {
        let cfg = self.spill.as_ref().ok_or_else(|| eyre!("a store with no directory moved to files"))?;
        self.store = Store::Runs(Box::new(DiscoveryRuns::new(cfg)?));
        for (id, state) in states.range(0..states.len()).enumerate() {
            let key = self.key::<P>(&state?);
            let Store::Runs(runs) = &mut self.store else { unreachable!("just set") };
            runs.insert(key, id as u64)?;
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
    fn limit(&self, id: u64) -> Option<CapacityKind> {
        let passed = |limit: Option<u64>, start: u64| limit.is_some_and(|n| id - start >= n);
        if passed(self.limits.total, 0) || passed(self.limits.level, self.level_start) || passed(self.limits.row, self.row_start) {
            return Some(CapacityKind::TableFull);
        }
        passed(self.limits.frontier, self.level_start).then_some(CapacityKind::FrontierFull)
    }

    /// Whether `state` is new, on the only thread that uses the store. The caller appends a new
    /// state to `states` before it admits another
    pub(crate) fn admit<P: Spec>(&mut self, states: &Discovered<P>, state: &P::St) -> Result<Admitted, IndexStop> {
        let key = self.key::<P>(state);
        let id = states.len() as u64;
        if let Keying::Dense(dense) = self.keying
            && !dense.fingerprints(state.as_ref()[0], P::fp(state).lo())
        {
            return Err(IndexStop::Error(eyre!("invalid dense key")));
        }
        let mut known = None;
        self.look::<P>(&[key], &mut FindScratch::default(), |_, found| known = found)?;
        if let Some(discovery) = known {
            return Ok(Admitted::Repeat(discovery));
        }
        self.reserve::<P>(None, states, 1)?;
        if !self.files() {
            match self.insert::<P>(key, id) {
                Ok(()) => self.added(1),
                Err(full) => self.overflowed(states, full)?,
            }
        }
        if let Store::Runs(runs) = &mut self.store {
            runs.insert(key, id)?;
        }
        match self.limit(id) {
            Some(full) => Err(IndexStop::Full(full)),
            None => Ok(Admitted::New),
        }
    }

    /// The discovery that holds `key`, None where the store keeps no numbers
    pub(crate) fn find<P: Spec>(&self, key: Fp128) -> Result<Option<u64>> {
        let mut known = None;
        self.look::<P>(&[key], &mut FindScratch::default(), |_, found| known = found)?;
        Ok(known.flatten())
    }

    /// Counts keys [`Self::insert`] added since the last call
    pub(crate) fn added(&mut self, n: u64) {
        match &mut self.store {
            Store::Narrow(table) | Store::Bitmap { numbers: Some(table), .. } | Store::Compact { numbers: Some(table), .. } => table.len += n,
            Store::Wide(table) => table.len += n,
            Store::Bitmap { numbers: None, .. } | Store::Compact { numbers: None, .. } | Store::Runs(_) => {}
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
        fn hashed<P: Spec, K: FpKey>(table: &mut Hashed<K>, key: K) -> Entered {
            if table.room() == 0 {
                return if table.find::<P>(key).is_some() { Entered::Repeat } else { Entered::NoRoom };
            }
            match table.keys.insert::<P>(key) {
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
            Store::Narrow(table) => hashed::<P, _>(table, P::fp(state).lo()),
            Store::Wide(table) => hashed::<P, _>(table, Wide::<P>::fp(state)),
            Store::Compact { .. } | Store::Runs(_) => Entered::NoRoom,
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
                Store::Compact { .. } | Store::Runs(_) => unreachable!("checker error: a store that takes no key back"),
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
}
