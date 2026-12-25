//! The visited index a claimed search moves to files: each key beside the number of the
//! discovery it stands for, in sorted runs

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};

use eyre::{Result, ensure, eyre};

use super::pio::FileExt;
use super::{Config, MIN_PIECE, Store, as_bytes, as_bytes_mut};
use crate::fp::Fp128;

/// A key and its discovery number
pub type Entry = (Fp128, u64);
const WORDS: usize = 3;
const BYTES: u64 = WORDS as u64 * 8;
/// Bytes a buffered entry takes with its share of a tree node
const BUFFERED: u64 = 48;
/// Entries from one fence key to the next, which a look-up reads. Look-ups are the most of what
/// a search past its budget does, so a block is no larger than a few pages
const FENCE: usize = 128;
/// Entries a merge reads or writes at once
const BLOCK: u64 = 1 << 14;

enum Place {
    Ram(Vec<Entry>),
    /// A file and the key of every `FENCE`th entry
    File { file: File, fence: Vec<Fp128> },
}

/// Entries in ascending order of their keys, no two of which are equal in any run
struct Run {
    /// Tells its blocks apart from those of a run merged away
    serial: u64,
    len: u64,
    at: Place,
}

impl Run {
    /// The host memory it holds
    fn bytes(&self) -> u64 {
        match &self.at {
            Place::Ram(entries) => entries.len() as u64 * BYTES,
            Place::File { fence, .. } => fence.len() as u64 * 16,
        }
    }

    /// Fill `out` with the `n` entries from `at`
    fn read(&self, at: u64, n: usize, words: &mut Vec<u64>, out: &mut Vec<Entry>) -> Result<()> {
        out.clear();
        match &self.at {
            Place::Ram(entries) => out.extend_from_slice(&entries[at as usize..][..n]),
            Place::File { file, .. } => {
                words.resize(n * WORDS, 0);
                file.read_exact_at(as_bytes_mut(words), at * BYTES)?;
                out.extend(words.as_chunks::<WORDS>().0.iter().map(|&[lo, hi, id]| (Fp128 { lo, hi }, id)));
            }
        }
        Ok(())
    }

    fn find(&self, key: Fp128, scratch: &mut FindScratch) -> Result<Option<u64>> {
        let (file, fence) = match &self.at {
            Place::Ram(entries) => return Ok(entries.binary_search_by_key(&key, |e| e.0).ok().map(|i| entries[i].1)),
            Place::File { file, fence } => (file, fence),
        };
        let Some(at) = fence.partition_point(|first| *first <= key).checked_sub(1) else {
            return Ok(None);
        };
        let block = Some((self.serial, at));
        if scratch.block != block {
            // a read that fails leaves no block
            scratch.block = None;
            let from = (at * FENCE) as u64;
            scratch.words.resize((self.len - from).min(FENCE as u64) as usize * WORDS, 0);
            file.read_exact_at(as_bytes_mut(&mut scratch.words), from * BYTES)?;
            scratch.block = block;
        }
        let entries = scratch.words.as_chunks::<WORDS>().0;
        Ok(entries.binary_search_by_key(&key, |&[lo, hi, _]| Fp128 { lo, hi }).ok().map(|i| entries[i][2]))
    }
}

/// A run's entries in order
struct Reader<'a> {
    run: &'a Run,
    at: u64,
    words: Vec<u64>,
    block: Vec<Entry>,
    i: usize,
}

impl<'a> Reader<'a> {
    fn new(run: &'a Run) -> Self {
        Self { run, at: 0, words: Vec::new(), block: Vec::new(), i: 0 }
    }

    fn next(&mut self) -> Result<Option<Entry>> {
        if self.i == self.block.len() {
            let n = (self.run.len - self.at).min(BLOCK) as usize;
            self.run.read(self.at, n, &mut self.words, &mut self.block)?;
            self.at += n as u64;
            self.i = 0;
        }
        let entry = self.block.get(self.i).copied();
        self.i += 1;
        Ok(entry)
    }
}

/// The block of entries one thread read last while it looks keys up
#[derive(Default)]
pub struct FindScratch {
    words: Vec<u64>,
    /// Which run's block `words` holds
    block: Option<(u64, usize)>,
}

/// Discovery numbers by key, in runs of which the newest and smallest are looked up first
pub struct DiscoveryRuns {
    // files close before the store removes its directory
    runs: Vec<Run>,
    store: Store,
    pending: BTreeMap<Fp128, u64>,
    /// Entries `pending` holds before it becomes a run
    buffered: usize,
    /// Runs made so far
    serial: u64,
}

impl DiscoveryRuns {
    /// An empty index that keeps about `cfg.ram` bytes in memory, its entries past that in
    /// files under `cfg.dir`
    pub fn new(cfg: &Config) -> Result<Self> {
        let buffered = (cfg.ram / 4 / BUFFERED).clamp(FENCE as u64, 16 * MIN_PIECE);
        let runs = Config { dir: cfg.dir.clone(), ram: cfg.ram.saturating_sub(buffered * BUFFERED) };
        Ok(Self {
            runs: Vec::new(),
            store: Store::new(&runs, 1)?,
            pending: BTreeMap::new(),
            buffered: buffered as usize,
            serial: 0,
        })
    }

    /// An empty index configured for streaming keys out of an in-memory store without exceeding
    /// the remaining host-memory headroom `transfer_ram`: sizes the staging buffer to a quarter
    /// of `transfer_ram` clamped to `FENCE..=4096` entries (~6 KiB..192 KiB) and sends runs
    /// beyond `transfer_ram` straight to disk. Call [`Self::set_budget`] once the old store has
    /// been dropped
    pub fn new_for_transfer(dir: &std::path::Path, transfer_ram: u64) -> Result<Self> {
        let buffered = (transfer_ram / 4 / BUFFERED).clamp(FENCE as u64, 4096);
        let runs = Config { dir: dir.to_path_buf(), ram: transfer_ram.saturating_sub(buffered * BUFFERED) };
        Ok(Self {
            runs: Vec::new(),
            store: Store::new(&runs, 1)?,
            pending: BTreeMap::new(),
            buffered: buffered as usize,
            serial: 0,
        })
    }

    /// Restores the host-memory budget and staging threshold for future runs after the old
    /// in-memory store has been dropped
    pub fn set_budget(&mut self, ram: u64) {
        let buffered = (ram / 4 / BUFFERED).clamp(FENCE as u64, 16 * MIN_PIECE);
        self.buffered = buffered as usize;
        self.store.set_budget(ram.saturating_sub(buffered * BUFFERED));
    }

    /// Flushes any buffered entries into a sorted run immediately
    pub fn flush_pending(&mut self) -> Result<()> {
        if !self.pending.is_empty() {
            self.flush()?;
        }
        Ok(())
    }

    /// Buffered batches flushed and runs written to files, including merges
    pub fn run_counts(&self) -> (u64, u64) {
        (self.store.stats.flushes, self.store.stats.file_runs)
    }

    /// Visits every entry held by the index
    pub fn for_each(&self, mut f: impl FnMut(Entry) -> Result<()>) -> Result<()> {
        for (&key, &id) in &self.pending {
            f((key, id))?;
        }
        for run in &self.runs {
            let mut reader = Reader::new(run);
            while let Some(entry) = reader.next()? {
                f(entry)?;
            }
        }
        Ok(())
    }

    /// The discovery `key` stands for. Threads may look keys up at the same time, each with
    /// its own scratch
    pub fn find(&self, key: Fp128, scratch: &mut FindScratch) -> Result<Option<u64>> {
        if let Some(&id) = self.pending.get(&key) {
            return Ok(Some(id));
        }
        for run in self.runs.iter().rev() {
            if let Some(id) = run.find(key, scratch)? {
                return Ok(Some(id));
            }
        }
        Ok(None)
    }

    /// Tells `each` the discovery of every one of `keys` the index holds, by its place among
    /// them. They ascend, so each block of a run is read once however many of them it holds.
    /// Threads may look keys up at the same time
    pub fn find_sorted(&self, keys: &[Fp128], scratch: &mut FindScratch, mut each: impl FnMut(usize, u64)) -> Result<()> {
        ensure!(keys.is_sorted(), "keys looked up out of order");
        let mut left: Vec<usize> = Vec::with_capacity(keys.len());
        for (i, key) in keys.iter().enumerate() {
            match self.pending.get(key) {
                Some(&id) => each(i, id),
                None => left.push(i),
            }
        }
        // the oldest run is the largest, so it leaves the fewest to look up in the others
        for run in &self.runs {
            let mut kept = 0;
            for at in 0..left.len() {
                let i = left[at];
                match run.find(keys[i], scratch)? {
                    Some(id) => each(i, id),
                    None => {
                        left[kept] = i;
                        kept += 1;
                    }
                }
            }
            left.truncate(kept);
        }
        Ok(())
    }

    /// Add `key`, which the index does not hold
    pub fn insert(&mut self, key: Fp128, id: u64) -> Result<()> {
        if self.pending.len() >= self.buffered {
            self.flush()?;
        }
        self.pending.insert(key, id);
        Ok(())
    }

    /// Add `entries`, which ascend by key and none of which the index holds. They become one
    /// run with those buffered where the buffer has no room for them
    pub fn add_run(&mut self, entries: Vec<Entry>) -> Result<()> {
        ensure!(entries.is_sorted_by(|a, b| a.0 < b.0), "a run whose keys do not ascend");
        if self.pending.len() + entries.len() <= self.buffered {
            self.pending.extend(entries);
            return Ok(());
        }
        let mut buffered = std::mem::take(&mut self.pending).into_iter().peekable();
        let mut added = entries.into_iter().peekable();
        let len = buffered.len() + added.len();
        self.write_run(len, std::iter::from_fn(|| match (buffered.peek(), added.peek()) {
            (Some(a), Some(b)) if a.0 < b.0 => buffered.next(),
            (Some(_), None) => buffered.next(),
            _ => added.next(),
        }))
    }

    fn flush(&mut self) -> Result<()> {
        let entries = std::mem::take(&mut self.pending);
        self.write_run(entries.len(), entries)
    }

    fn write_run(&mut self, len: usize, entries: impl IntoIterator<Item = Entry>) -> Result<()> {
        let mut writer = self.writer(len as u64)?;
        for entry in entries {
            writer.push(entry)?;
        }
        let run = self.finish(writer)?;
        self.runs.push(run);
        self.store.stats.flushes = self.store.stats.flushes.saturating_add(1);
        // as the tier merges its fingerprint runs, which leaves O(log n) of them
        while let [.., a, b] = self.runs.as_slice()
            && b.len.saturating_mul(2) >= a.len
        {
            let merged = self.merge(self.runs.len() - 2)?;
            self.runs.push(merged);
        }
        Ok(())
    }

    /// One run of the entries of the last two, which are runs `at` and `at + 1`
    fn merge(&mut self, at: usize) -> Result<Run> {
        let parts = self.runs.split_off(at);
        let [a, b] = parts.as_slice() else {
            return Err(eyre!("a merge of {} runs", parts.len()));
        };
        self.store.stats.merges += 1;
        let mut writer = self.writer(a.len + b.len)?;
        let (mut from_a, mut from_b) = (Reader::new(a), Reader::new(b));
        let (mut x, mut y) = (from_a.next()?, from_b.next()?);
        loop {
            match (x, y) {
                (Some(p), q) if q.is_none_or(|q| p.0 < q.0) => {
                    writer.push(p)?;
                    x = from_a.next()?;
                }
                (_, Some(q)) => {
                    writer.push(q)?;
                    y = from_b.next()?;
                }
                (_, None) => break,
            }
        }
        let merged = self.finish(writer)?;
        self.store.used -= a.bytes() + b.bytes();
        Ok(merged)
    }

    /// Where a run of `len` entries goes: host memory while the budget allows
    fn writer(&mut self, len: u64) -> Result<Writer> {
        if self.store.reserve(len.saturating_mul(BYTES)) {
            return Ok(Writer::Ram(Vec::with_capacity(len as usize)));
        }
        let file = self.store.file()?;
        let fence = len.div_ceil(FENCE as u64);
        self.store.used += fence * 16;
        let out = BufWriter::with_capacity(1 << 18, file.try_clone()?);
        Ok(Writer::File { file, out, fence: Vec::with_capacity(fence as usize), len: 0 })
    }

    fn finish(&mut self, writer: Writer) -> Result<Run> {
        self.serial += 1;
        let serial = self.serial;
        Ok(match writer {
            Writer::Ram(entries) => Run { serial, len: entries.len() as u64, at: Place::Ram(entries) },
            Writer::File { file, mut out, fence, len } => {
                out.flush()?;
                self.store.stats.file_runs += 1;
                self.store.stats.bytes_written += len * BYTES;
                Run { serial, len, at: Place::File { file, fence } }
            }
        })
    }
}

enum Writer {
    Ram(Vec<Entry>),
    File { file: File, out: BufWriter<File>, fence: Vec<Fp128>, len: u64 },
}

impl Writer {
    /// Appends an entry whose key is greater than every one before it
    fn push(&mut self, entry: Entry) -> Result<()> {
        match self {
            Self::Ram(entries) => entries.push(entry),
            Self::File { out, fence, len, .. } => {
                let (key, id) = entry;
                if *len % FENCE as u64 == 0 {
                    fence.push(key);
                }
                out.write_all(as_bytes(&[key.lo, key.hi, id]))?;
                *len += 1;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The index's entry for `key`, added as `next` where it is new
    fn admit(runs: &mut DiscoveryRuns, key: Fp128, next: u64) -> Option<u64> {
        let known = runs.find(key, &mut FindScratch::default()).unwrap();
        if known.is_none() {
            runs.insert(key, next).unwrap();
        }
        known
    }

    #[test]
    fn wide_keys_keep_their_original_ids_across_merges() {
        // three low words, so only the high words tell most keys apart
        let key = |id: u64| Fp128 { lo: id % 3 + 1, hi: id.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1 };
        const N: u64 = 20_000;
        for (ram, batch, files) in [
            (0, 1, true),
            (1 << 20, 1, false),
            (1 << 30, 1, false),
            (0, 700, true),
            (1_500_000, 700, false),
            // the last merge holds both of its runs and what it makes of them
            (1 << 20, 700, true),
            (1 << 20, 5_000, true),
            (1 << 30, 700, false),
        ] {
            let dir = std::env::temp_dir().join(format!("warpspec-discoveries-{ram}-{batch}-{}", std::process::id()));
            let mut runs = DiscoveryRuns::new(&Config { dir: dir.clone(), ram }).unwrap();
            if batch == 1 {
                for id in 0..N {
                    assert_eq!(admit(&mut runs, key(id * 2), id), None);
                    assert_eq!(admit(&mut runs, key(id * 2), N), Some(id));
                }
            } else {
                // batches beside single entries, as a search adds them
                for from in (0..N).step_by(batch) {
                    runs.insert(key(from * 2), from).unwrap();
                    let mut entries: Vec<_> = (from + 1..N.min(from + batch as u64)).map(|id| (key(id * 2), id)).collect();
                    entries.sort_unstable();
                    runs.add_run(entries).unwrap();
                }
            }
            let (flushes, file_runs) = runs.run_counts();
            assert_eq!(flushes > 0, ram < 1 << 30);
            assert_eq!(file_runs > 0, files);
            std::thread::scope(|scope| {
                for first in 0..2 {
                    let runs = &runs;
                    scope.spawn(move || {
                        let mut scratch = FindScratch::default();
                        for id in (first..N).step_by(2) {
                            assert_eq!(runs.find(key(id * 2), &mut scratch).unwrap(), Some(id));
                            assert_eq!(runs.find(key(id * 2 + 1), &mut scratch).unwrap(), None);
                        }
                        // every key held beside one that is not
                        let mut ids: Vec<u64> = (first..2 * N).step_by(2).flat_map(|id| [id, id + 1]).collect();
                        ids.sort_unstable_by_key(|&id| key(id));
                        ids.dedup();
                        let keys: Vec<_> = ids.iter().map(|&id| key(id)).collect();
                        let mut found = vec![None; ids.len()];
                        runs.find_sorted(&keys, &mut scratch, |i, id| assert_eq!(found[i].replace(id), None)).unwrap();
                        for (id, found) in ids.into_iter().zip(found) {
                            assert_eq!(found, (id % 2 == 0 && id < 2 * N).then_some(id / 2));
                        }
                    });
                }
            });
            let held: u64 = runs.runs.iter().map(Run::bytes).sum();
            assert_eq!(runs.store.used, held);
            drop(runs);
            assert_eq!(dir.read_dir().unwrap().count(), 0);
            std::fs::remove_dir(dir).unwrap();
        }
    }

    #[test]
    fn a_batch_out_of_order_is_refused() {
        let dir = std::env::temp_dir().join(format!("warpspec-discoveries-order-{}", std::process::id()));
        let mut runs = DiscoveryRuns::new(&Config { dir: dir.clone(), ram: 0 }).unwrap();
        let key = |lo| Fp128 { lo, hi: 0 };
        for entries in [vec![(key(2), 0), (key(1), 1)], vec![(key(1), 0), (key(1), 1)]] {
            assert!(runs.add_run(entries).is_err());
        }
        assert!(runs.find_sorted(&[key(2), key(1)], &mut FindScratch::default(), |_, _| ()).is_err());
        drop(runs);
        std::fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn transfer_staging_floor_is_monotonic_at_tiny_headroom() {
        let dir = std::env::temp_dir().join(format!("warpspec-discoveries-transfer-{}", std::process::id()));
        let mut prev = 0usize;
        for headroom in [0u64, 1024, 4096, 65536, 1 << 20, 1 << 30] {
            let runs = DiscoveryRuns::new_for_transfer(&dir, headroom).unwrap();
            assert!(runs.buffered >= FENCE, "headroom={headroom} buffered={}", runs.buffered);
            assert!(runs.buffered <= 4096, "headroom={headroom} buffered={}", runs.buffered);
            assert!(runs.buffered >= prev, "non-monotonic at headroom={headroom}: {} < {prev}", runs.buffered);
            prev = runs.buffered;
            drop(runs);
        }
        assert_eq!(DiscoveryRuns::new_for_transfer(&dir, 0).unwrap().buffered, FENCE);
        let _ = std::fs::remove_dir(dir);
    }
}
