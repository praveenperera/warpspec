//! The visited index a claimed search moves to files: each key beside the number of the
//! discovery it stands for, in sorted runs

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};

use eyre::{Result, eyre};

use super::pio::FileExt;
use super::{Config, FENCE, MIN_PIECE, Store, as_bytes, as_bytes_mut};
use crate::fp::Fp128;

/// A key and its discovery number
type Entry = (Fp128, u64);
const WORDS: usize = 3;
const BYTES: u64 = WORDS as u64 * 8;
/// Bytes a buffered entry takes with its share of a tree node
const BUFFERED: u64 = 48;
/// Entries a merge reads or writes at once
const BLOCK: u64 = 1 << 14;

enum Place {
    Ram(Vec<Entry>),
    /// A file and the key of every `FENCE`th entry
    File { file: File, fence: Vec<Fp128> },
}

/// Entries in ascending order of their keys, no two of which are equal in any run
struct Run {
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

    fn find(&self, key: Fp128, words: &mut Vec<u64>, block: &mut Vec<Entry>) -> Result<Option<u64>> {
        let entries = match &self.at {
            Place::Ram(entries) => entries.as_slice(),
            Place::File { fence, .. } => {
                let Some(at) = fence.partition_point(|first| *first <= key).checked_sub(1) else {
                    return Ok(None);
                };
                let from = (at * FENCE) as u64;
                self.read(from, (self.len - from).min(FENCE as u64) as usize, words, block)?;
                block.as_slice()
            }
        };
        Ok(entries.binary_search_by_key(&key, |e| e.0).ok().map(|i| entries[i].1))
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

/// Discovery numbers by key, in runs of which the newest and smallest are looked up first
pub struct DiscoveryRuns {
    // files close before the store removes its directory
    runs: Vec<Run>,
    store: Store,
    pending: BTreeMap<Fp128, u64>,
    /// Entries `pending` holds before it becomes a run
    buffered: usize,
    words: Vec<u64>,
    block: Vec<Entry>,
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
            words: Vec::new(),
            block: Vec::new(),
        })
    }

    /// Buffered batches flushed and runs written to files, including merges
    pub fn run_counts(&self) -> (u64, u64) {
        (self.store.stats.flushes, self.store.stats.file_runs)
    }

    /// The discovery `key` stands for
    pub fn find(&mut self, key: Fp128) -> Result<Option<u64>> {
        if let Some(&id) = self.pending.get(&key) {
            return Ok(Some(id));
        }
        for run in self.runs.iter().rev() {
            if let Some(id) = run.find(key, &mut self.words, &mut self.block)? {
                return Ok(Some(id));
            }
        }
        Ok(None)
    }

    /// The discovery `key` stands for, or None where it is new and now stands for `next`
    pub fn admit(&mut self, key: Fp128, next: u64) -> Result<Option<u64>> {
        let known = self.find(key)?;
        if known.is_none() {
            self.insert(key, next)?;
        }
        Ok(known)
    }

    /// Add `key`, which the index does not hold
    pub fn insert(&mut self, key: Fp128, id: u64) -> Result<()> {
        if self.pending.len() >= self.buffered {
            self.flush()?;
        }
        self.pending.insert(key, id);
        Ok(())
    }

    fn flush(&mut self) -> Result<()> {
        let entries = std::mem::take(&mut self.pending);
        let mut writer = self.writer(entries.len() as u64)?;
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
        Ok(match writer {
            Writer::Ram(entries) => Run { len: entries.len() as u64, at: Place::Ram(entries) },
            Writer::File { file, mut out, fence, len } => {
                out.flush()?;
                self.store.stats.file_runs += 1;
                self.store.stats.bytes_written += len * BYTES;
                Run { len, at: Place::File { file, fence } }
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

    #[test]
    fn wide_keys_keep_their_original_ids_across_merges() {
        // three low words, so only the high words tell most keys apart
        let key = |id: u64| Fp128 { lo: id % 3 + 1, hi: id.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1 };
        const N: u64 = 20_000;
        for ram in [0, 1 << 20, 1 << 30] {
            let dir = std::env::temp_dir().join(format!("warpspec-discoveries-{ram}-{}", std::process::id()));
            let mut runs = DiscoveryRuns::new(&Config { dir: dir.clone(), ram }).unwrap();
            for id in 0..N {
                assert_eq!(runs.admit(key(id * 2), id).unwrap(), None);
                assert_eq!(runs.admit(key(id * 2), N).unwrap(), Some(id));
            }
            let (flushes, file_runs) = runs.run_counts();
            assert_eq!(flushes > 0, ram < 1 << 30);
            assert_eq!(file_runs > 0, ram == 0);
            for id in (0..N).rev() {
                assert_eq!(runs.find(key(id * 2)).unwrap(), Some(id));
                assert_eq!(runs.find(key(id * 2 + 1)).unwrap(), None);
            }
            let held: u64 = runs.runs.iter().map(Run::bytes).sum();
            assert_eq!(runs.store.used, held);
            drop(runs);
            assert_eq!(dir.read_dir().unwrap().count(), 0);
            std::fs::remove_dir(dir).unwrap();
        }
    }
}
