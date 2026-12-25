//! The visited index a claimed search moves to files: each key beside the number of the
//! discovery it stands for, in sorted runs

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};

use eyre::{Result, ensure};

use super::pio::FileExt;
use super::{Config, MIN_PIECE, Store, as_bytes, as_bytes_mut};
use crate::fp::Fp128;

/// A key and its discovery number
pub type Entry = (Fp128, u64);
const WORDS: usize = 3;
const BYTES: u64 = WORDS as u64 * 8;
/// Bytes a buffered entry takes with its share of a tree node
const BUFFERED: u64 = 48;
/// Entries from one fence key to the next, which a look-up reads (3 KiB)
const FENCE: usize = 128;
/// Most consecutive fence blocks one sorted-batch file look-up reads at once (~192 KiB)
const READ_BLOCKS: usize = 64;
/// Unreferenced fence blocks bridged when no Bloom filter narrows the batch
const GAP_BLOCKS: usize = 2;
/// Runs merged together at one tier to keep write amplification and run count low
const FAN_IN: usize = 4;
/// Entries a merge reads or writes at once
const BLOCK: u64 = 1 << 14;

/// Splitmix64 finalizer for uniformly mixing synthetic or narrow fingerprint keys
#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Register-blocked Bloom filter (5 probes in one 64-bit word) sized within the RAM budget
#[derive(Default)]
struct Bloom {
    words: Vec<u64>,
}

impl Bloom {
    fn bytes_for(len: u64, bits_per_key: u64) -> u64 {
        len.saturating_mul(bits_per_key)
            .div_ceil(64)
            .max(1)
            .saturating_mul(8)
    }

    fn new(bytes: u64) -> Self {
        Self { words: vec![0u64; (bytes / 8) as usize] }
    }

    #[inline]
    fn bytes(&self) -> u64 {
        self.words.len() as u64 * 8
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    #[inline]
    fn probe(key: Fp128, n_words: usize) -> (usize, u64) {
        let h1 = mix64(key.lo ^ key.hi.rotate_left(29));
        let h2 = mix64(key.hi ^ h1.rotate_left(31));
        let word = ((u128::from(h1) * n_words as u128) >> 64) as usize;
        let mask = (1u64 << (h2 & 63))
            | (1u64 << ((h2 >> 6) & 63))
            | (1u64 << ((h2 >> 12) & 63))
            | (1u64 << ((h2 >> 18) & 63))
            | (1u64 << ((h2 >> 24) & 63));
        (word, mask)
    }

    #[inline]
    fn insert(&mut self, key: Fp128) {
        if !self.words.is_empty() {
            let (word, mask) = Self::probe(key, self.words.len());
            self.words[word] |= mask;
        }
    }

    #[inline]
    fn may_contain(&self, key: Fp128) -> bool {
        if self.words.is_empty() {
            return true;
        }
        let (word, mask) = Self::probe(key, self.words.len());
        (self.words[word] & mask) == mask
    }
}

enum Place {
    Ram(Vec<Entry>),
    /// A file, the key of every `FENCE`th entry, and an optional budget-bounded Bloom filter
    File { file: File, fence: Vec<Fp128>, bloom: Bloom },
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
            Place::File { fence, bloom, .. } => fence.len() as u64 * 16 + bloom.bytes(),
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
        let (file, fence, bloom) = match &self.at {
            Place::Ram(entries) => return Ok(entries.binary_search_by_key(&key, |e| e.0).ok().map(|i| entries[i].1)),
            Place::File { file, fence, bloom } => (file, fence, bloom),
        };
        if !bloom.may_contain(key) {
            return Ok(None);
        }
        let Some(at) = fence.partition_point(|first| *first <= key).checked_sub(1) else {
            return Ok(None);
        };
        let from = (at * FENCE) as u64;
        let count = (self.len - from).min(FENCE as u64);
        let entries = scratch.load(file, self.serial, from, count)?;
        Ok(entries.binary_search_by_key(&key, |&[lo, hi, _]| Fp128 { lo, hi }).ok().map(|i| entries[i][2]))
    }

    /// Looks up every ascending `keys[left[..]]` in this run, invoking `each` for hits and
    /// compacting misses in place in `left`
    fn find_sorted(
        &self,
        keys: &[Fp128],
        left: &mut Vec<usize>,
        scratch: &mut FindScratch,
        each: &mut impl FnMut(usize, u64),
    ) -> Result<()> {
        if left.is_empty() || self.len == 0 {
            return Ok(());
        }
        match &self.at {
            Place::Ram(entries) => {
                find_sorted_slice(entries, keys, left, each);
                Ok(())
            }
            Place::File { file, fence, bloom } => {
                let first_key = fence[0];
                scratch.candidates.clear();
                if bloom.is_empty() {
                    for (pos, &i) in left.iter().enumerate() {
                        if keys[i] >= first_key {
                            scratch.candidates.push(pos);
                        }
                    }
                } else {
                    for (pos, &i) in left.iter().enumerate() {
                        let k = keys[i];
                        if k >= first_key && bloom.may_contain(k) {
                            scratch.candidates.push(pos);
                        }
                    }
                }
                if scratch.candidates.is_empty() {
                    return Ok(());
                }
                // with a Bloom filter, remaining candidates are sparse so avoid reading skipped blocks
                let gap_blocks = if bloom.is_empty() { GAP_BLOCKS } else { 0 };
                let mut any_hit = false;
                let mut fence_lo = 0usize;
                let mut c = 0usize;
                let n_cand = scratch.candidates.len();
                while c < n_cand {
                    let key = keys[left[scratch.candidates[c]]];
                    let next_block = gallop_fence(fence, fence_lo, key);
                    let b = next_block - 1;
                    let mut end = b + 1;
                    let mut batch_end = c + 1;
                    while batch_end < n_cand {
                        let next_key = keys[left[scratch.candidates[batch_end]]];
                        if end == fence.len() || next_key < fence[end] {
                            batch_end += 1;
                            continue;
                        }
                        let mut nb = end;
                        while nb + 1 < fence.len()
                            && nb - b < READ_BLOCKS
                            && nb - end <= gap_blocks
                            && fence[nb + 1] <= next_key
                        {
                            nb += 1;
                        }
                        if nb - b < READ_BLOCKS
                            && nb - end <= gap_blocks
                            && (nb + 1 == fence.len() || next_key < fence[nb + 1])
                        {
                            end = nb + 1;
                            batch_end += 1;
                        } else {
                            break;
                        }
                    }
                    let lo = (b * FENCE) as u64;
                    let hi = ((end * FENCE) as u64).min(self.len);
                    let entries = load_window(&mut scratch.words, &mut scratch.span, file, self.serial, lo, hi - lo)?;
                    let mut at = 0usize;
                    for &left_pos in &scratch.candidates[c..batch_end] {
                        let i = left[left_pos];
                        let k = keys[i];
                        at = gallop_words(entries, at, k);
                        if entries.get(at).is_some_and(|&[lo, hi, _]| Fp128 { lo, hi } == k) {
                            each(i, entries[at][2]);
                            left[left_pos] = usize::MAX;
                            any_hit = true;
                        }
                    }
                    fence_lo = end.min(fence.len() - 1);
                    c = batch_end;
                }
                if any_hit {
                    left.retain(|&i| i != usize::MAX);
                }
                Ok(())
            }
        }
    }
}

/// Looks up ascending `keys[left[..]]` in a sorted in-memory slice, invoking `each` for
/// hits and compacting misses in place in `left`
fn find_sorted_slice(
    entries: &[Entry],
    keys: &[Fp128],
    left: &mut Vec<usize>,
    each: &mut impl FnMut(usize, u64),
) {
    if entries.is_empty() || left.is_empty() {
        return;
    }
    let first = entries[0].0;
    let last = entries[entries.len() - 1].0;
    let mut at = 0usize;
    let mut kept = 0usize;
    for pos in 0..left.len() {
        let i = left[pos];
        let key = keys[i];
        if key < first {
            left[kept] = i;
            kept += 1;
            continue;
        }
        if key > last {
            let rem = left.len() - pos;
            left.copy_within(pos.., kept);
            kept += rem;
            break;
        }
        at = gallop_entries(entries, at, key);
        if entries.get(at).is_some_and(|e| e.0 == key) {
            each(i, entries[at].1);
        } else {
            left[kept] = i;
            kept += 1;
        }
    }
    left.truncate(kept);
}

/// First index at or after `from` with entry key >= `target`
fn gallop_entries(entries: &[Entry], from: usize, target: Fp128) -> usize {
    let (mut lo, mut hi, mut step) = (from, from, 1usize);
    while hi < entries.len() && entries[hi].0 < target {
        lo = hi + 1;
        hi = hi.saturating_add(step);
        step = step.saturating_mul(2);
    }
    let hi = hi.min(entries.len());
    lo + entries[lo..hi].partition_point(|e| e.0 < target)
}

/// First index at or after `from` with word-triple key >= `target`
fn gallop_words(entries: &[[u64; WORDS]], from: usize, target: Fp128) -> usize {
    let (mut lo, mut hi, mut step) = (from, from, 1usize);
    while hi < entries.len() && Fp128::from_words(entries[hi]) < target {
        lo = hi + 1;
        hi = hi.saturating_add(step);
        step = step.saturating_mul(2);
    }
    let hi = hi.min(entries.len());
    lo + entries[lo..hi].partition_point(|&e| Fp128::from_words(e) < target)
}

/// First index at or after `from` with fence key > `target`
fn gallop_fence(fence: &[Fp128], from: usize, target: Fp128) -> usize {
    let (mut lo, mut hi, mut step) = (from, from, 1usize);
    while hi < fence.len() && fence[hi] <= target {
        lo = hi + 1;
        hi = hi.saturating_add(step);
        step = step.saturating_mul(2);
    }
    let hi = hi.min(fence.len());
    lo + fence[lo..hi].partition_point(|first| *first <= target)
}

impl Fp128 {
    #[inline]
    fn from_words(w: [u64; WORDS]) -> Self {
        Self { lo: w[0], hi: w[1] }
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

/// The blocks of entries one thread read last while it looks keys up
#[derive(Default)]
pub struct FindScratch {
    words: Vec<u64>,
    /// Which run and starting entry offset `words` holds
    span: Option<(u64, u64)>,
    /// Reusable buffer of candidate indices during sorted-batch lookups
    candidates: Vec<usize>,
}

impl FindScratch {
    /// Returns the `[from, from + count)` entry slice for `serial`, reusing the cached read
    /// window when it already covers that range
    fn load(&mut self, file: &File, serial: u64, from: u64, count: u64) -> Result<&[[u64; WORDS]]> {
        load_window(&mut self.words, &mut self.span, file, serial, from, count)
    }
}

fn load_window<'a>(
    words: &'a mut Vec<u64>,
    span: &mut Option<(u64, u64)>,
    file: &File,
    serial: u64,
    from: u64,
    count: u64,
) -> Result<&'a [[u64; WORDS]]> {
    let cached = span.and_then(|(s, base)| {
        let len = (words.len() / WORDS) as u64;
        (s == serial && base <= from && from.saturating_add(count) <= base.saturating_add(len))
            .then(|| (from - base) as usize)
    });
    if let Some(offset) = cached {
        return Ok(&words.as_chunks::<WORDS>().0[offset..offset + count as usize]);
    }
    // a read that fails leaves no cached window
    *span = None;
    words.resize(count as usize * WORDS, 0);
    file.read_exact_at(as_bytes_mut(words), from * BYTES)?;
    *span = Some((serial, from));
    Ok(words.as_chunks::<WORDS>().0)
}

/// Discovery numbers by key, in runs of which the newest and smallest are looked up first
pub struct DiscoveryRuns {
    // files close before the store removes its directory
    runs: Vec<Run>,
    store: Store,
    /// Single-key inserts waiting to be flushed
    pending: BTreeMap<Fp128, u64>,
    /// Size-tiered sorted batches waiting to be flushed without B-tree node overhead
    pending_runs: Vec<Vec<Entry>>,
    /// Total entries held across `pending_runs`
    pending_sorted_len: usize,
    /// Entries buffered in memory before becoming a run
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
            pending_runs: Vec::new(),
            pending_sorted_len: 0,
            buffered: buffered as usize,
            serial: 0,
        })
    }

    /// An empty index configured for streaming keys out of an in-memory store without exceeding
    /// the remaining host-memory headroom `transfer_ram`: sizes the staging buffer to a quarter
    /// of `transfer_ram` clamped to `FENCE..=4096` entries and sends runs beyond
    /// `transfer_ram` straight to disk. Call [`Self::set_budget`] once the old store has been
    /// dropped
    pub fn new_for_transfer(dir: &std::path::Path, transfer_ram: u64) -> Result<Self> {
        let buffered = (transfer_ram / 4 / BUFFERED).clamp(FENCE as u64, 4096);
        let runs = Config { dir: dir.to_path_buf(), ram: transfer_ram.saturating_sub(buffered * BUFFERED) };
        Ok(Self {
            runs: Vec::new(),
            store: Store::new(&runs, 1)?,
            pending: BTreeMap::new(),
            pending_runs: Vec::new(),
            pending_sorted_len: 0,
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

    fn pending_len(&self) -> usize {
        self.pending.len() + self.pending_sorted_len
    }

    /// Flushes any buffered entries into a sorted run immediately
    pub fn flush_pending(&mut self) -> Result<()> {
        if self.pending_len() > 0 {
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
        for run in &self.pending_runs {
            for &entry in run {
                f(entry)?;
            }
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
        for run in self.pending_runs.iter().rev() {
            if let Ok(i) = run.binary_search_by_key(&key, |e| e.0) {
                return Ok(Some(run[i].1));
            }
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
        if keys.is_empty() {
            return Ok(());
        }
        let mut left: Vec<usize> = Vec::with_capacity(keys.len());
        if self.pending.is_empty() {
            left.extend(0..keys.len());
        } else {
            for (i, &key) in keys.iter().enumerate() {
                if let Some(&id) = self.pending.get(&key) {
                    each(i, id);
                } else {
                    left.push(i);
                }
            }
        }
        for run in self.pending_runs.iter().rev() {
            find_sorted_slice(run, keys, &mut left, &mut each);
            if left.is_empty() {
                return Ok(());
            }
        }
        // check in-memory runs newest-first (zero I/O, catches recent BFS levels), then file runs newest-first
        for run in self.runs.iter().rev().filter(|r| matches!(r.at, Place::Ram(_))) {
            run.find_sorted(keys, &mut left, scratch, &mut each)?;
            if left.is_empty() {
                return Ok(());
            }
        }
        for run in self.runs.iter().rev().filter(|r| matches!(r.at, Place::File { .. })) {
            run.find_sorted(keys, &mut left, scratch, &mut each)?;
            if left.is_empty() {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Add `key`, which the index does not hold
    pub fn insert(&mut self, key: Fp128, id: u64) -> Result<()> {
        if self.pending_len() >= self.buffered {
            self.flush()?;
        }
        self.pending.insert(key, id);
        Ok(())
    }

    /// Streams `runs` and `pending` directly into a new RAM or file-backed run without
    /// materializing an intermediate combined vector
    fn stream_merge_runs(
        &mut self,
        runs: Vec<Vec<Entry>>,
        pending: BTreeMap<Fp128, u64>,
    ) -> Result<()> {
        let total: usize = pending.len() + runs.iter().map(Vec::len).sum::<usize>();
        if total == 0 {
            return Ok(());
        }
        let mut writer = self.writer(total as u64)?;
        let mut vec_iters: Vec<std::vec::IntoIter<Entry>> =
            runs.into_iter().filter(|r| !r.is_empty()).map(Vec::into_iter).collect();
        let mut vec_heads: Vec<Option<Entry>> = vec_iters.iter_mut().map(Iterator::next).collect();
        let mut map_iter = pending.into_iter();
        let mut map_head = map_iter.next();
        loop {
            let mut best_vec: Option<(usize, Entry)> = None;
            for (idx, head) in vec_heads.iter().enumerate() {
                if let Some(entry) = *head
                    && best_vec.is_none_or(|(_, cur)| entry.0 < cur.0)
                {
                    best_vec = Some((idx, entry));
                }
            }
            match (map_head, best_vec) {
                (Some(m), Some((_, v))) if m.0 < v.0 => {
                    writer.push(m)?;
                    map_head = map_iter.next();
                }
                (Some(m), None) => {
                    writer.push(m)?;
                    map_head = map_iter.next();
                }
                (_, Some((idx, v))) => {
                    writer.push(v)?;
                    vec_heads[idx] = vec_iters[idx].next();
                }
                (None, None) => break,
            }
        }
        let run = self.finish(writer)?;
        self.push_run(run)
    }

    /// Add `entries`, which ascend by key and none of which the index holds. They become one
    /// run with those buffered where the buffer has no room for them
    pub fn add_run(&mut self, entries: Vec<Entry>) -> Result<()> {
        ensure!(entries.is_sorted_by(|a, b| a.0 < b.0), "a run whose keys do not ascend");
        if entries.is_empty() {
            return Ok(());
        }
        if self.pending_len() + entries.len() <= self.buffered {
            self.pending_sorted_len += entries.len();
            self.pending_runs.push(entries);
            // maintain geometric size tiers (prev > 2 * last) for O(log N) runs and copies
            while self.pending_runs.len() >= 2 {
                let n = self.pending_runs.len();
                if self.pending_runs[n - 2].len() <= self.pending_runs[n - 1].len().saturating_mul(2) {
                    let last = self.pending_runs.pop().unwrap();
                    let prev = self.pending_runs.pop().unwrap();
                    self.pending_runs.push(merge_sorted_vecs(prev, last));
                } else {
                    break;
                }
            }
            return Ok(());
        }
        if self.pending.is_empty() && self.pending_sorted_len == 0 {
            return self.write_vec_run(entries);
        }
        let mut runs = std::mem::take(&mut self.pending_runs);
        self.pending_sorted_len = 0;
        runs.push(entries);
        let pending = std::mem::take(&mut self.pending);
        self.stream_merge_runs(runs, pending)
    }

    fn flush(&mut self) -> Result<()> {
        if self.pending_len() == 0 {
            return Ok(());
        }
        if self.pending.is_empty() && self.pending_runs.len() == 1 {
            let only = self.pending_runs.pop().unwrap();
            self.pending_sorted_len = 0;
            return self.write_vec_run(only);
        }
        let runs = std::mem::take(&mut self.pending_runs);
        self.pending_sorted_len = 0;
        let pending = std::mem::take(&mut self.pending);
        self.stream_merge_runs(runs, pending)
    }

    fn write_vec_run(&mut self, mut entries: Vec<Entry>) -> Result<()> {
        entries.shrink_to_fit();
        let len = entries.len() as u64;
        if self.store.reserve(len.saturating_mul(BYTES)) {
            self.serial += 1;
            let run = Run { serial: self.serial, len, at: Place::Ram(entries) };
            return self.push_run(run);
        }
        self.write_run(entries.len(), entries)
    }

    fn write_run(&mut self, len: usize, entries: impl IntoIterator<Item = Entry>) -> Result<()> {
        let mut writer = self.writer(len as u64)?;
        for entry in entries {
            writer.push(entry)?;
        }
        let run = self.finish(writer)?;
        self.push_run(run)
    }

    fn push_run(&mut self, run: Run) -> Result<()> {
        self.runs.push(run);
        self.store.stats.flushes = self.store.stats.flushes.saturating_add(1);
        loop {
            let mut merge_at = None;
            // merge adjacent in-memory runs eagerly (cheap memory copy, bounds run count)
            if let [.., a, b] = self.runs.as_slice()
                && matches!(a.at, Place::Ram(_))
                && matches!(b.at, Place::Ram(_))
                && b.len.saturating_mul(2) >= a.len
            {
                merge_at = Some(self.runs.len() - 2);
            }
            // batch file-backed merges to FAN_IN runs per tier to cut disk write amplification
            if merge_at.is_none() && self.runs.len() >= FAN_IN {
                let mut tail_sum = 0u64;
                for i in (0..self.runs.len()).rev() {
                    let count = self.runs.len() - i;
                    if count >= FAN_IN && tail_sum >= self.runs[i].len {
                        merge_at = Some(i);
                        break;
                    }
                    tail_sum = tail_sum.saturating_add(self.runs[i].len);
                }
            }
            if merge_at.is_none() && self.runs.len() >= FAN_IN * 2 {
                merge_at = Some(self.runs.len() - FAN_IN);
            }
            let Some(at) = merge_at else {
                break;
            };
            let merged = self.merge_from(at)?;
            self.runs.push(merged);
        }
        Ok(())
    }

    /// Merges `self.runs[at..]` into a single sorted run
    fn merge_from(&mut self, at: usize) -> Result<Run> {
        let mut parts = self.runs.split_off(at);
        ensure!(parts.len() >= 2, "a merge of {} runs", parts.len());
        self.store.stats.merges += 1;
        // release input Bloom filters before sizing the merged run's filter within the budget
        for run in &mut parts {
            if let Place::File { bloom, .. } = &mut run.at {
                let freed = bloom.bytes();
                *bloom = Bloom::default();
                self.store.used -= freed;
            }
        }
        let total: u64 = parts.iter().map(|r| r.len).sum();
        let mut writer = self.writer(total)?;
        if let [a, b] = parts.as_slice() {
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
        } else {
            let mut readers: Vec<Reader<'_>> = parts.iter().map(Reader::new).collect();
            let mut heads: Vec<Option<Entry>> = Vec::with_capacity(readers.len());
            for reader in &mut readers {
                heads.push(reader.next()?);
            }
            loop {
                let mut best: Option<(usize, Entry)> = None;
                for (idx, head) in heads.iter().enumerate() {
                    if let Some(entry) = *head
                        && best.is_none_or(|(_, cur)| entry.0 < cur.0)
                    {
                        best = Some((idx, entry));
                    }
                }
                let Some((idx, entry)) = best else {
                    break;
                };
                writer.push(entry)?;
                heads[idx] = readers[idx].next()?;
            }
        }
        let merged = self.finish(writer)?;
        let freed: u64 = parts.iter().map(Run::bytes).sum();
        self.store.used -= freed;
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
        let bloom = if len >= FENCE as u64 {
            let b8 = Bloom::bytes_for(len, 8);
            let b4 = Bloom::bytes_for(len, 4);
            if self.store.reserve(b8) {
                Bloom::new(b8)
            } else if self.store.reserve(b4) {
                Bloom::new(b4)
            } else {
                Bloom::default()
            }
        } else {
            Bloom::default()
        };
        let out = BufWriter::with_capacity(1 << 18, file.try_clone()?);
        Ok(Writer::File { file, out, fence: Vec::with_capacity(fence as usize), bloom, len: 0 })
    }

    fn finish(&mut self, writer: Writer) -> Result<Run> {
        self.serial += 1;
        let serial = self.serial;
        Ok(match writer {
            Writer::Ram(entries) => Run { serial, len: entries.len() as u64, at: Place::Ram(entries) },
            Writer::File { file, mut out, fence, bloom, len } => {
                out.flush()?;
                self.store.stats.file_runs += 1;
                self.store.stats.bytes_written += len * BYTES;
                Run { serial, len, at: Place::File { file, fence, bloom } }
            }
        })
    }
}

/// Merges two ascending entry vectors into one ascending vector
fn merge_sorted_vecs(a: Vec<Entry>, b: Vec<Entry>) -> Vec<Entry> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i].0 < b[j].0 {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(b[j]);
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

enum Writer {
    Ram(Vec<Entry>),
    File { file: File, out: BufWriter<File>, fence: Vec<Fp128>, bloom: Bloom, len: u64 },
}

impl Writer {
    /// Appends an entry whose key is greater than every one before it
    fn push(&mut self, entry: Entry) -> Result<()> {
        match self {
            Self::Ram(entries) => entries.push(entry),
            Self::File { out, fence, bloom, len, .. } => {
                let (key, id) = entry;
                if *len % FENCE as u64 == 0 {
                    fence.push(key);
                }
                bloom.insert(key);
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

    #[test]
    fn bloom_filters_respect_budget_and_never_miss_across_multiway_merges() {
        let key = |id: u64| Fp128 {
            lo: mix64(id.wrapping_mul(2) ^ 0x517c_c1b7_2722_0a95),
            hi: mix64(id.wrapping_mul(3) ^ 0x9e37_79b9_7f4a_7c15),
        };
        const BATCHES: u64 = 12;
        const PER_BATCH: u64 = 1024;
        const TOTAL: u64 = BATCHES * PER_BATCH;
        // zero budget (no filter), tight budget (4-bit fallback), and ample budget (8-bit filter)
        for (ram, expect_bloom) in [(0u64, false), (12_000, true), (256 * 1024, true)] {
            let dir = std::env::temp_dir().join(format!("warpspec-discoveries-bloom-{ram}-{}", std::process::id()));
            let mut runs = DiscoveryRuns::new(&Config { dir: dir.clone(), ram }).unwrap();
            for b in 0..BATCHES {
                let mut entries: Vec<_> = (0..PER_BATCH)
                    .map(|j| {
                        let id = b * PER_BATCH + j;
                        (key(id * 2), id)
                    })
                    .collect();
                entries.sort_unstable();
                runs.add_run(entries).unwrap();
            }
            let held: u64 = runs.runs.iter().map(Run::bytes).sum();
            assert_eq!(runs.store.used, held, "ram={ram}");
            let any_bloom = runs.runs.iter().any(|r| match &r.at {
                Place::File { bloom, .. } => !bloom.is_empty(),
                Place::Ram(_) => false,
            });
            assert_eq!(any_bloom, expect_bloom, "ram={ram}");
            let mut scratch = FindScratch::default();
            for id in 0..TOTAL {
                assert_eq!(runs.find(key(id * 2), &mut scratch).unwrap(), Some(id));
                assert_eq!(runs.find(key(id * 2 + 1), &mut scratch).unwrap(), None);
            }
            let mut probe: Vec<(Fp128, Option<u64>)> = (0..TOTAL)
                .flat_map(|id| [(key(id * 2), Some(id)), (key(id * 2 + 1), None)])
                .collect();
            probe.sort_unstable_by_key(|&(k, _)| k);
            let keys: Vec<_> = probe.iter().map(|&(k, _)| k).collect();
            let mut found = vec![None; keys.len()];
            runs.find_sorted(&keys, &mut scratch, |i, id| {
                assert_eq!(found[i].replace(id), None);
            })
            .unwrap();
            for ((_, expected), got) in probe.into_iter().zip(found) {
                assert_eq!(got, expected, "ram={ram}");
            }
            drop(runs);
            std::fs::remove_dir(dir).unwrap();
        }
    }

    #[test]
    fn narrow_add_run_batches_stay_tiered_and_keep_lookup_parity() {
        let key = |id: u64| Fp128 {
            lo: mix64(id.wrapping_mul(2) ^ 0xa076_1d64_78bd_642f),
            hi: mix64(id.wrapping_mul(3) ^ 0xe703_7ed1_a0b4_28db),
        };
        const BATCHES: u64 = 600;
        const PER_BATCH: u64 = 64;
        const TOTAL: u64 = BATCHES * PER_BATCH;
        // both a large budget (hundreds of narrow batches stay in pending_runs) and a tight budget
        for ram in [64u64 << 20, 1u64 << 20] {
            let dir = std::env::temp_dir().join(format!(
                "warpspec-discoveries-narrow-{ram}-{}",
                std::process::id()
            ));
            let mut runs = DiscoveryRuns::new(&Config { dir: dir.clone(), ram }).unwrap();
            let mut max_pending_runs = 0usize;
            for b in 0..BATCHES {
                let mut entries: Vec<_> = (0..PER_BATCH)
                    .map(|j| {
                        let id = b * PER_BATCH + j;
                        (key(id * 2), id)
                    })
                    .collect();
                entries.sort_unstable();
                runs.add_run(entries).unwrap();
                max_pending_runs = max_pending_runs.max(runs.pending_runs.len());
                let counted: usize = runs.pending_runs.iter().map(Vec::len).sum();
                assert_eq!(runs.pending_sorted_len, counted);
                // geometric tier invariant: each run strictly exceeds twice its successor
                for pair in runs.pending_runs.windows(2) {
                    assert!(pair[0].len() > pair[1].len() * 2);
                }
            }
            assert!(max_pending_runs <= 16, "ram={ram} max_pending_runs={max_pending_runs}");
            // verify find, find_sorted, and for_each while entries still sit in pending_runs
            let mut scratch = FindScratch::default();
            for id in (0..TOTAL).step_by(7) {
                assert_eq!(runs.find(key(id * 2), &mut scratch).unwrap(), Some(id));
                assert_eq!(runs.find(key(id * 2 + 1), &mut scratch).unwrap(), None);
            }
            let mut probe: Vec<(Fp128, Option<u64>)> = (0..TOTAL)
                .flat_map(|id| [(key(id * 2), Some(id)), (key(id * 2 + 1), None)])
                .collect();
            probe.sort_unstable_by_key(|&(k, _)| k);
            let keys: Vec<_> = probe.iter().map(|&(k, _)| k).collect();
            let mut found = vec![None; keys.len()];
            runs.find_sorted(&keys, &mut scratch, |i, id| {
                assert_eq!(found[i].replace(id), None);
            })
            .unwrap();
            for ((_, expected), got) in probe.into_iter().zip(found) {
                assert_eq!(got, expected, "ram={ram}");
            }
            let mut visited = Vec::with_capacity(TOTAL as usize);
            runs.for_each(|e| {
                visited.push(e);
                Ok(())
            })
            .unwrap();
            visited.sort_unstable_by_key(|&(_, id)| id);
            assert_eq!(visited.len(), TOTAL as usize);
            for (expected, (got_key, got_id)) in (0..TOTAL).zip(visited) {
                assert_eq!(got_id, expected);
                assert_eq!(got_key, key(expected * 2));
            }
            drop(runs);
            std::fs::remove_dir(dir).unwrap();
        }
    }
}
