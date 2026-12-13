//! The spill tier (`--spill`), which lets a compact-set search outgrow the compact set and its
//! frontier buffers. The compact set becomes the hot tier of the visited set: when it fills,
//! its keys move into sorted runs of fingerprints in host memory or in files, and the frontier
//! lives as chunks in host memory or in files. One level loop (`search`) drives any `Engine`
//! (the host's CPU twins of the kernels, its cudarc kernels, or the in-process CUDA backend's
//! kernels), so the CPU tests exercise the loop the GPU runs. docs/architecture.md, "Spilling
//! to host memory and disk", has the design
//!
//! The module knows no model: a `Shape` gives it the state width, Init's states and how to
//! turn a level's errors into the run's error, and an engine hands it states as packed words
//! with their fingerprints

use std::collections::VecDeque;
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use serde_json::{Value, json};

use self::pio::FileExt;
use crate::cset;
use crate::executor::{Executor, Threads};
use crate::fp::FpKey;
use crate::packed::{self, Packer};
use eyre::{Report, Result, bail, eyre};

/// Load past which the hot tier is flushed before a batch goes in; the compact set is designed
/// for 0.9, so inserts below this rarely find their buckets full
const FLUSH_LOAD: f64 = 0.85;
/// Keys a file run's fence index covers per entry: 4 KiB blocks, so a sparse batch reads a
/// page per query and the index takes 1/512 of the run
const FENCE: usize = 512;
/// Most fence blocks one read of a file run covers: 4 MiB
const READ_BLOCKS: usize = 1024;
/// Least work, in items, worth a thread of its own
const PER_THREAD: usize = 4096;
/// Fewest keys in a flush piece
pub const MIN_PIECE: u64 = 1 << 16;
/// Fewest misses in a batch: each batch reads the blocks of the file runs its queries hit, so
/// tiny batches would read a page per query
const MIN_BATCH: usize = 1 << 16;
/// Most bytes the floor of a batch, `MIN_BATCH` or a frontier chunk's states, may take: a
/// wide state's misses fill pages on their own, and 2^16 misses of 512-word states would hold
/// 256 MiB past the spill budget
const BATCH_FLOOR_BYTES: u64 = 16 << 20;

/// Misses in a batch of states of `w` words beside frontier chunks of `chunk` states, with
/// `ram` bytes for the runs and chunks: a quarter of that, and at least the larger of
/// `MIN_BATCH` and a chunk, but no more of the latter than `BATCH_FLOOR_BYTES` holds
pub fn batch_len(w: usize, chunk: usize, ram: u64) -> usize {
    let per_miss = (w as u64).saturating_mul(8).saturating_add(16);
    let floor = (chunk.max(MIN_BATCH) as u64).min(BATCH_FLOOR_BYTES / per_miss).max(1);
    floor.max(ram / 4 / per_miss).try_into().unwrap_or(usize::MAX)
}

/// Positioned reads and writes, which take the offset with each call and so let the tier's
/// threads share one file without a shared cursor. Unix has them in std; Windows has
/// `seek_read` and `seek_write`, which may stop short, so they are looped here
mod pio {
    #[cfg(unix)]
    pub use std::os::unix::fs::FileExt;

    #[cfg(windows)]
    pub use self::windows::FileExt;

    #[cfg(windows)]
    mod windows {
        use std::fs::File;
        use std::io::{Error, ErrorKind, Result};
        use std::os::windows::fs::FileExt as _;

        /// The part of Unix's `FileExt` the spill tier uses
        pub trait FileExt {
            /// Fills `buf` from the file starting at `offset`
            fn read_exact_at(&self, buf: &mut [u8], offset: u64) -> Result<()>;
            /// Writes all of `buf` into the file starting at `offset`
            fn write_all_at(&self, buf: &[u8], offset: u64) -> Result<()>;
        }

        impl FileExt for File {
            fn read_exact_at(&self, mut buf: &mut [u8], mut offset: u64) -> Result<()> {
                while !buf.is_empty() {
                    match self.seek_read(buf, offset) {
                        Ok(0) => return Err(Error::new(ErrorKind::UnexpectedEof, "failed to fill whole buffer")),
                        Ok(n) => {
                            buf = &mut buf[n..];
                            offset += n as u64;
                        }
                        Err(e) if e.kind() == ErrorKind::Interrupted => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }

            fn write_all_at(&self, mut buf: &[u8], mut offset: u64) -> Result<()> {
                while !buf.is_empty() {
                    match self.seek_write(buf, offset) {
                        Ok(0) => return Err(Error::new(ErrorKind::WriteZero, "failed to write whole buffer")),
                        Ok(n) => {
                            buf = &buf[n..];
                            offset += n as u64;
                        }
                        Err(e) if e.kind() == ErrorKind::Interrupted => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }
        }
    }
}

/// Where the tier keeps what it spills, and how much of it may stay in host memory
#[derive(Clone, Debug)]
pub struct Config {
    pub dir: PathBuf,
    /// Bytes of runs and frontier chunks host memory may hold
    pub ram: u64,
}

/// What `search` needs of the model, known at run time
pub struct Shape<'a> {
    /// Words a packed state takes
    pub w: usize,
    /// Init's states, packed, as the seed expansion takes them
    pub init: &'a [u64],
    /// Init's states counted as generated, including those the CONSTRAINT rejects
    pub init_generated: u64,
    /// Turns a level's error bits and failed-invariant code (0 for none) into the run's error,
    /// or Ok when they stop nothing
    pub check: &'a dyn Fn(u64, u32) -> Result<()>,
    /// The error bit `check` reads as a level table or candidate buffer too small for one
    /// state's successors
    pub table_full: u64,
    /// The failures of Init's states CONSTRAINT prunes, which no expansion sees: the model
    /// decides them when it is generated, and as in TLC they still fail the run, even when
    /// every initial state is pruned
    pub init_faults: Faults,
    /// Whether a fingerprint stands for several states, a SYMMETRY orbit or a VIEW's, so that a
    /// state sharing a visited state's fingerprint may fail an invariant the visited one holds
    pub orbits: bool,
    /// Whether Init's level checks its new states' invariants or a walk over Init before the
    /// search did, with their prints
    pub seed_checks: SeedChecks,
}

/// Who checks the invariants of the initial states a search seeds its visited set with
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeedChecks {
    /// The seed level checks them, as any level checks its new states
    Check,
    /// A walk over Init in TLC's order checked them before the search, doing their prints and
    /// register writes, so the seed level inserts them unchecked: checking again would do
    /// those effects twice
    Checked,
}

/// The totals a search reached, as the summaries and checkpoints report them
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpillTotals {
    pub init: u64,
    pub gen_all: u64,
    pub gen_in: u64,
    pub distinct: u64,
    pub depth: u64,
    pub widest: u64,
}

/// The failure a level reports when several states fail: the lowest code, so a false
/// invariant beats an evaluation error and earlier invariants in the cfg beat later ones,
/// whichever thread saw them
pub fn first_failure(a: u32, b: u32) -> u32 {
    match (a, b) {
        (0, x) | (x, 0) => x,
        (a, b) => a.min(b),
    }
}

/// Errors a search step found: error bits and the lowest failed-invariant code, or 0
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
#[derive(PartialEq, Eq)]
pub struct Faults {
    pub err: u64,
    pub inv: u32,
}

impl Faults {
    pub fn add(&mut self, f: Faults) {
        self.err |= f.err;
        self.inv = first_failure(self.inv, f.inv);
    }
}

/// What an engine counted while expanding one chunk, with its errors split by where they were
/// found: the CPU engine checks invariants on the states the expansion reached, while the
/// GPU's expand kernel checks them itself, so on the GPU they are expansion errors. A level
/// reports them together
#[derive(Clone, Copy, Debug, Default)]
pub struct Counts {
    pub gen_all: u64,
    pub gen_in: u64,
    /// Found expanding the chunk's states
    pub expand: Faults,
    /// Found checking the states the expansion reached that the hot tier lacks
    pub reached: Faults,
    /// The first failure found past a lone state's overflow, which counts only where the
    /// level found none before it: on one worker every state checked before the table filled
    /// precedes it in Next's order, as TLC meets them
    pub late: Faults,
}

impl Counts {
    fn add(&mut self, c: Counts) {
        self.gen_all += c.gen_all;
        self.gen_in += c.gen_in;
        self.expand.add(c.expand);
        self.reached.add(c.reached);
        self.late.add(c.late);
    }
}

/// How expanding one chunk went
pub enum Expanded {
    Done(Counts),
    /// The level table or the candidate buffer overflowed: the engine counted nothing and
    /// cleared the level table, so the chunk can run again in parts. It carries the spec's
    /// errors (deadlock, an encoding overflow, a failed invariant) the expansion had already
    /// found, which a span of one state, unable to run again, reports before the overflow.
    /// Misses it appended stay only for such a span, whose kept successors the tier then
    /// checks as new states
    Overflow(Overflowed),
}

/// The spec's errors a chunk's expansion found before it overflowed, and the first one a lone
/// state's expansion found past that point, whose successors had no room. Every successor
/// before it precedes it in Next's order, the kept ones the tier checks later included, so it
/// counts only where none of them failed. An engine that keeps no order among a state's
/// successors (a GPU kernel) reports every error as `before`
#[derive(Clone, Copy, Debug, Default)]
pub struct Overflowed {
    pub before: Faults,
    pub after: Faults,
}

/// Candidates the hot tier lacks, packed W words a state, with their fingerprints
#[derive(Default)]
pub struct Misses<K: FpKey = u64> {
    pub words: Vec<u64>,
    pub fps: Vec<K>,
}

impl<K: FpKey> Misses<K> {
    /// Keeps the first `n` misses of `w` words each
    pub fn truncate(&mut self, n: usize, w: usize) {
        self.words.truncate(n * w);
        self.fps.truncate(n);
    }
}

/// A full-key hot tier, with a flush budget expressed in compact-table slots
pub struct KeyCache<K: FpKey> {
    /// Capacity used by the spill loop to bound the number of resident entries
    pub geometry: cset::Geo,
    keys: std::collections::HashSet<K>,
}

impl<K: FpKey> KeyCache<K> {
    /// Creates an empty hot tier
    pub fn new(buckets: u64) -> Result<Self> {
        if !(cset::MIN_NB..=1 << 32).contains(&buckets) {
            bail!("invalid hot tier size")
        }
        Ok(Self { geometry: cset::Geo::new(buckets), keys: Default::default() })
    }

    /// Tests both halves of a wide key
    pub fn has(&self, k: K) -> bool {
        self.keys.contains(&k)
    }

    /// Adds the accepted batch
    pub fn insert(&mut self, keys: &[K]) -> Result<u64> {
        self.keys.try_reserve(keys.len())?;
        self.keys.extend(keys);
        Ok(0)
    }

    /// Streams keys out in bounded pieces
    pub fn flush(&mut self, piece: u64, f: &mut dyn FnMut(Vec<K>) -> Result<()>) -> Result<()> {
        let mut drain = self.keys.drain();
        while drain.len() != 0 {
            f(drain.by_ref().take(piece.max(1) as usize).collect())?;
        }
        Ok(())
    }
}

/// The device side of the search: the hot tier, the level table and the kernels (or their CPU
/// twins). States go in and out packed, as many words each as the `Shape` the search runs
/// with says
pub trait Engine<K: FpKey = u64> {
    /// States a frontier chunk holds
    fn chunk(&self) -> usize;
    /// The hot tier's geometry
    fn geo(&self) -> cset::Geo;
    /// Expands the states `words` holds (Init's states, put through the emit site, with
    /// `seed`), removes duplicates within the level and appends to `out` those the hot tier
    /// lacks, with their invariants checked unless the engine leaves that to `check_new`
    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses<K>) -> Result<Expanded>;
    /// The faults of the new states `words` holds, misses no run holds, for an engine whose
    /// `expand` left their invariants unchecked. Under a SYMMETRY a miss may share its
    /// fingerprint with a visited state in a run, and break an invariant that state holds; TLC
    /// never checks such a state
    fn check_new(&mut self, _words: &[u64]) -> Result<Faults> {
        Ok(Faults::default())
    }
    /// Whether `check_new` checks the new states' invariants, rather than `expand` every
    /// miss's
    fn checks_new(&self) -> bool {
        false
    }
    /// Makes the level table bigger after one state's successors overflowed it, so that state
    /// can run again; false when the engine cannot
    fn grow_level(&mut self) -> Result<bool> {
        Ok(false)
    }
    /// Capacity bits recorded by the most recent single-state overflow
    fn overflow_bits(&self) -> Option<u64> { None }
    /// Clears the level table
    fn end_level(&mut self) -> Result<()>;
    /// Starts expanding the level at `depth` (0 for Init's states put through the emit
    /// site), which a model that reads TLC's level needs to know
    fn begin_level(&mut self, _depth: u64) {}
    /// Reports the search's counts as it starts expanding level `depth` of `queue` states, for
    /// the live progress a long run shows
    fn progress(&self, _depth: u64, _generated: u64, _distinct: u64, _queue: u64) {}
    /// Adds states the hot tier lacks, all distinct, to it; the number that found no entry
    fn insert(&mut self, words: &[u64], fps: &[K]) -> Result<u64>;
    /// Calls `f` with every key in the hot tier, in pieces of at most `piece` keys, then
    /// empties it
    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<K>) -> Result<()>) -> Result<()>;
    /// Moves the hot tier's keys into a bigger hot tier, when the engine has room for one, so
    /// the level loop need not flush them into runs; `f` takes any keys the bigger tier finds
    /// no entry for, which go to a run. False when it cannot grow
    fn grow_hot(&mut self, _f: &mut dyn FnMut(Vec<K>) -> Result<()>) -> Result<bool> {
        Ok(false)
    }
}

/// Saving a search at level boundaries and resuming one, which the includer's checkpoint
/// format provides
pub trait Checkpoints {
    /// The saved search to resume from, once
    fn take_resume(&mut self) -> Option<Box<dyn Resume>>;
    /// At the boundary before the level at `tot.depth` expands: saves when it is time to,
    /// writing the visited set and the frontier through `write`. True when the run should stop
    /// here, paused
    fn boundary(&mut self, tot: &SpillTotals, write: &mut dyn FnMut(&mut dyn Save) -> Result<()>) -> Result<bool>;
}

/// A saved search being resumed
pub trait Resume {
    /// Number of words per visited key
    fn key_words(&self) -> usize { 1 }
    /// The totals it had reached
    fn totals(&self) -> SpillTotals;
    /// Each segment of its visited set: the keys it holds when they are distinct and in
    /// ascending order, as a run's are, else None
    fn segments(&self) -> Vec<Option<u64>>;
    /// Calls `f` with the fingerprints of segment `i`, in blocks, decoded across `threads`
    fn read_keys(&self, i: usize, threads: usize, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()>;
    /// Calls `f` with the frontier's states, packed `w` words each, in blocks of whole states
    fn read_frontier(&self, w: usize, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()>;
}

/// A checkpoint being written
pub trait Save {
    /// Writes two words per key, low word first
    fn wide(&mut self, _f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
        bail!("checkpoint writer does not support wide keys")
    }
    /// Writes a segment of the visited set holding distinct keys in ascending order, as `f`
    /// puts them
    fn sorted(&mut self, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()>;
    /// Writes the next level's states, packed `w` words each, as `f` puts them
    fn frontier(&mut self, w: usize, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()>;
}

/// One file of a checkpoint being written
pub trait Put {
    /// Appends `words`
    fn put(&mut self, words: &[u64]) -> Result<()>;
}

/// Counters a spilling run reports
#[derive(Default, Debug)]
struct Stats {
    merges: u64,
    runs_max: usize,
    file_runs: u64,
    file_chunks: u64,
    bytes_written: u64,
    bytes_read: u64,
    queries: u64,
    found_in_runs: u64,
    peak_ram: u64,
}

/// A sorted, duplicate-free array of fingerprints
struct Run<K> {
    len: u64,
    at: Place<K>,
}

enum Place<K> {
    Ram(Vec<K>),
    /// An unlinked file and the first key of every `FENCE` keys
    File {
        file: File,
        fence: Vec<K>,
    },
}

/// A frontier chunk: its states as one buffer of packed blocks (`Packer::into_bytes`)
enum Chunk {
    Ram { bytes: Vec<u8>, states: usize },
    /// This many bytes at this offset of the frontier's file
    File { at: u64, len: usize, states: usize },
}

/// The spilled runs and frontier chunks, and the host memory they take
pub struct Store<K: FpKey = u64> {
    /// A directory of this run's own inside `--spill`'s, removed on drop
    dir: PathBuf,
    budget: u64,
    used: u64,
    seq: u64,
    runs: Vec<Run<K>>,
    stats: Stats,
}

impl<K: FpKey> Drop for Store<K> {
    fn drop(&mut self) {
        // every file is unlinked once written, so only the empty directory is left; Windows
        // keeps an unlinked file in the directory until its last handle closes, so the runs'
        // files close first
        self.runs.clear();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// The bytes of `w`, in native order
pub fn as_bytes(w: &[u64]) -> &[u8] {
    // SAFETY: any u64 is 8 initialized bytes, and u8 has alignment 1
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), std::mem::size_of_val(w)) }
}

/// The bytes of `w`, in native order, to fill
pub fn as_bytes_mut(w: &mut [u64]) -> &mut [u8] {
    // SAFETY: as in `as_bytes`, and every byte pattern is a valid u64
    unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), std::mem::size_of_val(w)) }
}

impl Store {
    /// Creates a store for the default 64-bit key
    pub fn new(cfg: &Config, _threads: usize) -> Result<Self> {
        Self::for_keys(cfg)
    }
}

impl<K: FpKey> Store<K> {
    /// Creates a private spill directory for runs of keys of this width
    pub fn for_keys(cfg: &Config) -> Result<Self> {
        std::fs::create_dir_all(&cfg.dir).map_err(|e| eyre!("--spill {}: {e}", cfg.dir.display()))?;
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        // concurrent shards can start in the same clock tick
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let seq = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = cfg.dir.join(format!("warpspec-spill-{}-{nanos}-{seq}", std::process::id()));
        std::fs::create_dir(&dir).map_err(|e| eyre!("--spill {}: {e}", dir.display()))?;
        Ok(Self { dir, budget: cfg.ram, used: 0, seq: 0, runs: Vec::new(), stats: Stats::default() })
    }

    /// Sets the host memory runs and frontier chunks may take from now on. What is held past
    /// it stays where it is; later runs and chunks go to files until the store is back under it
    pub fn set_budget(&mut self, ram: u64) {
        self.budget = ram;
    }

    /// Takes `bytes` of the host-memory budget if it has room
    fn reserve(&mut self, bytes: u64) -> bool {
        let Some(next) = self.used.checked_add(bytes) else {
            return false;
        };
        if next > self.budget {
            return false;
        }

        self.used = next;
        self.stats.peak_ram = self.stats.peak_ram.max(self.used);
        true
    }

    /// A new file in the directory, unlinked at once so nothing outlives the process
    fn file(&mut self) -> Result<File> {
        let path = self.dir.join(format!("{}.bin", self.seq));
        self.seq += 1;
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|e| eyre!("{}: {e}", path.display()))?;
        std::fs::remove_file(&path)?;
        Ok(file)
    }

    /// Keeps a frontier chunk, `states` states packed into `bytes`, in host memory while the
    /// budget allows, else appends it to the frontier's file, opened on first use
    fn put_chunk(&mut self, mut bytes: Vec<u8>, states: usize, file: &mut Option<(Arc<File>, u64)>) -> Result<Chunk> {
        // the budget counts what the chunk holds, so it may keep no spare capacity
        bytes.shrink_to_fit();
        if self.reserve(bytes.len() as u64) {
            return Ok(Chunk::Ram { bytes, states });
        }

        if file.is_none() {
            *file = Some((Arc::new(self.file()?), 0));
        }

        let (f, end) = file.as_mut().expect("opened above");
        let at = *end;
        f.write_all_at(&bytes, at)?;
        *end += bytes.len() as u64;
        self.stats.file_chunks += 1;
        self.stats.bytes_written += bytes.len() as u64;
        Ok(Chunk::File { at, len: bytes.len(), states })
    }

    /// Adds a sorted, duplicate-free run, then merges the last two runs while the newer is at
    /// least half the size of the older, so there are O(log n) runs
    pub fn add_run(&mut self, keys: Vec<K>) -> Result<()> {
        if keys.is_empty() {
            return Ok(());
        }

        let mut w = self.writer(keys.len() as u64)?;
        match &mut w {
            // the keys are in memory already, so keep the vector rather than copy it
            Writer::Ram(v, _) => *v = keys,
            Writer::File { .. } => {
                for &k in &keys {
                    w.push(k)?;
                }
            }
        }

        let run = self.finish(w)?;
        self.push_run(run)
    }

    /// Adds a finished run, then merges as `add_run` describes
    fn push_run(&mut self, run: Run<K>) -> Result<()> {
        self.runs.push(run);
        while let [.., a, b] = self.runs.as_slice()
            && b.len * 2 >= a.len
        {
            let b = self.runs.pop().expect("two runs");
            let a = self.runs.pop().expect("two runs");
            let m = self.merge(a, b)?;
            self.runs.push(m);
        }

        self.stats.runs_max = self.stats.runs_max.max(self.runs.len());
        Ok(())
    }

    /// Where a run of at most `bound` keys goes: host memory while the budget allows
    fn writer(&mut self, bound: u64) -> Result<Writer<K>> {
        if self.reserve(bound * K::BYTES) {
            return Ok(Writer::Ram(Vec::with_capacity(bound as usize), bound));
        }

        let file = self.file()?;
        let out = BufWriter::with_capacity(1 << 20, file.try_clone()?);
        // the fence index is in host memory while the run is written, beside its inputs'
        let fence = bound.div_ceil(FENCE as u64);
        self.used += fence * K::BYTES;
        self.stats.peak_ram = self.stats.peak_ram.max(self.used);
        Ok(Writer::File { file, out, fence: Vec::with_capacity(fence as usize), bound: fence, len: 0 })
    }

    fn finish(&mut self, w: Writer<K>) -> Result<Run<K>> {
        match w {
            Writer::Ram(mut v, bound) => {
                // the reservation was for the bound; give back what merging dropped
                self.used -= (bound - v.len() as u64) * K::BYTES;
                v.shrink_to_fit();
                Ok(Run { len: v.len() as u64, at: Place::Ram(v) })
            }
            Writer::File { file, mut out, mut fence, bound, len } => {
                out.flush()?;
                drop(out);
                // a file run's fence index stays in host memory, 8 bytes per 512 keys, so the
                // budget counts it even past its limit; give back what merging dropped
                fence.shrink_to_fit();
                self.used -= (bound - fence.len() as u64) * K::BYTES;
                self.stats.file_runs += 1;
                self.stats.bytes_written += len * K::BYTES;
                Ok(Run { len, at: Place::File { file, fence } })
            }
        }
    }

    /// One run holding the keys of both, each once
    fn merge(&mut self, a: Run<K>, b: Run<K>) -> Result<Run<K>> {
        self.stats.merges += 1;
        let mut w = self.writer(a.len + b.len)?;
        let (mut ra, mut rb) = (Reader::new(&a), Reader::new(&b));
        let (mut x, mut y) = (ra.next()?, rb.next()?);
        let mut last = None;
        loop {
            let k = match (x, y) {
                (Some(p), Some(q)) if p <= q => {
                    x = ra.next()?;
                    p
                }
                (_, Some(q)) => {
                    y = rb.next()?;
                    q
                }
                (Some(p), None) => {
                    x = ra.next()?;
                    p
                }
                (None, None) => break,
            };
            if last != Some(k) {
                w.push(k)?;
                last = Some(k);
            }
        }

        self.stats.bytes_read += ra.bytes() + rb.bytes();
        self.free(a);
        self.free(b);
        self.finish(w)
    }

    fn free(&mut self, r: Run<K>) {
        self.used -= match &r.at {
            Place::Ram(v) => v.len(),
            Place::File { fence, .. } => fence.len(),
        } as u64
            * K::BYTES;
    }

    /// Which of `queries` (sorted, distinct) some run holds
    fn lookup(&mut self, queries: &[K], exec: &impl Executor) -> Result<Vec<bool>> {
        let mut found = vec![false; queries.len()];
        if queries.is_empty() {
            return Ok(found);
        }

        let part = queries.len().div_ceil(workers(queries.len(), exec.parallelism()));
        let runs = &self.runs;
        // runs in host memory first, then files newest first, the newer being smaller; each
        // run skips the queries an earlier one holds, so a hit costs no further reads
        let order: Vec<&Run<K>> = runs
            .iter()
            .filter(|r| matches!(r.at, Place::Ram(_)))
            .chain(runs.iter().rev().filter(|r| matches!(r.at, Place::File { .. })))
            .collect();
        let mark = |q: &[K], f: &mut [bool]| order.iter().try_fold(0, |n, r| Ok::<u64, Report>(n + r.mark(q, f)?));
        let read: Vec<Result<u64>> = if part == queries.len() {
            vec![mark(queries, &mut found)]
        } else {
            exec.par_chunks(queries.chunks(part).zip(found.chunks_mut(part)).collect(), |(q, f)| mark(q, f))
        };
        for r in read {
            self.stats.bytes_read += r?;
        }

        self.stats.queries += queries.len() as u64;
        self.stats.found_in_runs += found.iter().filter(|&&f| f).count() as u64;
        Ok(found)
    }

    /// Saves every run as a sorted segment of a checkpoint
    fn save_runs(&self, st: &mut dyn Save) -> Result<()> {
        for r in &self.runs {
            let mut write = |out: &mut dyn Put| match &r.at {
                Place::Ram(keys) => {
                    let mut buf = vec![0; K::WORDS * keys.len().min(1 << 16)];
                    for part in keys.chunks(1 << 16) {
                        for (key, dst) in part.iter().zip(buf.chunks_exact_mut(K::WORDS)) {
                            key.put(dst);
                        }
                        out.put(&buf[..part.len() * K::WORDS])?;
                    }
                    Ok(())
                }
                Place::File { file, .. } => {
                    let mut buf = Vec::new();
                    let mut at = 0;
                    while at < r.len {
                        let n = (r.len - at).min(1 << 20) as usize;
                        buf.resize(n * K::WORDS, 0);
                        file.read_exact_at(as_bytes_mut(&mut buf), at * K::BYTES)?;
                        out.put(&buf)?;
                        at += n as u64;
                    }

                    Ok(())
                }
            };
            if K::WORDS == 1 {
                st.sorted(&mut write)?;
            } else {
                st.wide(&mut write)?;
            }
        }

        Ok(())
    }

    /// Restores a checkpoint's visited set as runs: a sorted segment becomes a run as it is,
    /// and an unsorted one is sorted in pieces of `piece` keys, as a flush sorts the hot tier
    fn restore_runs(&mut self, l: &dyn Resume, piece: u64, exec: &impl Executor) -> Result<()> {
        if l.key_words() != K::WORDS {
            bail!("checkpoint fingerprint width mismatch")
        }
        let threads = exec.parallelism();
        for (i, sorted) in l.segments().into_iter().enumerate() {
            if let Some(keys) = sorted {
                let mut w = self.writer(keys)?;
                l.read_keys(i, threads, &mut |keys| {
                    if !keys.len().is_multiple_of(K::WORDS) {
                        bail!("partial checkpoint key")
                    }
                    keys.chunks_exact(K::WORDS).try_for_each(|k| w.push(K::get(k)))
                })?;
                let run = self.finish(w)?;
                self.push_run(run)?;
                continue;
            }

            let mut buf = Vec::new();
            l.read_keys(i, threads, &mut |keys| {
                if !keys.len().is_multiple_of(K::WORDS) {
                    bail!("partial checkpoint key")
                }
                buf.extend(keys.chunks_exact(K::WORDS).map(K::get));
                if buf.len() as u64 >= piece {
                    let mut keys = std::mem::take(&mut buf);
                    par_sort_with(&mut keys, |k| k.leading(), exec);
                    keys.dedup();
                    self.add_run(keys)?;
                }

                Ok(())
            })?;
            par_sort_with(&mut buf, |k| k.leading(), exec);
            buf.dedup();
            self.add_run(buf)?;
        }

        Ok(())
    }

    fn report(&self) -> Value {
        let s = &self.stats;
        let (mut ram_keys, mut file_keys) = (0, 0);
        for r in &self.runs {
            match r.at {
                Place::Ram(_) => ram_keys += r.len,
                Place::File { .. } => file_keys += r.len,
            }
        }
        json!({
            "ram_budget": self.budget, "peak_ram": s.peak_ram, "merges": s.merges,
            "runs": self.runs.len(), "runs_max": s.runs_max, "run_keys_ram": ram_keys, "run_keys_file": file_keys,
            "file_runs": s.file_runs, "file_chunks": s.file_chunks, "bytes_written": s.bytes_written, "bytes_read": s.bytes_read,
            "queries": s.queries, "found_in_runs": s.found_in_runs,
        })
    }
}

/// A run being written: in memory with the bytes reserved for it, or to a file
enum Writer<K> {
    Ram(Vec<K>, u64),
    /// `bound` is the fence keys the budget holds for it
    File {
        file: File,
        out: BufWriter<File>,
        fence: Vec<K>,
        bound: u64,
        len: u64,
    },
}

impl<K: FpKey> Writer<K> {
    /// Appends `k`, greater than every key before it
    fn push(&mut self, k: K) -> Result<()> {
        match self {
            Writer::Ram(v, _) => v.push(k),
            Writer::File { out, fence, len, .. } => {
                if *len % FENCE as u64 == 0 {
                    fence.push(k);
                }

                let mut words = [0; 2];
                k.put(&mut words);
                out.write_all(as_bytes(&words[..K::WORDS]))?;
                *len += 1;
            }
        }

        Ok(())
    }
}

/// Reads a run's keys in order
enum Reader<'a, K> {
    Ram { keys: &'a [K], i: usize },
    File { file: &'a File, len: u64, at: u64, buf: Vec<u64>, i: usize, read: u64 },
}

impl<'a, K: FpKey> Reader<'a, K> {
    fn new(r: &'a Run<K>) -> Self {
        match &r.at {
            Place::Ram(v) => Reader::Ram { keys: v, i: 0 },
            Place::File { file, .. } => Reader::File { file, len: r.len, at: 0, buf: Vec::new(), i: 0, read: 0 },
        }
    }

    /// Bytes read from the file so far
    fn bytes(&self) -> u64 {
        match self {
            Reader::Ram { .. } => 0,
            Reader::File { read, .. } => *read,
        }
    }

    fn next(&mut self) -> Result<Option<K>> {
        match self {
            Reader::Ram { keys, i } => {
                let k = keys.get(*i).copied();
                *i += 1;
                Ok(k)
            }
            Reader::File { file, len, at, buf, i, read } => {
                if *i == buf.len() {
                    if *at == *len {
                        return Ok(None);
                    }

                    let n = (*len - *at).min(1 << 17) as usize;
                    buf.resize(n * K::WORDS, 0);
                    file.read_exact_at(as_bytes_mut(buf), *at * K::BYTES)?;
                    *at += n as u64;
                    *read += n as u64 * K::BYTES;
                    *i = 0;
                }

                let k = K::get(&buf[*i..]);
                *i += K::WORDS;
                Ok(Some(k))
            }
        }
    }
}

impl<K: FpKey> Run<K> {
    /// Sets `found[i]` where this run holds `q[i]`, skipping the queries already found; `q` is
    /// sorted and distinct. Returns the bytes read from its file
    fn mark(&self, q: &[K], found: &mut [bool]) -> Result<u64> {
        match &self.at {
            Place::Ram(keys) => {
                let mut at = 0;
                for (&x, f) in q.iter().zip(found.iter_mut()).filter(|(_, f)| !**f) {
                    at = gallop(keys.len(), at, x, |i| keys[i]);
                    if keys.get(at) == Some(&x) {
                        *f = true;
                    }
                }

                Ok(0)
            }
            Place::File { file, fence } => {
                let mut read = 0;
                let mut buf = Vec::new();
                let mut i = 0;
                while i < q.len() {
                    if found[i] {
                        i += 1;
                        continue;
                    }

                    // the block that would hold q[i]: the last whose first key is at most q[i]
                    let Some(b) = fence.partition_point(|&f| f <= q[i]).checked_sub(1) else {
                        i += 1;
                        continue;
                    };

                    // read blocks b..end, taking in the next block while the next query needs it,
                    // up to READ_BLOCKS; queries i..j fall in the read
                    let (mut end, mut j) = (b + 1, i + 1);
                    while j < q.len() {
                        if found[j] || end == fence.len() || q[j] < fence[end] {
                            j += 1;
                        } else if end - b < READ_BLOCKS && (end + 1 == fence.len() || q[j] < fence[end + 1]) {
                            end += 1;
                            j += 1;
                        } else {
                            break;
                        }
                    }

                    let (lo, hi) = ((b * FENCE) as u64, ((end * FENCE) as u64).min(self.len));
                    buf.resize((hi - lo) as usize * K::WORDS, 0);
                    file.read_exact_at(as_bytes_mut(&mut buf), lo * K::BYTES)?;
                    read += (hi - lo) * K::BYTES;
                    let mut at = 0;
                    for k in i..j {
                        if found[k] {
                            continue;
                        }

                        let count = buf.len() / K::WORDS;
                        let key = |i: usize| K::get(&buf[i * K::WORDS..]);
                        at = gallop(count, at, q[k], key);
                        if at < count && key(at) == q[k] {
                            found[k] = true;
                        }
                    }

                    i = j;
                }

                Ok(read)
            }
        }
    }
}

/// The first index at or after `from` whose key is at least `x`, found by doubling steps and
/// then a binary search, so a sorted sweep of queries costs O(q log(n / q))
fn gallop<K: Ord + Copy>(len: usize, from: usize, x: K, key: impl Fn(usize) -> K) -> usize {
    let (mut lo, mut hi, mut step) = (from, from, 1);
    while hi < len && key(hi) < x {
        lo = hi + 1;
        hi += step;
        step *= 2;
    }

    hi = hi.min(len);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if key(mid) < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// A chunk's bytes from the frontier's file
fn read_chunk(file: &Option<(Arc<File>, u64)>, at: u64, len: usize) -> Result<Vec<u8>> {
    let (f, _) = file.as_ref().expect("a chunk in a file has its frontier's file");
    let mut bytes = vec![0u8; len];
    f.read_exact_at(&mut bytes, at)?;
    Ok(bytes)
}

/// The `states` states of `w` words each that `bytes`, a buffer of packed blocks, holds
fn unpack(bytes: &[u8], states: usize, w: usize) -> Vec<u64> {
    let cap = states.checked_mul(w).expect("unpacked frontier chunk exceeds addressable memory");
    let mut words = Vec::with_capacity(cap);
    let mut one = vec![0u64; w];
    packed::each_in(bytes, w, &mut one, |s| words.extend_from_slice(s));
    debug_assert_eq!(words.len(), cap);
    words
}

/// A level's states as a queue of chunks, each in host memory or in the level's one file,
/// which is written and read front to back. A chunk is packed (`crate::packed`) as its states
/// come in, so the frontier takes a tenth or so of the states' `w` words in memory or on disk;
/// the engine gets each chunk back as whole states
pub struct Frontier {
    w: usize,
    chunk: usize,
    /// The chunk being filled, and its states
    open: Packer,
    open_states: usize,
    sealed: VecDeque<Chunk>,
    /// The unlinked file chunks past the memory budget go to, and its length in bytes
    file: Option<(Arc<File>, u64)>,
    states: u64,
}

impl Frontier {
    /// Creates an empty queue with a maximum number of states per chunk
    pub fn new(w: usize, chunk: usize) -> Self {
        Self { w, chunk, open: Packer::new(w), open_states: 0, sealed: VecDeque::new(), file: None, states: 0 }
    }

    /// Appends the states `words` holds
    fn push<K: FpKey>(&mut self, st: &mut Store<K>, words: &[u64]) -> Result<()> {
        debug_assert!(self.w > 0 && words.len().is_multiple_of(self.w));
        self.states += (words.len() / self.w) as u64;
        for s in words.chunks_exact(self.w) {
            self.open.push(s);
            self.open_states += 1;
            if self.open_states == self.chunk {
                self.seal(st)?;
            }
        }

        Ok(())
    }

    /// Stores the chunk being filled
    fn seal<K: FpKey>(&mut self, st: &mut Store<K>) -> Result<()> {
        if self.open_states > 0 {
            let open = std::mem::replace(&mut self.open, Packer::new(self.w));
            let c = st.put_chunk(open.into_bytes(), self.open_states, &mut self.file)?;
            self.open_states = 0;
            self.sealed.push_back(c);
        }

        Ok(())
    }

    /// Saves the level's states, in order, as a checkpoint's frontier
    fn save(&self, st: &mut dyn Save) -> Result<()> {
        let w = self.w;
        st.frontier(w, &mut |out| {
            for c in &self.sealed {
                let words = match c {
                    Chunk::Ram { bytes, states } => unpack(bytes, *states, w),
                    Chunk::File { at, len, states } => unpack(&read_chunk(&self.file, *at, *len)?, *states, w),
                };
                out.put(&words)?;
            }

            let cap = self.open_states.checked_mul(w).expect("open frontier chunk exceeds addressable memory");
            let mut words = Vec::with_capacity(cap);
            let mut one = vec![0u64; w];
            self.open.each(&mut one, |s| words.extend_from_slice(s));
            out.put(&words)
        })
    }
}

/// Sorts `v` across `threads`: one pass scatters it into 1,024 buckets by the top bits of
/// `top`, then each bucket is sorted on its own. `top` must be monotonic with `T::Ord` and
/// return the same key on both passes (otherwise the scatter pass panics). Fingerprints are
/// uniform, so the buckets are even
pub fn par_sort<T: Copy + Ord + Send + Sync + Default>(v: &mut Vec<T>, top: impl Fn(&T) -> u64 + Sync, threads: usize) {
    par_sort_with(v, top, &Threads(threads))
}

/// Radix sort with coarse tasks scheduled by the caller
pub fn par_sort_with<T: Copy + Ord + Send + Sync + Default>(
    v: &mut Vec<T>,
    top: impl Fn(&T) -> u64 + Sync,
    exec: &impl Executor,
) {
    let threads = exec.parallelism().max(1);
    const BITS: u32 = 10;
    const B: usize = 1 << BITS;
    let n = v.len();
    if threads <= 1 || n < 1 << 16 {
        v.sort_unstable();
        return;
    }

    let bucket = |x: &T| (top(x) >> (64 - BITS)) as usize;
    let parts: Vec<&[T]> = v.chunks(n.div_ceil(threads)).collect();
    let hists = exec.par_chunks(parts.clone(), |p| {
        let mut hist = vec![0usize; B];
        for x in p {
            hist[bucket(x)] += 1;
        }
        hist
    });
    // disjoint slices make scatter safe even for an external scheduler
    let mut out = vec![T::default(); n];
    let mut rest = out.as_mut_slice();
    let mut ranges: Vec<_> = parts.iter().map(|_| Vec::with_capacity(B)).collect();
    let mut sizes = vec![0usize; B];
    for (b, size) in sizes.iter_mut().enumerate() {
        for (range, h) in ranges.iter_mut().zip(&hists) {
            let (dst, tail) = rest.split_at_mut(h[b]);
            range.push(dst.iter_mut());
            rest = tail;
            *size += h[b];
        }
    }
    assert!(rest.is_empty());
    exec.par_chunks(parts.into_iter().zip(ranges).collect(), |(part, mut dst)| {
        for x in part {
            *dst[bucket(x)].next().expect("par_sort key changed between passes") = *x;
        }
    });

    let mut slices: Vec<&mut [T]> = Vec::with_capacity(B);
    let mut rest = out.as_mut_slice();
    for &s in &sizes {
        let (a, r) = rest.split_at_mut(s);
        slices.push(a);
        rest = r;
    }

    exec.par_chunks(slices.chunks_mut(B.div_ceil(threads)).collect(), |group| {
        for s in group {
            s.sort_unstable();
        }
    });
    *v = out;
}

/// Threads worth/ giving `n` items, at least `PER_THREAD` each
pub fn workers(n: usize, threads: usize) -> usize {
    (n / PER_THREAD).clamp(1, threads.max(1))
}

/// The keys of the hot tier's buckets `j0..j0 + n`, whose words `load` reads, decoded across
/// `threads`
pub fn decode(
    g: &cset::Geo,
    j0: u64,
    n: u64,
    load: impl Fn(u64) -> [u64; cset::WORDS] + Sync,
    threads: usize,
) -> Vec<u64> {
    decode_with(g, j0, n, load, &Threads(threads))
}

/// Decodes a range of compact buckets through the caller's executor
pub fn decode_with(
    g: &cset::Geo,
    j0: u64,
    n: u64,
    load: impl Fn(u64) -> [u64; cset::WORDS] + Sync,
    exec: &impl Executor,
) -> Vec<u64> {
    let part = n.div_ceil(workers((n * g.per as u64) as usize, exec.parallelism()) as u64).max(1);
    let load = &load;
    if part >= n {
        let mut out = Vec::new();
        for j in j0..j0 + n {
            g.keys(j, &load(j), |k| out.push(k));
        }

        return out;
    }

    exec.par_chunks((0..n).step_by(part as usize).collect(), |a| {
        let mut out = Vec::new();
        for j in j0 + a..j0 + (a + part).min(n) {
            g.keys(j, &load(j), |k| out.push(k));
        }
        out
    })
    .concat()
}

/// Shard-local visited keys, separate from the engine's optional hot cache
pub trait VisitedStore<K: FpKey> {
    /// Returns one membership bit per sorted distinct key
    fn filter_batch(&mut self, sorted: &[K], exec: &impl Executor) -> Result<Vec<bool>>;
    /// Adds a sorted distinct batch, visible to subsequent filters
    fn insert_batch(&mut self, sorted: Vec<K>) -> Result<()>;
    /// Finishes pending writes before a checkpoint
    fn flush(&mut self) -> Result<()>;
    /// Streams all keys to a checkpoint
    fn save(&self, out: &mut dyn Save) -> Result<()>;
    /// Restores into an empty store
    fn restore(&mut self, input: &dyn Resume, piece: u64, exec: &impl Executor) -> Result<()>;
    /// Storage counters for the final report
    fn report(&self) -> Value {
        json!({})
    }
}

impl<K: FpKey> VisitedStore<K> for Store<K> {
    fn filter_batch(&mut self, sorted: &[K], exec: &impl Executor) -> Result<Vec<bool>> {
        self.lookup(sorted, exec)
    }
    fn insert_batch(&mut self, sorted: Vec<K>) -> Result<()> {
        self.add_run(sorted)
    }
    fn flush(&mut self) -> Result<()> {
        Ok(())
    }
    fn save(&self, out: &mut dyn Save) -> Result<()> {
        self.save_runs(out)
    }
    fn restore(&mut self, input: &dyn Resume, piece: u64, exec: &impl Executor) -> Result<()> {
        self.restore_runs(input, piece, exec)
    }
    fn report(&self) -> Value {
        self.report()
    }
}

/// Queue of opaque blocks sharing a storage budget with V
///
/// The safety driver uses packed words. Adapters may use owned variable-size records
/// for models that need a serialized state representation
pub trait FrontierStore<V, State: Send = u64>: Sized {
    /// Compressed block, file extent or backend handle
    type Chunk: Send;
    /// Creates an empty level
    fn empty(width: usize, chunk: usize) -> Self;
    /// Number of states appended
    fn states(&self) -> u64;
    /// Appends packed words or a batch of self-contained records
    fn push(&mut self, store: &mut V, words: &[State]) -> Result<()>;
    /// Finishes the last open block
    fn seal(&mut self, store: &mut V) -> Result<()>;
    /// Transfers the next block to a worker without decoding it
    fn take_chunk(&mut self, store: &mut V) -> Result<Option<Self::Chunk>>;
    /// Materializes a block on a worker
    fn decode(chunk: Self::Chunk) -> Result<Vec<State>>;
    /// Saves the level in expansion order
    fn save(&self, out: &mut dyn Save) -> Result<()>;

    /// Reads a bounded group of blocks in parallel, preserving queue order
    fn read_batch(&mut self, store: &mut V, exec: &impl Executor, limit: usize) -> Result<Vec<Vec<State>>> {
        let mut tasks = Vec::new();
        for _ in 0..exec.parallelism().min(limit).max(1) {
            let Some(c) = self.take_chunk(store)? else { break };
            tasks.push(c);
        }
        exec.par_chunks(tasks, Self::decode).into_iter().collect()
    }
}

/// A packed block with ownership of its data or a handle to its file
pub struct PackedChunk {
    chunk: Chunk,
    file: Option<(Arc<File>, u64)>,
    width: usize,
}

impl PackedChunk {
    fn decode(self) -> Result<Vec<u64>> {
        let (bytes, states) = match self.chunk {
            Chunk::Ram { bytes, states } => (bytes, states),
            Chunk::File { at, len, states } => (read_chunk(&self.file, at, len)?, states),
        };
        Ok(unpack(&bytes, states, self.width))
    }
}

impl<K: FpKey> FrontierStore<Store<K>> for Frontier {
    type Chunk = PackedChunk;
    fn empty(width: usize, chunk: usize) -> Self {
        Self::new(width, chunk)
    }
    fn states(&self) -> u64 {
        self.states
    }
    fn push(&mut self, store: &mut Store<K>, words: &[u64]) -> Result<()> {
        self.push(store, words)
    }
    fn seal(&mut self, store: &mut Store<K>) -> Result<()> {
        self.seal(store)
    }
    fn take_chunk(&mut self, store: &mut Store<K>) -> Result<Option<PackedChunk>> {
        let Some(chunk) = self.sealed.pop_front() else { return Ok(None) };
        let file = match &chunk {
            Chunk::Ram { bytes, .. } => {
                store.used -= bytes.len() as u64;
                None
            }
            Chunk::File { len, .. } => {
                store.stats.bytes_read += *len as u64;
                let (file, end) = self.file.as_ref().expect("file extent");
                Some((Arc::clone(file), *end))
            }
        };
        Ok(Some(PackedChunk { chunk, file, width: self.w }))
    }
    fn decode(chunk: PackedChunk) -> Result<Vec<u64>> {
        chunk.decode()
    }
    fn save(&self, out: &mut dyn Save) -> Result<()> {
        self.save(out)
    }
}

/// Expansion size shared by the local and partitioned level loops
pub(crate) struct Span {
    size: usize,
    streak: u32,
}

impl Span {
    pub(crate) fn new(chunk: usize) -> Self {
        Self { size: chunk, streak: 0 }
    }

    pub(crate) fn take(&self, remaining: usize) -> usize {
        remaining.min(self.size)
    }

    pub(crate) fn shrink(&mut self, attempted: usize) {
        self.size = (attempted / 2).max(1);
        self.streak = 0;
    }

    pub(crate) fn succeeded(&mut self, chunk: usize) {
        const GROW_AFTER: u32 = 16;
        if self.size < chunk {
            self.streak += 1;
            if self.streak == GROW_AFTER {
                self.size = self.size.saturating_mul(2).min(chunk);
                self.streak = 0;
            }
        }
    }
}

/// The level loop
struct Search<'e, K: FpKey, E: Engine<K> + ?Sized, V, X> {
    eng: &'e mut E,
    /// Words a state takes
    w: usize,
    check: &'e dyn Fn(u64, u32) -> Result<()>,
    table_full: u64,
    init_faults: Faults,
    /// `Shape::orbits`
    orbits: bool,
    /// `Shape::seed_checks`
    seed_checks: SeedChecks,
    /// Whether the level being searched is Init's and its states were checked before it
    /// (`SeedChecks::Checked`), so `sift` leaves its new states' invariants alone
    seed_checked: bool,
    store: V,
    key: std::marker::PhantomData<K>,
    /// Keys the hot tier may hold: an upper bound, as an insert that ran out of entries may
    /// have added part of its batch
    held: u64,
    /// Keys past which the hot tier is flushed
    limit: u64,
    /// Misses that make a batch
    batch: usize,
    /// Keys in a flush piece
    piece: u64,
    chunk: usize,
    span: Span,
    exec: X,
    reruns: u64,
    batches: u64,
    flushes: u64,
    levels: Option<Vec<Value>>,
    /// The write that failed while a level whose errors already stop the run kept its new
    /// states in the visited set, after which the level can no longer tell a new state from
    /// a copy, so it reports the failures it found before
    blind: Option<Report>,
}

/// Writes states into a frontier: a `Handover`'s states, put once
pub type Fill<'a> = Box<dyn FnOnce(&mut dyn Put) -> Result<()> + 'a>;

/// A search another engine began and hands over partway through a level: the plain CPU search,
/// once its auto-sized table can grow no further within its memory budget. Its visited states
/// are already in the store's runs and the engine's hot tier, which holds `held` of them
pub struct Handover<'a> {
    /// The levels before this one, with this one's depth and width counted
    pub tot: SpillTotals,
    /// Whether this level is Init's, whose states go through the engine unexpanded
    pub seed: bool,
    /// Writes this level's states not yet expanded, in order
    pub cur: Fill<'a>,
    /// Writes the next level's states found so far, every one of them visited
    pub next: Fill<'a>,
    /// Successors found so far that may be new or not, whose invariants are checked once the
    /// runs show which are new
    pub pending: Misses,
    /// Successors found so far that no run holds, each the first with its fingerprint, whose
    /// invariants were checked: they join the next level with no second check
    pub checked: Misses,
    /// What expanding the level's states before `cur` counted
    pub acc: Counts,
    /// Keys the engine's hot tier holds already
    pub held: u64,
}

/// Puts states into a frontier
struct Filling<'a> {
    f: &'a mut Frontier,
    store: &'a mut Store,
}

impl Put for Filling<'_> {
    fn put(&mut self, words: &[u64]) -> Result<()> {
        self.f.push(self.store, words)
    }
}

/// Runs the search of the model `shape` describes on `eng`, spilling through `cfg`, printing
/// and reporting each level's time with `levels`, and checkpointing through `ck`; the totals,
/// the tier's report and whether the run paused at a checkpoint
pub fn search<K: FpKey, E: Engine<K> + ?Sized>(
    eng: &mut E,
    shape: &Shape,
    cfg: &Config,
    threads: usize,
    levels: bool,
    ck: Option<&mut dyn Checkpoints>,
) -> Result<(SpillTotals, Value, bool)> {
    search_with::<K, _, _, Frontier, _>(eng, shape, Store::for_keys(cfg)?, cfg.ram, Threads(threads), levels, ck)
}

/// Runs the same level loop with caller-provided storage, queue and scheduler
pub fn search_with<K: FpKey, E: Engine<K> + ?Sized, V: VisitedStore<K>, F: FrontierStore<V>, X: Executor>(
    eng: &mut E,
    shape: &Shape,
    store: V,
    ram: u64,
    exec: X,
    levels: bool,
    mut ck: Option<&mut dyn Checkpoints>,
) -> Result<(SpillTotals, Value, bool)> {
    let w = shape.w;
    let mut s = Search::new(eng, shape, store, ram, exec);
    s.levels = levels.then(Vec::new);
    let (tot, cur) = match ck.as_deref_mut().and_then(|c| c.take_resume()) {
        Some(l) => {
            // the hot tier starts empty, with every saved key in runs
            s.store.restore(&*l, s.piece, &s.exec)?;
            let mut cur = F::empty(w, s.chunk);
            l.read_frontier(w, &mut |words| cur.push(&mut s.store, words))?;
            cur.seal(&mut s.store)?;
            (l.totals(), cur)
        }
        None => {
            let mut tot = SpillTotals::default();
            let mut cur = F::empty(w, s.chunk);
            cur.push(&mut s.store, shape.init)?;
            cur.seal(&mut s.store)?;
            let next = F::empty(w, s.chunk);
            let (c, cur) = s.level(cur, next, Misses::default(), Counts::default(), true, 0)?;
            // Init's states the CONSTRAINT rejects still count as generated, as in TLC
            tot.gen_all += shape.init_generated;
            tot.gen_in += c.gen_in;
            tot.init = cur.states();
            tot.distinct += cur.states();
            (tot, cur)
        }
    };
    s.finish(tot, cur, ck)
}

/// Carries on the search `h` hands over on `eng`, whose `store` holds every state visited so
/// far in its runs, for the model `shape` describes (whose Init, run before, it does not take),
/// checkpointing through `ck` from the next level boundary on; the totals, the tier's report
/// and whether the run paused at a checkpoint. `ram` is the store's host-memory budget
pub fn resume<E: Engine + ?Sized>(eng: &mut E, shape: &Shape, store: Store, ram: u64, threads: usize, h: Handover, ck: Option<&mut dyn Checkpoints>) -> Result<(SpillTotals, Value, bool)> {
    let w = shape.w;
    let mut s = Search::new(eng, shape, store, ram, Threads(threads));
    s.held = h.held;
    let mut tot = h.tot;
    let mut cur = Frontier::new(w, s.chunk);
    (h.cur)(&mut Filling { f: &mut cur, store: &mut s.store })?;
    cur.seal(&mut s.store)?;
    // the next level's states found so far are visited, so a run holds each and a later copy
    // is dropped as a duplicate
    let mut next = Frontier::new(w, s.chunk);
    (h.next)(&mut Filling { f: &mut next, store: &mut s.store })?;
    // the successors checked new are visited from now on, checked once
    s.commit(h.checked, &mut next)?;
    // the waiting successors are misses of the hot tier
    let (c, cur) = s.level(cur, next, h.pending, h.acc, h.seed, tot.depth)?;
    // `h.tot` counts Init's generated states already, and the seed level's engine counts none
    tot.gen_all += c.gen_all;
    tot.gen_in += c.gen_in;
    if h.seed {
        tot.init = cur.states;
    }
    tot.distinct += cur.states;
    // the level handed over runs to its end before the first boundary, so a checkpoint
    // holds whole levels as the plain search saves them
    s.finish(tot, cur, ck)
}

impl<'e, K: FpKey, E: Engine<K> + ?Sized, V: VisitedStore<K>, X: Executor> Search<'e, K, E, V, X> {
    /// A loop that reports no level times
    fn new(eng: &'e mut E, shape: &Shape<'e>, store: V, ram: u64, exec: X) -> Self {
        let w = shape.w;
        let g = eng.geo();
        let chunk = eng.chunk().max(1);
        Search {
            w,
            check: shape.check,
            table_full: shape.table_full,
            init_faults: shape.init_faults,
            orbits: shape.orbits,
            seed_checks: shape.seed_checks,
            seed_checked: false,
            store,
            held: 0,
            limit: ((g.nb * g.per as u64) as f64 * FLUSH_LOAD).max(1.0) as u64,
            batch: batch_len(w + K::WORDS - 1, chunk, ram),
            piece: (ram / 4 / K::BYTES).max(MIN_PIECE),
            chunk,
            span: Span::new(chunk),
            exec, key: std::marker::PhantomData, batches: 0, flushes: 0, reruns: 0,
            levels: None,
            blind: None,
            eng,
        }
    }

    /// Runs the levels from `cur` on, saving each boundary through `ck`; the totals, the
    /// tier's report and whether the run paused at a checkpoint
    fn finish<F: FrontierStore<V>>(mut self, mut tot: SpillTotals, mut cur: F, mut ck: Option<&mut dyn Checkpoints>) -> Result<(SpillTotals, Value, bool)> {
        let mut paused = false;
        while cur.states() > 0 {
            // a checkpoint takes the hot tier's keys as runs, so every saved key is in one
            if let Some(ck) = ck.as_deref_mut()
                && ck.boundary(&tot, &mut |st| {
                    self.flush()?;
                    self.store.flush()?;
                    self.store.save(st)?;
                    cur.save(st)
                })?
            {
                paused = true;
                break;
            }

            tot.depth += 1;
            tot.widest = tot.widest.max(cur.states());
            self.eng.progress(tot.depth, tot.gen_all, tot.distinct, cur.states());
            let next = F::empty(self.w, self.chunk);
            let (c, next) = self.level(cur, next, Misses::default(), Counts::default(), false, tot.depth)?;
            tot.gen_all += c.gen_all;
            tot.gen_in += c.gen_in;
            tot.distinct += next.states();
            cur = next;
        }

        let mut report = self.store.report();
        report["batches"] = json!(self.batches);
        report["reruns"] = json!(self.reruns);
        report["flushes"] = json!(self.flushes);
        report["hot_limit"] = json!(self.limit);
        report["batch"] = json!(self.batch);
        report["chunk"] = json!(self.chunk);
        if let Some(l) = self.levels.take() {
            report["levels"] = json!(l);
        }

        Ok((tot, report, paused))
    }

    /// Expands every state of `cur`, a level at `depth`, onto `next` (which may already hold
    /// some of the level's new states, with `misses` and `acc` what was found before); what the
    /// expansion counted and the next level. A level's errors are reported once all of it has
    /// run, as the plain search reports them
    fn level<F: FrontierStore<V>>(&mut self, mut cur: F, mut next: F, mut misses: Misses<K>, mut acc: Counts, seed: bool, depth: u64) -> Result<(Counts, F)> {
        self.eng.begin_level(depth);
        let t = Instant::now();
        let width = cur.states();
        if seed {
            // first, so a level that ends the run early weighs them too; a level handed over
            // from the plain search may hold them already, which adding again leaves unchanged
            acc.expand.add(self.init_faults);
        }
        self.seed_checked = seed && self.seed_checks == SeedChecks::Checked;
        let mut full = false;
        let limit = (64 << 20) / self.chunk.saturating_mul(self.w).saturating_mul(8).max(1);
        loop {
            let blocks = cur.read_batch(&mut self.store, &self.exec, limit)?;
            if blocks.is_empty() { break; }
            for words in blocks {
                self.expand(&words, seed, &mut misses, &mut acc, &mut next, &mut full)?;
            }
        }

        // the level's errors together, so a deadlock or a failed invariant outranks an overflow
        // whichever chunk found it, and any of them a full table. They are checked before
        // anything more is written, so a failing write cannot take the place of the failure
        if full {
            eprintln!("one state's successors overflow the level table (--slots) or the candidate buffer (--candidates)");
        }
        // the last misses' invariants count among the level's errors, which only the runs'
        // reads come before
        let fresh = if self.settled(&acc, full) { Misses::default() } else { self.sift(&mut misses, &mut acc)? };
        if let Some(e) = self.blind.take() {
            eprintln!("warning: a spill write failed once the level had already failed ({e:#}), so the level's later states went unchecked and TLC may report another of its failures");
        }
        let f = self.faults(&acc, full);
        (self.check)(f.err, f.inv)?;
        self.commit(fresh, &mut next)?;
        next.seal(&mut self.store)?;
        self.eng.end_level()?;
        if let Some(l) = &mut self.levels {
            let ms = t.elapsed().as_secs_f64() * 1e3;
            eprintln!("level {depth} states {width} new {} ms {ms:.3}", next.states());
            l.push(json!([depth, width, next.states(), ms]));
        }

        Ok((acc, next))
    }

    /// Expands one chunk in spans of `span` states, running a span again in halves when the
    /// engine overflows; the span stays small while the model's branching needs it, as each
    /// overflow costs a wasted expansion. A batch of misses drains into `next` once it is full,
    /// after any span, so a chunk's misses never gather past one batch and one span, unless the
    /// level already stops the run, when they are dropped. Sets `full` when a single state's
    /// successors overflow the engine, which stops the run once the level is done
    fn expand<F: FrontierStore<V>>(&mut self, words: &[u64], seed: bool, out: &mut Misses<K>, acc: &mut Counts, next: &mut F, full: &mut bool) -> Result<()> {
        let w = self.w;
        let n = words.len() / w;
        let mut a = 0;
        while a < n {
            let b = a + self.span.take(n - a);
            let kept = out.fps.len();
            match self.eng.expand(&words[a * w..b * w], seed, out)? {
                // under a SYMMETRY or VIEW a miss past the overflow may be a copy of a
                // successor it dropped, which TLC never checks, so such a level keeps only its
                // states' own faults, as below, and its misses are dropped unchecked
                Expanded::Done(c) if *full && !self.orbits => {
                    acc.gen_all += c.gen_all;
                    acc.gen_in += c.gen_in;
                    self.past_overflow(Overflowed { before: c.expand, after: Faults::default() }, out, kept, acc)?;
                    a = b;
                }
                Expanded::Done(c) => {
                    acc.add(c);
                    a = b;
                    self.spanned(out, acc, next, *full)?;
                    self.span.succeeded(self.chunk);
                }
                Expanded::Overflow(_) if b - a == 1 && self.eng.grow_level()? => {
                    // the state runs again whole, its successors' faults found again
                    out.truncate(kept, w);
                    self.reruns += 1;
                    self.span.shrink(1);
                }
                Expanded::Overflow(o) if b - a == 1 && *full && !self.orbits => {
                    self.past_overflow(o, out, kept, acc)?;
                    a = b;
                }
                Expanded::Overflow(o) if b - a == 1 => {
                    // a state of the level that deadlocks or fails an invariant outranks the
                    // full table, as in the plain search; this state's successors the engine
                    // did not keep as misses are dropped, and the first failure it found past
                    // them counts only where none before did
                    acc.expand.add(o.before);
                    if !self.orbits && self.failed(o.after) {
                        acc.late = o.after;
                    }
                    *full = true;
                    a = b;
                    self.spanned(out, acc, next, *full)?;
                }
                Expanded::Overflow(_) => {
                    out.truncate(kept, w);
                    self.reruns += 1;
                    self.span.shrink(b - a);
                }
            }
        }

        Ok(())
    }

    /// Drains the batch of misses `out` once a span has run and the batch is full, so a
    /// chunk's misses never gather past one batch and one span, or drops them when the
    /// level's errors are already the run's
    fn spanned<F: FrontierStore<V>>(&mut self, out: &mut Misses<K>, acc: &mut Counts, next: &mut F, full: bool) -> Result<()> {
        if self.settled(acc, full) {
            // the level ends the run, so nothing more goes to the store, where a failing write
            // could take the place of the failure
            out.words.clear();
            out.fps.clear();
        } else if out.fps.len() >= self.batch {
            self.drain(out, acc, next, full)?;
        }
        Ok(())
    }

    /// Weighs a span that ran past the level's first overflow, which stops the run once the
    /// level ends. Every state checked before that overflow precedes the span in Next's order,
    /// and so does every earlier span past it, so the span's failures count, as the level's
    /// `late` one, only where none of theirs failed. Its misses are checked here and dropped,
    /// as no next level needs them
    fn past_overflow(&mut self, o: Overflowed, out: &mut Misses<K>, kept: usize, acc: &mut Counts) -> Result<()> {
        let mut span = Misses { words: out.words.split_off(kept * self.w), fps: out.fps.split_off(kept) };
        if self.failed(acc.late) {
            return Ok(());
        }

        let mut found = Counts { expand: o.before, ..Counts::default() };
        self.sift(&mut span, &mut found)?;
        let mut f = found.expand;
        f.add(found.reached);
        // a lone state's failure past its own overflow follows every kept successor of it
        if !self.failed(f) {
            f = o.after;
        }
        if self.failed(f) {
            acc.late = f;
        }
        Ok(())
    }

    /// Whether `f` holds a failure that stops the run
    fn failed(&self, f: Faults) -> bool {
        f.err != 0 && (self.check)(f.err, f.inv).is_err()
    }

    /// The errors a level found so far, `full` when one state's successors overflowed: those
    /// found before it, or, where none of them fails, the first found past it (`Counts::late`)
    fn faults(&self, acc: &Counts, full: bool) -> Faults {
        let mut f = acc.expand;
        f.add(acc.reached);
        if full {
            if !self.failed(f) {
                f.add(acc.late);
            }
            f.err |= self.table_full;
        }
        f
    }

    /// Whether the errors a level found so far stop the run once it ends
    fn stops(&self, acc: &Counts, full: bool) -> bool {
        let f = self.faults(acc, full);
        f.err != 0 && (self.check)(f.err, f.inv).is_err()
    }

    /// Whether the errors a level found so far are the ones the run stops with, so its misses
    /// need no more sifting. Under `check_new` they are only once the visited set lacks a state
    /// the level found: a write failed, or, where a fingerprint stands for several states, one
    /// state's successors overflowed and some were dropped, after which any miss of the level
    /// not yet checked, found before the overflow or after, may be a copy of a dropped one
    /// that fails an invariant TLC never checks; they are dropped unchecked and unwritten, and
    /// the expansion's faults and the failures checked before stand. Otherwise a new state's
    /// failed invariant outranks an overflow or a full table and an earlier invariant a later
    /// one, and only states the hot tier holds stay out of later batches, so the level drains
    /// to its end
    fn settled(&self, acc: &Counts, full: bool) -> bool {
        self.blind.is_some() || (self.orbits && full) || (!self.eng.checks_new() && self.stops(acc, full))
    }

    /// Drops the misses some run or an earlier miss of the batch holds, counts the faults of the
    /// rest in `acc`, and appends them to `next` in the order they were found and adds them to
    /// the hot tier, unless the level's errors so far stop the run (`full` as `faults` takes
    /// it), when they go to the hot tier alone
    fn drain<F: FrontierStore<V>>(&mut self, m: &mut Misses<K>, acc: &mut Counts, next: &mut F, full: bool) -> Result<()> {
        let fresh = self.sift(m, acc)?;
        if self.stops(acc, full) {
            // no next level needs them, but the visited set does: a later copy of one, under a
            // SYMMETRY or VIEW maybe a different state that fails another invariant, must be
            // dropped as TLC drops it. A failed write here leaves the failure already found as
            // the run's, never the write's error
            if let Err(e) = self.insert(&fresh.words, &fresh.fps) {
                self.blind = Some(e);
            }
            return Ok(());
        }

        self.commit(fresh, next)
    }

    /// Takes the misses that no run or earlier miss of the batch holds out of
    /// `m`, in the order they were found, and counts their faults in `acc`
    fn sift(&mut self, m: &mut Misses<K>, acc: &mut Counts) -> Result<Misses<K>> {
        let n = m.fps.len();
        if n == 0 {
            return Ok(Misses::default());
        }

        self.batches += 1;
        let mut keep = vec![false; n];
        {
            let mut pairs: Vec<(K, u64)> = m.fps.iter().enumerate().map(|(i, &f)| (f, i as u64)).collect();
            par_sort_with(&mut pairs, |p| p.0.leading(), &self.exec);
            pairs.dedup_by_key(|p| p.0);
            let q: Vec<K> = pairs.iter().map(|p| p.0).collect();
            let found = self.store.filter_batch(&q, &self.exec)?;
            if found.len() != q.len() { bail!("visited filter returned a partial batch") }
            for (p, f) in pairs.iter().zip(found) {
                if !f {
                    keep[p.1 as usize] = true;
                }
            }
        }

        // the kept misses move to the front of `m` in order and leave with its buffers, so a
        // batch of wide states is held once rather than beside a copy of what it keeps
        let w = self.w;
        let mut kept = 0;
        for i in (0..n).filter(|&i| keep[i]) {
            if i != kept {
                m.words.copy_within(i * w..(i + 1) * w, kept * w);
                m.fps[kept] = m.fps[i];
            }
            kept += 1;
        }
        m.words.truncate(kept * w);
        m.fps.truncate(kept);
        let out = std::mem::take(m);
        if !self.seed_checked {
            acc.reached.add(self.eng.check_new(&out.words)?);
        }
        Ok(out)
    }

    /// Appends new states to `next` and adds them to the hot tier
    fn commit<F: FrontierStore<V>>(&mut self, fresh: Misses<K>, next: &mut F) -> Result<()> {
        next.push(&mut self.store, &fresh.words)?;
        self.insert(&fresh.words, &fresh.fps)
    }

    /// Adds new states to the hot tier, growing or flushing it whenever it would pass `limit`
    fn insert(&mut self, words: &[u64], fps: &[K]) -> Result<()> {
        let w = self.w;
        let mut i = 0;
        while i < fps.len() {
            if self.held >= self.limit {
                self.make_room()?;
            }

            let mut take = (fps.len() - i).min(self.limit.saturating_sub(self.held) as usize);
            if take == 0 {
                self.flush()?;
                continue;
            }
            loop {
                let was = self.held;
                self.held += take as u64;
                if self.eng.insert(&words[i * w..(i + take) * w], &fps[i..i + take])? == 0 {
                    break;
                }

                // what went in moves to a run (or a bigger hot tier) with the rest of the hot
                // tier, and the batch goes again: a key both a run and the hot tier hold is
                // dropped when their runs merge, and one the hot tier holds twice takes an entry
                // more but answers lookups alike, and a flush's sort drops the copy
                let grew = self.make_room()?;
                if was == 0 && !grew {
                    if take == 1 {
                        bail!("checker error: compact set full: an empty compact set of {} buckets found no entry for a state", self.eng.geo().nb);
                    }

                    take /= 2;
                }
            }

            i += take;
        }

        Ok(())
    }

    /// Makes room in the hot tier: grows it when the engine can, else flushes it into runs;
    /// whether it grew
    fn make_room(&mut self) -> Result<bool> {
        let (store, exec) = (&mut self.store, &self.exec);
        let mut lost = 0u64;
        let grew = self.eng.grow_hot(&mut |mut keys| {
            lost += keys.len() as u64;
            par_sort_with(&mut keys, |k| k.leading(), exec);
            keys.dedup();
            store.insert_batch(keys)
        })?;
        if grew {
            let g = self.eng.geo();
            self.limit = ((g.nb.saturating_mul(u64::from(g.per))) as f64 * FLUSH_LOAD).max(1.0) as u64;
            self.held -= lost.min(self.held);
            return Ok(true);
        }

        self.flush()?;
        Ok(false)
    }

    /// Moves every key of the hot tier into runs, and empties it
    fn flush(&mut self) -> Result<()> {
        if self.held == 0 {
            return Ok(());
        }

        self.flushes += 1;
        let (store, exec) = (&mut self.store, &self.exec);
        self.eng.flush_hot(self.piece, &mut |mut keys| {
            par_sort_with(&mut keys, |k| k.leading(), exec);
            keys.dedup();
            store.insert_batch(keys)
        })?;
        self.held = 0;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeSet, HashSet};

    use super::*;

    #[test]
    fn expansion_recovers_after_a_high_fanout_state() {
        let mut span = Span::new(3);
        span.shrink(3);
        assert_eq!(span.take(3), 1);
        for _ in 0..16 {
            span.succeeded(3);
        }
        assert_eq!(span.take(3), 2);
        for _ in 0..16 {
            span.succeeded(3);
        }
        assert_eq!(span.take(4), 3);
    }

    fn rng(mut x: u64) -> impl FnMut() -> u64 {
        move || {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
    }

    fn dir(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/spill-tests").join(name)
    }

    /// An engine over one-word states whose successor is the state plus one and fails an
    /// invariant; on its first expansion past Init it deletes the spill directory, as a disk
    /// lost mid-search would, so every later write fails
    struct LosesDisk {
        dir: PathBuf,
    }

    impl Engine for LosesDisk {
        fn chunk(&self) -> usize {
            1
        }

        fn geo(&self) -> cset::Geo {
            cset::Geo::new(cset::MIN_NB)
        }

        fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
            let mut c = Counts::default();
            for &x in words {
                let next = if seed { x } else { x + 1 };
                out.words.push(next);
                out.fps.push(next.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
                c.gen_all += 1;
                c.gen_in += 1;
            }
            if !seed {
                std::fs::remove_dir_all(&self.dir)?;
                c.reached = Faults { err: 1, inv: 1 };
            }
            Ok(Expanded::Done(c))
        }

        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }

        fn insert(&mut self, _words: &[u64], _fps: &[u64]) -> Result<u64> {
            Ok(0)
        }

        fn flush_hot(&mut self, _piece: u64, _f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
            Ok(())
        }
    }

    /// A level's failure is the run's error even when the disk fails as the level ends
    #[test]
    fn a_failed_write_cannot_hide_the_level_s_failure() {
        let cfg = Config { dir: dir("loses-disk"), ram: 0 };
        let mut eng = LosesDisk { dir: cfg.dir.clone() };
        let check = |err: u64, inv: u32| -> Result<()> {
            if err != 0 {
                bail!("checker error: invariant {inv} violated");
            }
            Ok(())
        };
        let shape = Shape { w: 1, init: &[0], init_generated: 1, check: &check, table_full: 8, init_faults: Faults::default(), orbits: false, seed_checks: SeedChecks::Check };
        let err = search(&mut eng, &shape, &cfg, 1, false, None).expect_err("the invariant fails");
        assert_eq!(err.to_string(), "checker error: invariant 1 violated");
    }

    /// An engine over one-word states whose new states' invariants `check_new` checks: Init's
    /// state has a batch's worth of successors, and checking them fails an invariant and
    /// deletes the spill directory, as a disk lost or full just then would, so writing them
    /// to the next frontier fails
    struct LosesDiskOnCheck {
        dir: PathBuf,
    }

    impl Engine for LosesDiskOnCheck {
        fn chunk(&self) -> usize {
            1
        }

        fn geo(&self) -> cset::Geo {
            cset::Geo::new(cset::MIN_NB)
        }

        fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
            let mut c = Counts::default();
            for &x in words {
                let n = if seed { 1 } else { MIN_BATCH as u64 + 1 };
                for i in 0..n {
                    let next = if seed { x } else { x + 1 + i };
                    out.words.push(next);
                    out.fps.push(next.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
                    c.gen_all += 1;
                    c.gen_in += 1;
                }
            }
            Ok(Expanded::Done(c))
        }

        fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
            if words.iter().all(|&x| x == 0) {
                return Ok(Faults::default());
            }

            let _ = std::fs::remove_dir_all(&self.dir);
            Ok(Faults { err: 1, inv: 1 })
        }

        fn checks_new(&self) -> bool {
            true
        }

        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }

        fn insert(&mut self, _words: &[u64], _fps: &[u64]) -> Result<u64> {
            Ok(0)
        }

        fn flush_hot(&mut self, _piece: u64, _f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
            Ok(())
        }
    }

    /// A batch drained partway through a level whose states fail an invariant goes to no
    /// file, so a failing write cannot take the failure's place
    #[test]
    fn a_failed_write_cannot_hide_a_failure_found_mid_level() {
        let cfg = Config { dir: dir("loses-disk-on-check"), ram: 0 };
        let mut eng = LosesDiskOnCheck { dir: cfg.dir.clone() };
        let check = |err: u64, inv: u32| -> Result<()> {
            if err != 0 {
                bail!("checker error: invariant {inv} violated");
            }
            Ok(())
        };
        let shape = Shape { w: 1, init: &[0], init_generated: 1, check: &check, table_full: 8, init_faults: Faults::default(), orbits: false, seed_checks: SeedChecks::Check };
        let err = search(&mut eng, &shape, &cfg, 1, false, None).expect_err("the invariant fails");
        assert_eq!(err.to_string(), "checker error: invariant 1 violated");
    }

    /// An engine over one-word states each of whose successors overflow the level table,
    /// which keeps a quarter of a batch of them as misses for `check_new`, as the CPU engine
    /// does; it notes the most misses it was ever handed and the batches it checked
    struct AlwaysFull {
        most: usize,
        checked: usize,
    }

    impl Engine for AlwaysFull {
        fn chunk(&self) -> usize {
            1
        }

        fn geo(&self) -> cset::Geo {
            cset::Geo::new(cset::MIN_NB)
        }

        fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
            self.most = self.most.max(out.fps.len());
            if seed {
                out.words.extend_from_slice(words);
                out.fps.extend(words.iter().map(|x| x.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1));
                return Ok(Expanded::Done(Counts { gen_all: words.len() as u64, gen_in: words.len() as u64, ..Default::default() }));
            }

            for &x in words {
                for i in 0..MIN_BATCH as u64 / 4 {
                    let next = (x << 32) + i + 1;
                    out.words.push(next);
                    out.fps.push(next.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
                }
            }
            Ok(Expanded::Overflow(Overflowed::default()))
        }

        fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
            self.checked += usize::from(!words.is_empty());
            Ok(Faults::default())
        }

        fn checks_new(&self) -> bool {
            true
        }

        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }

        fn insert(&mut self, _words: &[u64], _fps: &[u64]) -> Result<u64> {
            Ok(0)
        }

        fn flush_hot(&mut self, _piece: u64, _f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
            Ok(())
        }
    }

    /// The misses of states whose successors overflow the level table one after another
    /// drain once they make a batch, so they never gather past a batch and a span, as those
    /// of states that fit do not; a budget of nothing keeps the batch at its smallest
    #[test]
    fn overflowing_states_keep_their_misses_within_a_batch() {
        let cfg = Config { dir: dir("always-full"), ram: 0 };
        let mut eng = AlwaysFull { most: 0, checked: 0 };
        let check = |err: u64, _inv: u32| -> Result<()> {
            if err != 0 {
                bail!("checker error: table full");
            }
            Ok(())
        };
        let init: Vec<u64> = (1..=40).collect();
        let shape = Shape { w: 1, init: &init, init_generated: 40, check: &check, table_full: 8, init_faults: Faults::default(), orbits: false, seed_checks: SeedChecks::Check };
        let err = search(&mut eng, &shape, &cfg, 1, false, None).expect_err("the table is full");
        assert_eq!(err.to_string(), "checker error: table full");
        assert!(eng.most <= MIN_BATCH + MIN_BATCH / 4, "{} misses gathered", eng.most);
        // 40 states of a quarter batch each drain as about ten batches, not one at the end
        assert!(eng.checked >= 9, "{} batches checked", eng.checked);
    }

    /// The fingerprint of a one-word state of `CopyFails`, which a copy's mark leaves out
    fn copy_fp(x: u64) -> u64 {
        (x & !COPY).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1
    }

    /// The bit that marks a state of `CopyFails` as a copy of the state without it
    const COPY: u64 = 1 << 63;

    /// An engine over one-word states, after `WithheldCopy.tla`, whose hot tier drops the
    /// successors it holds, as the CPU engine's does: state `x` of a level has a quarter of a
    /// batch of new successors, the very first of which fails invariant 2, while state 40's
    /// one successor is a copy of state 5's first, as a SYMMETRY copy is, that fails
    /// invariant 1 where the state it copies does not
    struct CopyFails {
        hot: HashSet<u64>,
    }

    impl Engine for CopyFails {
        fn chunk(&self) -> usize {
            1
        }

        fn geo(&self) -> cset::Geo {
            cset::Geo::new(cset::MIN_NB)
        }

        fn expand(&mut self, words: &[u64], _seed: bool, out: &mut Misses) -> Result<Expanded> {
            let mut c = Counts::default();
            for &x in words {
                let succ: Vec<u64> = if x == 40 { vec![COPY | ((5 << 32) + 1)] } else { (1..=MIN_BATCH as u64 / 4).map(|i| (x << 32) + i).collect() };
                for next in succ {
                    c.gen_all += 1;
                    c.gen_in += 1;
                    if !self.hot.contains(&copy_fp(next)) {
                        out.words.push(next);
                        out.fps.push(copy_fp(next));
                    }
                }
            }
            Ok(Expanded::Done(c))
        }

        fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
            let mut f = Faults::default();
            for &x in words {
                if x & COPY != 0 {
                    f.add(Faults { err: 1, inv: 1 });
                } else if x == (1 << 32) + 1 {
                    f.add(Faults { err: 1, inv: 2 });
                }
            }
            Ok(f)
        }

        fn checks_new(&self) -> bool {
            true
        }

        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }

        fn insert(&mut self, _words: &[u64], fps: &[u64]) -> Result<u64> {
            self.hot.extend(fps);
            Ok(0)
        }

        fn flush_hot(&mut self, _piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
            f(self.hot.drain().collect())
        }
    }

    /// A level that fails from its first batch on still drops a later copy of any state it
    /// reached, however many it reached, so a copy that would fail another invariant is never
    /// checked, as TLC never checks it; the states it reached go to runs past the hot tier,
    /// not to memory of their own
    #[test]
    fn a_failing_level_drops_every_later_copy() {
        let cfg = Config { dir: dir("copy-fails"), ram: 0 };
        let mut eng = CopyFails { hot: HashSet::new() };
        let check = |err: u64, inv: u32| -> Result<()> {
            if err != 0 {
                bail!("checker error: invariant {inv} violated");
            }
            Ok(())
        };
        let shape = Shape { w: 1, init: &[], init_generated: 0, check: &check, table_full: 8, init_faults: Faults::default(), orbits: false, seed_checks: SeedChecks::Check };
        let mut s = Search::new(&mut eng, &shape, Store::new(&cfg, 1).unwrap(), cfg.ram, Threads(1));
        let mut cur = Frontier::new(1, s.chunk);
        cur.push(&mut s.store, &(1..=40).collect::<Vec<u64>>()).unwrap();
        cur.seal(&mut s.store).unwrap();
        let Err(err) = s.level(cur, Frontier::new(1, s.chunk), Misses::default(), Counts::default(), false, 1) else {
            panic!("the invariant fails");
        };
        assert_eq!(err.to_string(), "checker error: invariant 2 violated");
        assert!(s.flushes > 0, "the level's states stayed in the hot tier");
    }

    /// An engine over one-word states `s << 32 | i` whose fingerprint leaves `s` out, so states
    /// that differ only there are SYMMETRY copies. State 1 has the successors 0 to 3, through a
    /// candidate buffer of two; state 2 has one successor, a copy of state 1's last, that fails
    /// an invariant (OverflowOrbit in the CLI's specs); state 3 deadlocks
    struct OrbitDrop {
        hot: HashSet<u64>,
        /// The states each `check_new` call took
        checked: Vec<usize>,
        /// A spill directory deleted once a span overflows, as a disk lost just then would be
        lose_on_overflow: Option<PathBuf>,
    }

    impl Engine for OrbitDrop {
        fn chunk(&self) -> usize {
            1
        }

        fn geo(&self) -> cset::Geo {
            cset::Geo::new(cset::MIN_NB)
        }

        fn expand(&mut self, words: &[u64], _seed: bool, out: &mut Misses) -> Result<Expanded> {
            let x = words[0];
            let succ: Vec<u64> = match x {
                1 => (0..4).map(|i| (1 << 32) | i).collect(),
                2 => vec![(2 << 32) | 3],
                _ => Vec::new(),
            };
            for &next in succ.iter().take(2) {
                let fp = next & 0xffff_ffff;
                if !self.hot.contains(&fp) {
                    out.words.push(next);
                    out.fps.push(fp);
                }
            }
            if succ.len() > 2 {
                if let Some(d) = self.lose_on_overflow.take() {
                    std::fs::remove_dir_all(d)?;
                }
                return Ok(Expanded::Overflow(Overflowed::default()));
            }
            let expand = Faults { err: if succ.is_empty() { 16 } else { 0 }, inv: 0 };
            Ok(Expanded::Done(Counts { gen_all: 1, gen_in: 1, expand, ..Counts::default() }))
        }

        fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
            self.checked.push(words.len());
            let mut f = Faults::default();
            for &x in words.iter().filter(|&&x| x >> 32 == 2) {
                f.add(Faults { err: 1, inv: (x >> 32) as u32 });
            }
            Ok(f)
        }

        fn checks_new(&self) -> bool {
            true
        }

        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }

        fn insert(&mut self, _words: &[u64], fps: &[u64]) -> Result<u64> {
            self.hot.extend(fps);
            Ok(0)
        }

        fn flush_hot(&mut self, _piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
            f(self.hot.drain().collect())
        }
    }

    /// Where a fingerprint stands for an orbit, a successor the candidate buffer dropped may
    /// share its orbit with another state of the level, which is then no new orbit and never
    /// checked. The level's states need not run in TLC's order, as CUDA's filter appends them in
    /// any order, so the copy may come before the overflow as well as after: no miss of the
    /// level is checked or written once a state's successors were dropped, and the run stops on
    /// the full buffer, or on a deadlock the expansion found, which a disk lost just then
    /// cannot replace. Without orbits the copy is a state of its own, which TLC checks too, and
    /// its failure past the overflow counts as none before it failed
    #[test]
    fn an_overflow_never_checks_a_copy_of_a_dropped_successor() {
        let check = |err: u64, inv: u32| -> Result<()> {
            if err & 16 != 0 {
                bail!("checker error: deadlock");
            }
            if err & 1 != 0 {
                bail!("checker error: invariant {inv} violated");
            }
            if err & 8 != 0 {
                bail!("checker error: table full");
            }
            Ok(())
        };
        /// A level of `states`, with or without orbits and a disk lost on the overflow; the
        /// error it stops with and the states each check took
        struct Case {
            name: &'static str,
            orbits: bool,
            states: [u64; 2],
            lose: bool,
            want: &'static str,
            checked: &'static [usize],
        }
        let case = |name, orbits, states, lose, want, checked| Case { name, orbits, states, lose, want, checked };
        let cases = [
            case("orbit-drop", true, [1, 2], false, "checker error: table full", &[]),
            case("orbit-drop-late", true, [2, 1], false, "checker error: table full", &[]),
            case("orbit-drop-lost-disk", true, [1, 3], true, "checker error: deadlock", &[]),
            // state 2's span runs past the overflow and is weighed alone, before the level
            // checks state 1's kept misses
            case("orbit-drop-plain", false, [1, 2], false, "checker error: invariant 2 violated", &[1, 2]),
        ];
        for Case { name, orbits, states, lose, want, checked } in cases {
            let cfg = Config { dir: dir(name), ram: 0 };
            let mut eng = OrbitDrop { hot: HashSet::new(), checked: Vec::new(), lose_on_overflow: lose.then(|| cfg.dir.clone()) };
            let shape = Shape { w: 1, init: &[], init_generated: 0, check: &check, table_full: 8, init_faults: Faults::default(), orbits, seed_checks: SeedChecks::Check };
            let mut s = Search::new(&mut eng, &shape, Store::new(&cfg, 1).unwrap(), cfg.ram, Threads(1));
            let mut cur = Frontier::new(1, s.chunk);
            cur.push(&mut s.store, &states).unwrap();
            cur.seal(&mut s.store).unwrap();
            let Err(err) = s.level(cur, Frontier::new(1, s.chunk), Misses::default(), Counts::default(), false, 1) else {
                panic!("{name}: the level stops");
            };
            assert_eq!(err.to_string(), want, "{name}");
            assert_eq!(eng.checked, checked, "{name}");
        }
    }

    #[test]
    fn par_sort_matches_a_plain_sort() {
        let mut r = rng(3);
        let mut v: Vec<(u64, u64)> = (0..300_000).map(|i| (r() >> (i % 7), i)).collect();
        let mut want = v.clone();
        want.sort_unstable();
        par_sort(&mut v, |p| p.0, 8);
        assert_eq!(v, want);
    }

    #[test]
    #[should_panic(expected = "par_sort key changed between passes")]
    fn par_sort_panics_when_key_changes_past_end() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let n = 1 << 16;
        let mut v = vec![0u8; n];
        let calls = AtomicUsize::new(0);
        par_sort(
            &mut v,
            |_| if calls.fetch_add(1, Ordering::Relaxed) < n { 0 } else { u64::MAX },
            2,
        );
    }

    #[test]
    #[should_panic(expected = "par_sort key changed between passes")]
    fn par_sort_panics_when_key_crosses_into_another_workers_bucket() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let n = 1 << 16;
        let mut v = vec![1u8; n];
        v[0] = 0;
        v[n / 2] = 0;
        let calls = AtomicUsize::new(0);
        par_sort(
            &mut v,
            |x| {
                if calls.fetch_add(1, Ordering::Relaxed) < n && *x != 0 {
                    1 << 54
                } else {
                    0
                }
            },
            2,
        );
    }

    /// Runs in memory and in files, merged and looked up, against a set that holds the same
    /// keys; a budget of a few runs puts some of each kind in play
    #[test]
    fn runs_answer_lookups_like_a_set() {
        for (budget, threads) in [(0, 1), (40_000, 3), (1 << 30, 4)] {
            let cfg = Config { dir: dir(&format!("runs-{budget}")), ram: budget };
            let mut st = Store::new(&cfg, threads).unwrap();
            let mut r = rng(budget + 1);
            let mut all = BTreeSet::new();
            for round in 0..40 {
                // runs of uneven sizes, some overlapping keys already held
                let n = 1 + (r() % 30_000) as usize;
                let mut keys: Vec<u64> = (0..n).map(|_| r() % (1 << 40)).collect();
                if round > 0 {
                    keys.extend(all.iter().copied().step_by(97).take(500));
                }

                keys.sort_unstable();
                keys.dedup();
                all.extend(keys.iter().copied());
                st.add_run(keys).unwrap();
            }

            // runs not yet merged may share keys; one merge of them all leaves each once
            let total: u64 = st.runs.iter().map(|r| r.len).sum();
            assert!(total >= all.len() as u64);
            assert!(st.runs.len() <= 2 + (all.len() as f64).log2() as usize, "{} runs", st.runs.len());
            if budget == 0 {
                assert!(st.runs.iter().all(|r| matches!(r.at, Place::File { .. })));
            }

            // half present, half absent, in one sorted batch and then in sparse ones
            let mut q: Vec<u64> = all.iter().copied().step_by(3).collect();
            q.extend((0..50_000).map(|_| r() % (1 << 40)));
            q.extend([0, u64::MAX, *all.first().unwrap(), *all.last().unwrap()]);
            q.sort_unstable();
            q.dedup();
            let found = st.lookup(&q, &Threads(threads)).unwrap();
            for (k, f) in q.iter().zip(&found) {
                assert_eq!(*f, all.contains(k), "key {k} budget {budget}");
            }

            let sparse: Vec<u64> = q.iter().copied().step_by(5000).collect();
            let found = st.lookup(&sparse, &Threads(threads)).unwrap();
            for (k, f) in sparse.iter().zip(&found) {
                assert_eq!(*f, all.contains(k));
            }

            while st.runs.len() > 1 {
                let b = st.runs.pop().unwrap();
                let a = st.runs.pop().unwrap();
                let m = st.merge(a, b).unwrap();
                st.runs.push(m);
            }

            assert_eq!(st.runs[0].len, all.len() as u64, "merges drop shared keys");
            let mut back = Vec::new();
            let mut rd = Reader::new(&st.runs[0]);
            while let Some(k) = rd.next().unwrap() {
                back.push(k);
            }

            assert!(back.iter().copied().eq(all.iter().copied()));
        }
    }

    /// The chunks of `words` (states of `w` words) packed `chunk` states each, as a frontier
    /// seals them
    fn packed_chunks(words: &[u64], w: usize, chunk: usize) -> Vec<Vec<u8>> {
        words
            .chunks(w * chunk)
            .map(|c| {
                let mut p = Packer::new(w);
                c.chunks(w).for_each(|s| p.push(s));
                p.into_bytes()
            })
            .collect()
    }

    #[test]
    fn frontier_chunks_round_trip_through_files() {
        let mut r = rng(7);
        // states of 3 words that change a little from one to the next, and now and then a lot
        let mut s = [0u64; 3];
        let words: Vec<u64> = (0..2000)
            .flat_map(|i| {
                s[i % 3] ^= 1 << (r() % 64);
                if i % 97 == 0 {
                    s = [r(), r(), r()];
                }
                s
            })
            .collect();
        let sizes: Vec<u64> = packed_chunks(&words, 3, 128).iter().map(|c| c.len() as u64).collect();
        // no room, room for the first three chunks, room for all
        for (name, ram, in_files) in [("frontier-0", 0, sizes.len()), ("frontier-3", sizes[..3].iter().sum(), sizes.len() - 3), ("frontier-all", 1 << 30, 0)] {
            let cfg = Config { dir: dir(name), ram };
            let mut st = Store::new(&cfg, 2).unwrap();
            let mut f = Frontier::new(3, 128);
            f.push(&mut st, &words[..3 * 50]).unwrap();
            f.push(&mut st, &words[3 * 50..]).unwrap();
            f.seal(&mut st).unwrap();
            assert_eq!(f.states, 2000);
            assert_eq!(st.stats.file_chunks as usize, in_files, "{name}");
            assert_eq!(st.used, ram.min(sizes.iter().sum()), "{name}: the chunks in memory take their packed bytes");
            let mut back = Vec::new();
            while let Some(c) = f.take_chunk(&mut st).unwrap() {
                back.extend(c.decode().unwrap());
            }

            assert_eq!(back, words, "{name}");
            assert_eq!(st.used, 0);
        }

        // packed, a state takes less than half its words, even with a 3-word state's word mask
        assert!(sizes.iter().sum::<u64>() * 2 < words.len() as u64 * 8, "{sizes:?}");
    }

    #[test]
    fn frontier_save_unpacks_ram_file_and_open_chunks_in_order() {
        struct Collector(Vec<u64>);
        impl Put for Collector {
            fn put(&mut self, words: &[u64]) -> Result<()> {
                self.0.extend_from_slice(words);
                Ok(())
            }
        }
        struct CollectSave(Collector);
        impl Save for CollectSave {
            fn sorted(&mut self, _: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
                Ok(())
            }
            fn frontier(&mut self, _w: usize, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
                f(&mut self.0)
            }
        }

        let mut r = rng(19);
        let words: Vec<u64> = (0..3 * 300).map(|_| r()).collect();
        let sizes: Vec<u64> = packed_chunks(&words, 3, 64).iter().map(|c| c.len() as u64).collect();
        // room for 1 sealed chunk in RAM, leaving the next 3 sealed chunks in files and 44 states open
        let cfg = Config { dir: dir("frontier-save"), ram: sizes[0] };
        let mut st = Store::new(&cfg, 2).unwrap();
        let mut f = Frontier::new(3, 64);
        f.push(&mut st, &words).unwrap();
        assert_eq!(f.open_states, 300 % 64);
        assert!(st.stats.file_chunks > 0);
        let mut save = CollectSave(Collector(Vec::new()));
        f.save(&mut save).unwrap();
        assert_eq!(save.0.0, words);
    }

    #[test]
    fn store_set_budget_governs_later_chunks_and_runs() {
        let cfg = Config { dir: dir("set-budget"), ram: 1 << 20 };
        let mut st = Store::new(&cfg, 2).unwrap();
        // fits initial 1 MiB budget
        st.add_run((0..1000).collect()).unwrap();
        assert_eq!(st.stats.file_runs, 0);
        assert_eq!(st.used, 8000);
        // lowering the budget keeps what is already in RAM and sends later runs to files
        st.set_budget(1000);
        st.add_run((1000..2000).collect()).unwrap();
        assert!(st.stats.file_runs > 0);
        // raising the budget lets later runs stay in RAM again
        st.set_budget(1 << 20);
        let before = st.stats.file_runs;
        st.add_run((2000..2500).collect()).unwrap();
        assert_eq!(st.stats.file_runs, before);
    }
}
