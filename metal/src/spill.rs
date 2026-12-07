//! The level loop of a compact search, and the spill tier (`--spill`) that lets it outgrow the
//! compact set and the frontier buffers: a port of host/src/spill.rs for the Metal engine
//! (`compact.rs`). The compact set is the hot tier of the visited set; when it fills, its keys
//! move into sorted runs of fingerprints in host memory or in files, and the frontier lives as
//! chunks in host memory or in files. Without `--spill` the same loop runs with every run and
//! chunk in memory and never flushes, so a full compact set stops the search.
//! docs/architecture.md, "Spilling to host memory and disk", has the design

use std::collections::VecDeque;
use std::fs::{File, OpenOptions};
use std::io::{BufWriter, Write};
use std::os::unix::fs::FileExt;
use std::path::PathBuf;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use serde_json::{Value, json};

use crate::bfs::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Totals};
use crate::{Stop, cset};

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
const MIN_PIECE: u64 = 1 << 16;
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
    let floor = (chunk.max(MIN_BATCH) as u64)
        .min(BATCH_FLOOR_BYTES / per_miss)
        .max(1);
    floor
        .max(ram / 4 / per_miss)
        .try_into()
        .unwrap_or(usize::MAX)
}

/// Where the spill tier keeps what it spills, and how much of it may stay in host memory
#[derive(Clone, Debug)]
pub struct Config {
    pub dir: PathBuf,
    /// Bytes of runs and frontier chunks host memory may hold
    pub ram: u64,
}

/// Errors a search step found: error bits and the lowest failed-invariant code, or 0
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Faults {
    pub err: u64,
    pub inv: u32,
}

/// The lowest nonzero of two invariant codes, so the first invariant to fail is reported
fn first_failure(a: u32, b: u32) -> u32 {
    match (a, b) {
        (0, x) | (x, 0) => x,
        (a, b) => a.min(b),
    }
}

impl Faults {
    pub(crate) fn add(&mut self, f: Faults) {
        self.err |= f.err;
        self.inv = first_failure(self.inv, f.inv);
    }

    /// The stop these faults end the search with, if any
    fn stop(self) -> Result<(), Halt> {
        if self.err == 0 {
            return Ok(());
        }
        Err(Halt::Stop(Stop::new(self.err, self.inv)))
    }
}

/// What an engine counted while expanding one span. The Metal kernels check invariants as
/// they expand, so every fault they find is an expansion fault, which host/src/spill.rs
/// reports before the faults its CPU engine finds on the states the expansion reached
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Counts {
    pub gen_all: u64,
    pub gen_in: u64,
    pub expand: Faults,
}

impl Counts {
    fn add(&mut self, c: Counts) {
        self.gen_all += c.gen_all;
        self.gen_in += c.gen_in;
        self.expand.add(c.expand);
    }
}

/// How expanding one span went
pub(crate) enum Expanded {
    Done(Counts),
    /// The level table or the candidate buffer overflowed: the engine kept nothing of the
    /// span, counted nothing and cleared the level table, so the span can run again in parts.
    /// It carries the spec's errors (deadlock, an encoding overflow, a failed invariant) the
    /// expansion had already found, which a span of one state, unable to run again, reports
    /// before the overflow, and what filled
    Overflow(Faults, Full),
}

/// The buffer a span's expansion overflowed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Full {
    /// The level table, which removes duplicates within a level (`--slots`)
    LevelTable,
    /// The candidate buffer, which holds a span's level-new successors (`--frontier`)
    Candidates,
}

/// A limit of the search's buffers, not of the spec, that stopped it. Displayed in the
/// runner's `checker error:` wording, so a caller that only has the message ranks it as the
/// CPU and CUDA drivers' capacity errors
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// One state's successors overflow this buffer, so no span is short enough
    Span(Full),
    /// Without `--spill`, `lost` new states found no entry in the compact set at `depth`,
    /// which held `held` of the `cap` keys its `buckets` buckets of `per` entries hold
    SetFull {
        depth: u64,
        lost: u64,
        held: u64,
        cap: u64,
        buckets: u64,
        per: u32,
    },
}

impl std::fmt::Display for Limit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Limit::Span(_) => f.write_str("checker error: table full"),
            Limit::SetFull {
                depth,
                lost,
                held,
                cap,
                buckets,
                per,
            } => write!(
                f,
                "checker error: compact set full at depth {depth}: {lost} states found no entry with {held} of {cap} held (load {:.4}, {buckets} buckets of {per})",
                held as f64 / cap as f64
            ),
        }
    }
}

impl std::error::Error for Limit {}

/// Candidates the hot tier lacks, packed W words a state, with their fingerprints
#[derive(Default)]
pub(crate) struct Misses {
    pub words: Vec<u64>,
    pub fps: Vec<u64>,
}

/// The device side of the search: the hot tier, the level table and the kernels
pub(crate) trait Engine {
    /// u64 words per state
    fn words(&self) -> usize;
    /// States a frontier chunk holds
    fn chunk(&self) -> usize;
    /// The hot tier's geometry
    fn geo(&self) -> cset::Geo;
    /// Expands the states `words` holds (Init's states, put through the emit site, with
    /// `seed`), removes duplicates within the level and appends to `out` those the hot tier
    /// lacks, their invariants left to `check_new`. A span of one state that overflows appends
    /// the successors it kept
    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded>;
    /// The faults of the new states `words` holds, misses no run holds. Under a SYMMETRY a miss
    /// may share its fingerprint with a visited state in a run, and break an invariant that
    /// state holds; TLC never checks such a state
    fn check_new(&mut self, words: &[u64]) -> Result<Faults>;
    /// Clears the level table
    fn end_level(&mut self) -> Result<()>;
    /// Adds keys the hot tier lacks, all distinct, to it; the number that found no entry
    fn insert(&mut self, fps: &[u64]) -> Result<u64>;
    /// Calls `f` with every key in the hot tier, in pieces of at most `piece` keys, then
    /// empties it
    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()>;
}

/// Why the level loop ended early: a fault of the spec, or a failure of the checker
enum Halt {
    Stop(Stop),
    Fail(eyre::Report),
}

impl<E: Into<eyre::Report>> From<E> for Halt {
    fn from(e: E) -> Self {
        Halt::Fail(e.into())
    }
}

/// Counters a spilling run reports
#[derive(Default, Debug)]
struct Stats {
    flushes: u64,
    merges: u64,
    runs_max: usize,
    file_runs: u64,
    file_chunks: u64,
    bytes_written: u64,
    bytes_read: u64,
    batches: u64,
    queries: u64,
    found_in_runs: u64,
    reruns: u64,
    peak_ram: u64,
}

/// A sorted, duplicate-free array of fingerprints
struct Run {
    len: u64,
    at: Place,
}

enum Place {
    Ram(Vec<u64>),
    /// An unlinked file and the first key of every `FENCE` keys
    File {
        file: File,
        fence: Vec<u64>,
    },
}

/// A frontier chunk of packed states
enum Chunk {
    Ram(Vec<u64>),
    /// This many words at this byte offset of the frontier's file
    File {
        at: u64,
        words: usize,
    },
}

/// The spilled runs and frontier chunks, and the host memory they take
struct Store {
    /// A directory of this run's own inside `--spill`'s, removed on drop; none without
    /// `--spill`, when the budget is unbounded and nothing goes to a file
    dir: Option<PathBuf>,
    budget: u64,
    used: u64,
    seq: u64,
    runs: Vec<Run>,
    threads: usize,
    stats: Stats,
}

impl Drop for Store {
    fn drop(&mut self) {
        // every file is unlinked once written, so only the empty directory is left
        self.runs.clear();
        if let Some(d) = &self.dir {
            let _ = std::fs::remove_dir_all(d);
        }
    }
}

fn as_bytes(w: &[u64]) -> &[u8] {
    // SAFETY: any u64 is 8 initialized bytes, and u8 has alignment 1
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), std::mem::size_of_val(w)) }
}

fn as_bytes_mut(w: &mut [u64]) -> &mut [u8] {
    // SAFETY: as in `as_bytes`, and every byte pattern is a valid u64
    unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), std::mem::size_of_val(w)) }
}

impl Store {
    /// The spill tier `cfg` sets up, or without one a store that keeps everything in memory
    fn new(cfg: Option<&Config>, threads: usize) -> Result<Self> {
        let (dir, budget) = match cfg {
            Some(cfg) => {
                std::fs::create_dir_all(&cfg.dir)
                    .map_err(|e| eyre!("--spill {}: {e}", cfg.dir.display()))?;
                let nanos = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_nanos());
                let dir = cfg
                    .dir
                    .join(format!("warpspec-spill-{}-{nanos}", std::process::id()));
                std::fs::create_dir(&dir).map_err(|e| eyre!("--spill {}: {e}", dir.display()))?;
                (Some(dir), cfg.ram)
            }
            None => (None, u64::MAX),
        };
        Ok(Self {
            dir,
            budget,
            used: 0,
            seq: 0,
            runs: Vec::new(),
            threads: threads.max(1),
            stats: Stats::default(),
        })
    }

    /// Takes `bytes` of the host-memory budget if it has room
    fn reserve(&mut self, bytes: u64) -> bool {
        if self.used.saturating_add(bytes) > self.budget {
            return false;
        }

        self.used += bytes;
        self.stats.peak_ram = self.stats.peak_ram.max(self.used);
        true
    }

    /// A new file in the directory, unlinked at once so nothing outlives the process
    fn file(&mut self) -> Result<File> {
        let dir = self
            .dir
            .as_ref()
            .ok_or_else(|| eyre!("the in-memory store has no directory for files"))?;
        let path = dir.join(format!("{}.bin", self.seq));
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

    /// Keeps a frontier chunk in host memory while the budget allows, else appends it to the
    /// frontier's file, opened on first use
    fn put_chunk(&mut self, mut words: Vec<u64>, file: &mut Option<(File, u64)>) -> Result<Chunk> {
        // the budget counts what the chunk holds, so it may keep no spare capacity
        words.shrink_to_fit();
        if self.reserve(words.len() as u64 * 8) {
            return Ok(Chunk::Ram(words));
        }

        if file.is_none() {
            *file = Some((self.file()?, 0));
        }

        let (f, end) = file.as_mut().expect("opened above");
        let at = *end;
        f.write_all_at(as_bytes(&words), at)?;
        *end += words.len() as u64 * 8;
        self.stats.file_chunks += 1;
        self.stats.bytes_written += words.len() as u64 * 8;
        Ok(Chunk::File {
            at,
            words: words.len(),
        })
    }

    fn take_chunk(&mut self, c: Chunk, file: &Option<(File, u64)>) -> Result<Vec<u64>> {
        match c {
            Chunk::Ram(w) => {
                self.used -= w.len() as u64 * 8;
                Ok(w)
            }
            Chunk::File { at, words } => {
                let (f, _) = file
                    .as_ref()
                    .expect("a chunk in a file has its frontier's file");
                let mut w = vec![0u64; words];
                f.read_exact_at(as_bytes_mut(&mut w), at)?;
                self.stats.bytes_read += words as u64 * 8;
                Ok(w)
            }
        }
    }

    /// Adds a sorted, duplicate-free run, then merges the last two runs while the newer is at
    /// least half the size of the older, so there are O(log n) runs
    fn add_run(&mut self, keys: Vec<u64>) -> Result<()> {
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
    fn writer(&mut self, bound: u64) -> Result<Writer> {
        if self.reserve(bound * 8) {
            return Ok(Writer::Ram(Vec::with_capacity(bound as usize), bound));
        }

        let file = self.file()?;
        let out = BufWriter::with_capacity(1 << 20, file.try_clone()?);
        // the fence index is in host memory while the run is written, beside its inputs'
        let fence = bound.div_ceil(FENCE as u64);
        self.used += fence * 8;
        self.stats.peak_ram = self.stats.peak_ram.max(self.used);
        Ok(Writer::File {
            file,
            out,
            fence: Vec::with_capacity(fence as usize),
            bound: fence,
            len: 0,
        })
    }

    fn finish(&mut self, w: Writer) -> Result<Run> {
        match w {
            Writer::Ram(mut v, bound) => {
                // the reservation was for the bound; give back what merging dropped
                self.used -= (bound - v.len() as u64) * 8;
                v.shrink_to_fit();
                Ok(Run {
                    len: v.len() as u64,
                    at: Place::Ram(v),
                })
            }
            Writer::File {
                file,
                mut out,
                mut fence,
                bound,
                len,
            } => {
                out.flush()?;
                drop(out);
                // a file run's fence index stays in host memory, 8 bytes per 512 keys, so the
                // budget counts it even past its limit; give back what merging dropped
                fence.shrink_to_fit();
                self.used -= (bound - fence.len() as u64) * 8;
                self.stats.file_runs += 1;
                self.stats.bytes_written += len * 8;
                Ok(Run {
                    len,
                    at: Place::File { file, fence },
                })
            }
        }
    }

    /// One run holding the keys of both, each once
    fn merge(&mut self, a: Run, b: Run) -> Result<Run> {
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

    fn free(&mut self, r: Run) {
        self.used -= match &r.at {
            Place::Ram(v) => v.len(),
            Place::File { fence, .. } => fence.len(),
        } as u64
            * 8;
    }

    /// Which of `queries` (sorted, distinct) some run holds
    fn lookup(&mut self, queries: &[u64]) -> Result<Vec<bool>> {
        let mut found = vec![false; queries.len()];
        if queries.is_empty() {
            return Ok(found);
        }

        let part = queries.len().div_ceil(workers(queries.len(), self.threads));
        let runs = &self.runs;
        // runs in host memory first, then files newest first, the newer being smaller; each
        // run skips the queries an earlier one holds, so a hit costs no further reads
        let order: Vec<&Run> = runs
            .iter()
            .filter(|r| matches!(r.at, Place::Ram(_)))
            .chain(
                runs.iter()
                    .rev()
                    .filter(|r| matches!(r.at, Place::File { .. })),
            )
            .collect();
        let mark = |q: &[u64], f: &mut [bool]| {
            order
                .iter()
                .try_fold(0, |n, r| Ok::<u64, eyre::Report>(n + r.mark(q, f)?))
        };
        let read: Vec<Result<u64>> = if part == queries.len() {
            vec![mark(queries, &mut found)]
        } else {
            std::thread::scope(|sc| {
                let hs: Vec<_> = queries
                    .chunks(part)
                    .zip(found.chunks_mut(part))
                    .map(|(q, f)| sc.spawn(move || mark(q, f)))
                    .collect();
                hs.into_iter()
                    .map(|h| h.join().expect("lookup worker panicked"))
                    .collect()
            })
        };
        for r in read {
            self.stats.bytes_read += r?;
        }

        self.stats.queries += queries.len() as u64;
        self.stats.found_in_runs += found.iter().filter(|&&f| f).count() as u64;
        Ok(found)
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
            "ram_budget": self.budget, "peak_ram": s.peak_ram, "flushes": s.flushes, "merges": s.merges,
            "runs": self.runs.len(), "runs_max": s.runs_max, "run_keys_ram": ram_keys, "run_keys_file": file_keys,
            "file_runs": s.file_runs, "file_chunks": s.file_chunks, "bytes_written": s.bytes_written, "bytes_read": s.bytes_read,
            "batches": s.batches, "queries": s.queries, "found_in_runs": s.found_in_runs, "reruns": s.reruns,
        })
    }
}

/// A run being written: in memory with the bytes reserved for it, or to a file
enum Writer {
    Ram(Vec<u64>, u64),
    /// `bound` is the fence keys the budget holds for it
    File {
        file: File,
        out: BufWriter<File>,
        fence: Vec<u64>,
        bound: u64,
        len: u64,
    },
}

impl Writer {
    /// Appends `k`, greater than every key before it
    fn push(&mut self, k: u64) -> Result<()> {
        match self {
            Writer::Ram(v, _) => v.push(k),
            Writer::File {
                out, fence, len, ..
            } => {
                if *len % FENCE as u64 == 0 {
                    fence.push(k);
                }

                out.write_all(&k.to_ne_bytes())?;
                *len += 1;
            }
        }

        Ok(())
    }
}

/// Reads a run's keys in order
enum Reader<'a> {
    Ram {
        keys: &'a [u64],
        i: usize,
    },
    File {
        file: &'a File,
        len: u64,
        at: u64,
        buf: Vec<u64>,
        i: usize,
        read: u64,
    },
}

impl<'a> Reader<'a> {
    fn new(r: &'a Run) -> Self {
        match &r.at {
            Place::Ram(v) => Reader::Ram { keys: v, i: 0 },
            Place::File { file, .. } => Reader::File {
                file,
                len: r.len,
                at: 0,
                buf: Vec::new(),
                i: 0,
                read: 0,
            },
        }
    }

    /// Bytes read from the file so far
    fn bytes(&self) -> u64 {
        match self {
            Reader::Ram { .. } => 0,
            Reader::File { read, .. } => *read,
        }
    }

    fn next(&mut self) -> Result<Option<u64>> {
        match self {
            Reader::Ram { keys, i } => {
                let k = keys.get(*i).copied();
                *i += 1;
                Ok(k)
            }
            Reader::File {
                file,
                len,
                at,
                buf,
                i,
                read,
            } => {
                if *i == buf.len() {
                    if *at == *len {
                        return Ok(None);
                    }

                    let n = (*len - *at).min(1 << 17) as usize;
                    buf.resize(n, 0);
                    file.read_exact_at(as_bytes_mut(buf), *at * 8)?;
                    *at += n as u64;
                    *read += n as u64 * 8;
                    *i = 0;
                }

                let k = buf[*i];
                *i += 1;
                Ok(Some(k))
            }
        }
    }
}

impl Run {
    /// Sets `found[i]` where this run holds `q[i]`, skipping the queries already found; `q` is
    /// sorted and distinct. Returns the bytes read from its file
    fn mark(&self, q: &[u64], found: &mut [bool]) -> Result<u64> {
        match &self.at {
            Place::Ram(keys) => {
                let mut at = 0;
                for (&x, f) in q.iter().zip(found.iter_mut()).filter(|(_, f)| !**f) {
                    at = gallop(keys, at, x);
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
                        } else if end - b < READ_BLOCKS
                            && (end + 1 == fence.len() || q[j] < fence[end + 1])
                        {
                            end += 1;
                            j += 1;
                        } else {
                            break;
                        }
                    }

                    let (lo, hi) = ((b * FENCE) as u64, ((end * FENCE) as u64).min(self.len));
                    buf.resize((hi - lo) as usize, 0);
                    file.read_exact_at(as_bytes_mut(&mut buf), lo * 8)?;
                    read += (hi - lo) * 8;
                    let mut at = 0;
                    for k in i..j {
                        if found[k] {
                            continue;
                        }

                        at = gallop(&buf, at, q[k]);
                        if buf.get(at) == Some(&q[k]) {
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
fn gallop(keys: &[u64], from: usize, x: u64) -> usize {
    let (mut lo, mut hi, mut step) = (from, from, 1);
    while hi < keys.len() && keys[hi] < x {
        lo = hi + 1;
        hi += step;
        step *= 2;
    }

    let hi = hi.min(keys.len());
    lo + keys[lo..hi].partition_point(|&k| k < x)
}

/// A level's states as a queue of chunks, each in host memory or in the level's one file,
/// which is written and read front to back
struct Frontier {
    w: usize,
    chunk: usize,
    open: Vec<u64>,
    sealed: VecDeque<Chunk>,
    /// The unlinked file chunks past the memory budget go to, and its length in bytes
    file: Option<(File, u64)>,
    states: u64,
}

impl Frontier {
    fn new(w: usize, chunk: usize) -> Self {
        Self {
            w,
            chunk,
            open: Vec::new(),
            sealed: VecDeque::new(),
            file: None,
            states: 0,
        }
    }

    /// Appends the states `words` holds
    fn push(&mut self, st: &mut Store, mut words: &[u64]) -> Result<()> {
        self.states += (words.len() / self.w) as u64;
        while !words.is_empty() {
            let room = self.chunk * self.w - self.open.len();
            let (a, b) = words.split_at(room.min(words.len()));
            let need = self.open.len() + a.len();
            if need > self.open.capacity() {
                // grow by doubling, as push would, but never past one chunk
                let cap = need.max(self.open.capacity() * 2).min(self.chunk * self.w);
                self.open
                    .try_reserve_exact(cap - self.open.len())
                    .map_err(|e| eyre!("the spill queue's open chunk of {cap} words: {e}"))?;
            }

            self.open.extend_from_slice(a);
            words = b;
            if self.open.len() == self.chunk * self.w {
                self.seal(st)?;
            }
        }

        Ok(())
    }

    /// Stores the chunk being filled
    fn seal(&mut self, st: &mut Store) -> Result<()> {
        if !self.open.is_empty() {
            let c = st.put_chunk(std::mem::take(&mut self.open), &mut self.file)?;
            self.sealed.push_back(c);
        }

        Ok(())
    }

    fn pop(&mut self, st: &mut Store) -> Result<Option<Vec<u64>>> {
        self.sealed
            .pop_front()
            .map(|c| st.take_chunk(c, &self.file))
            .transpose()
    }
}

/// Sorts `v` across `threads`: one pass scatters it into 1,024 buckets by the top bits of
/// `top`, then each bucket is sorted on its own. Fingerprints are uniform, so the buckets are
/// even
fn par_sort<T: Copy + Ord + Send + Sync + Default>(
    v: &mut Vec<T>,
    top: impl Fn(&T) -> u64 + Sync,
    threads: usize,
) {
    const BITS: u32 = 10;
    const B: usize = 1 << BITS;
    let n = v.len();
    if threads <= 1 || n < 1 << 16 {
        v.sort_unstable();
        return;
    }

    let bucket = |x: &T| (top(x) >> (64 - BITS)) as usize;
    let parts: Vec<&[T]> = v.chunks(n.div_ceil(threads)).collect();
    let hists: Vec<Vec<usize>> = std::thread::scope(|sc| {
        let hs: Vec<_> = parts
            .iter()
            .map(|p| {
                sc.spawn(|| {
                    let mut h = vec![0usize; B];
                    for x in *p {
                        h[bucket(x)] += 1;
                    }
                    h
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("sort worker panicked"))
            .collect()
    });

    // each part writes its bucket b items after those of bucket b of the parts before it
    let mut starts = vec![vec![0usize; B]; parts.len()];
    let mut sizes = vec![0usize; B];
    let mut at = 0;
    for b in 0..B {
        for (t, h) in hists.iter().enumerate() {
            starts[t][b] = at;
            at += h[b];
            sizes[b] += h[b];
        }
    }

    let mut out = vec![T::default(); n];
    let dst = SyncPtr(out.as_mut_ptr());
    std::thread::scope(|sc| {
        for (p, s) in parts.iter().zip(starts) {
            let (bucket, dst) = (&bucket, &dst);
            sc.spawn(move || {
                let mut pos = s;
                for x in *p {
                    let b = bucket(x);
                    // SAFETY: the starts give every part and bucket its own range of `out`, of
                    // the size the histogram counted, so each index is written once, in bounds
                    unsafe { dst.get().add(pos[b]).write(*x) };
                    pos[b] += 1;
                }
            });
        }
    });

    let mut slices: Vec<&mut [T]> = Vec::with_capacity(B);
    let mut rest = out.as_mut_slice();
    for &s in &sizes {
        let (a, r) = rest.split_at_mut(s);
        slices.push(a);
        rest = r;
    }

    std::thread::scope(|sc| {
        for group in slices.chunks_mut(B.div_ceil(threads)) {
            sc.spawn(move || {
                for s in group {
                    s.sort_unstable();
                }
            });
        }
    });

    *v = out;
}

struct SyncPtr<T>(*mut T);

impl<T> SyncPtr<T> {
    fn get(&self) -> *mut T {
        self.0
    }
}

// SAFETY: the pointer is only written through at indices no two threads share
unsafe impl<T: Send> Sync for SyncPtr<T> {}

/// Threads worth giving `n` items, at least `PER_THREAD` each
fn workers(n: usize, threads: usize) -> usize {
    (n / PER_THREAD).clamp(1, threads.max(1))
}

/// The keys of the hot tier's buckets `j0..j0 + n`, whose words `load` reads, decoded across
/// `threads`
pub(crate) fn decode(
    g: &cset::Geo,
    j0: u64,
    n: u64,
    load: impl Fn(u64) -> [u64; cset::WORDS] + Sync,
    threads: usize,
) -> Vec<u64> {
    let part = n
        .div_ceil(workers((n * g.per as u64) as usize, threads) as u64)
        .max(1);
    let load = &load;
    if part >= n {
        let mut out = Vec::new();
        for j in j0..j0 + n {
            g.keys(j, &load(j), |k| out.push(k));
        }

        return out;
    }

    let pieces: Vec<Vec<u64>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..n)
            .step_by(part as usize)
            .map(|a| {
                sc.spawn(move || {
                    let mut out = Vec::new();
                    for j in j0 + a..j0 + (a + part).min(n) {
                        g.keys(j, &load(j), |k| out.push(k));
                    }
                    out
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("decode worker panicked"))
            .collect()
    });
    pieces.concat()
}

/// What the level loop needs to know about the model
pub(crate) struct Shape<'a> {
    /// Init's states, packed
    pub init: &'a [u64],
    /// Init's states as TLC counts them generated, before the CONSTRAINT
    pub init_generated: u64,
    /// What Init's states the CONSTRAINT prunes fail, which no kernel sees
    pub init_faults: Faults,
    /// Whether a fingerprint stands for a SYMMETRY orbit rather than one state, so that a
    /// state sharing a visited state's fingerprint may fail an invariant the visited one holds
    pub orbits: bool,
}

/// How a search ended
pub(crate) enum Searched {
    /// Every level ran
    Done {
        totals: Totals,
        /// With `--spill`, the tier's report
        spill: Option<Value>,
        /// `[depth, states, new states, ms]` per level, when asked for
        levels: Vec<Value>,
    },
    /// The spec failed: a violated invariant, a deadlock, an encoding overflow; `initial` is
    /// true when the failure stopped the seed level (depth 0)
    Stopped { stop: Stop, initial: bool },
}

/// Whether more of a level's misses may follow a batch
#[derive(Clone, Copy, PartialEq, Eq)]
enum Batch {
    More,
    Last,
}

/// The level loop
struct Search<'e, E: Engine> {
    eng: &'e mut E,
    store: Store,
    /// Whether the hot tier may flush into runs; without `--spill` a full one stops the search
    spilling: bool,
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
    /// States one expand call takes: a chunk, halved when the engine overflows and doubled back
    /// after `GROW_AFTER` calls in a row that did not
    span: usize,
    streak: u32,
    threads: usize,
    /// The level being expanded, for a full set's message
    depth: u64,
    /// The limit that ends the search once the level ends: the rest of the level still runs,
    /// committing nothing, so a violation in it is reported first, as the plain search does
    full: Option<Limit>,
    levels: Option<Vec<Value>>,
    /// Folded into the seed level's faults, so they count even when Init keeps no state
    init_faults: Faults,
    /// `Shape::orbits`
    orbits: bool,
    /// The write that failed while a level whose errors already stop the run kept its new
    /// states in the visited set, after which the level can no longer tell a new state from
    /// a copy, so it reports the failures it found before
    blind: Option<eyre::Report>,
}

/// Runs the search on `eng`, spilling through `cfg` when given; without it every run and
/// frontier chunk stays in memory and a full compact set stops the search
pub(crate) fn search<E: Engine>(
    eng: &mut E,
    shape: &Shape,
    cfg: Option<&Config>,
    threads: usize,
    levels: bool,
) -> Result<Searched> {
    let g = eng.geo();
    let chunk = eng.chunk().max(1);
    let w = eng.words();
    let (limit, batch, piece) = match cfg {
        Some(cfg) => (
            ((g.nb * g.per as u64) as f64 * FLUSH_LOAD).max(1.0) as u64,
            batch_len(w, chunk, cfg.ram),
            (cfg.ram / 4 / 8).max(MIN_PIECE),
        ),
        // nothing to look up, so a batch only bounds the misses gathered between inserts
        None => (u64::MAX, batch_len(w, chunk, 0) * 4, MIN_PIECE),
    };
    let mut s = Search {
        store: Store::new(cfg, threads)?,
        spilling: cfg.is_some(),
        held: 0,
        limit,
        batch,
        piece,
        chunk,
        span: chunk,
        streak: 0,
        threads: threads.max(1),
        depth: 0,
        full: None,
        levels: levels.then(Vec::new),
        init_faults: shape.init_faults,
        orbits: shape.orbits,
        blind: None,
        eng,
    };

    let mut tot = Totals::default();
    match s.run(shape, &mut tot) {
        Ok(()) => {}
        Err(Halt::Stop(stop)) => {
            return Ok(Searched::Stopped {
                stop,
                initial: s.depth == 0,
            });
        }
        Err(Halt::Fail(e)) => return Err(e),
    }

    let spill = cfg.map(|_| {
        let mut r = s.store.report();
        r["hot_limit"] = json!(s.limit);
        r["batch"] = json!(s.batch);
        r["chunk"] = json!(s.chunk);
        r
    });
    Ok(Searched::Done {
        totals: tot,
        spill,
        levels: s.levels.unwrap_or_default(),
    })
}

impl<E: Engine> Search<'_, E> {
    fn run(&mut self, shape: &Shape, tot: &mut Totals) -> Result<(), Halt> {
        let w = self.eng.words();
        let mut cur = Frontier::new(w, self.chunk);
        cur.push(&mut self.store, shape.init)?;
        cur.seal(&mut self.store)?;
        let (c, mut cur) = self.level(cur, true)?;
        // Init's states the CONSTRAINT rejects still count as generated, as in TLC
        tot.gen_all += shape.init_generated;
        tot.gen_in += c.gen_in;
        tot.init = cur.states;
        tot.distinct += cur.states;
        while cur.states > 0 {
            tot.depth += 1;
            tot.widest = tot.widest.max(cur.states);
            self.depth = tot.depth;
            let (c, next) = self.level(cur, false)?;
            tot.gen_all += c.gen_all;
            tot.gen_in += c.gen_in;
            tot.distinct += next.states;
            cur = next;
        }
        Ok(())
    }

    /// Expands every state of `cur`, a level at `self.depth`; what the expansion counted and
    /// the next level. A level's errors are reported once all of it has run, as the plain
    /// search reports them
    fn level(&mut self, mut cur: Frontier, seed: bool) -> Result<(Counts, Frontier), Halt> {
        let t = Instant::now();
        let width = cur.states;
        let mut next = Frontier::new(self.eng.words(), self.chunk);
        let mut acc = Counts::default();
        let mut misses = Misses::default();
        if seed {
            acc.expand.add(self.init_faults);
        }
        while let Some(words) = cur.pop(&mut self.store)? {
            self.expand(&words, seed, &mut misses, &mut acc, &mut next)?;
        }

        // the last misses' invariants count among the level's errors, which are settled before
        // anything more is written, so a failing write cannot take the place of the violation
        // or the limit that ends the search
        self.drain(&mut misses, &mut next, &mut acc, Batch::Last)?;
        if let Some(e) = self.blind.take() {
            eprintln!(
                "warning: a spill write failed once the level had already failed ({e:#}), so the level's later states went unchecked and TLC may report another of its failures"
            );
        }
        acc.expand.stop()?;
        if let Some(l) = self.full.take() {
            return Err(Halt::Fail(l.into()));
        }
        next.seal(&mut self.store)?;
        self.eng.end_level()?;
        if let Some(l) = &mut self.levels {
            let ms = t.elapsed().as_secs_f64() * 1e3;
            eprintln!(
                "level {} states {width} new {} ms {ms:.3}",
                self.depth, next.states
            );
            l.push(json!([self.depth, width, next.states, ms]));
        }

        Ok((acc, next))
    }

    /// Expands one chunk in spans of `span` states, running a span again in halves when the
    /// engine overflows; the span stays small while the model's branching needs it, as each
    /// overflow costs a wasted expansion. A batch of misses drains into `next` once it is full,
    /// after any span, a state that overflowed whole included, so a chunk's misses never gather
    /// past one batch and one span
    fn expand(
        &mut self,
        words: &[u64],
        seed: bool,
        out: &mut Misses,
        acc: &mut Counts,
        next: &mut Frontier,
    ) -> Result<(), Halt> {
        const GROW_AFTER: u32 = 16;
        let w = self.eng.words();
        let n = words.len() / w;
        let mut a = 0;
        while a < n {
            let b = (a + self.span).min(n);
            match self.eng.expand(&words[a * w..b * w], seed, out)? {
                Expanded::Done(c) => {
                    acc.add(c);
                    a = b;
                    self.spanned(out, next, acc)?;
                    self.streak += 1;
                    if self.streak >= GROW_AFTER && self.span < self.chunk {
                        self.span = (self.span * 2).min(self.chunk);
                        self.streak = 0;
                    }
                }
                Expanded::Overflow(f, full) if b - a == 1 => {
                    // the state cannot run in parts, so it is skipped, keeping the errors its
                    // expansion found, and the level ends in this limit
                    acc.expand.add(f);
                    self.full.get_or_insert(Limit::Span(full));
                    a = b;
                    self.spanned(out, next, acc)?;
                }
                Expanded::Overflow(..) => {
                    self.store.stats.reruns += 1;
                    self.span = (b - a) / 2;
                    self.streak = 0;
                }
            }
        }

        Ok(())
    }

    /// Drains the batch of misses `out` once a span has run and the batch is full, so a
    /// chunk's misses never gather past one batch and one span, or drops them once the level
    /// is `blinded`
    fn spanned(&mut self, out: &mut Misses, next: &mut Frontier, acc: &mut Counts) -> Result<()> {
        if self.blinded() {
            out.words.clear();
            out.fps.clear();
        } else if out.fps.len() >= self.batch {
            self.drain(out, next, acc, Batch::More)?;
        }
        Ok(())
    }

    /// Drops the misses some run or an earlier miss of the batch holds, counts the invariants
    /// the rest fail in `acc`, and appends them to `next` in the order they were found and adds
    /// them to the hot tier, unless the level's errors so far end the run, when they go to the
    /// hot tier alone, or, for the level's `Batch::Last`, nowhere. Once the level is `blinded`,
    /// the misses are dropped unchecked
    fn drain(
        &mut self,
        m: &mut Misses,
        next: &mut Frontier,
        acc: &mut Counts,
        batch: Batch,
    ) -> Result<()> {
        let n = m.fps.len();
        if n == 0 {
            return Ok(());
        }
        if self.blinded() {
            // the visited set lacks states the level already found, so a miss may be a copy of
            // one, under a SYMMETRY a different state that fails another invariant
            m.words.clear();
            m.fps.clear();
            return Ok(());
        }

        self.store.stats.batches += 1;
        let mut keep = vec![false; n];
        {
            let mut pairs: Vec<(u64, u64)> = m
                .fps
                .iter()
                .enumerate()
                .map(|(i, &f)| (f, i as u64))
                .collect();
            par_sort(&mut pairs, |p| p.0, self.threads);
            pairs.dedup_by_key(|p| p.0);
            let found = if self.store.runs.is_empty() {
                vec![false; pairs.len()]
            } else {
                let q: Vec<u64> = pairs.iter().map(|p| p.0).collect();
                self.store.lookup(&q)?
            };
            for (p, f) in pairs.iter().zip(found) {
                if !f {
                    keep[p.1 as usize] = true;
                }
            }
        }

        let w = self.eng.words();
        let fresh = keep.iter().filter(|&&k| k).count();
        let (mut words, mut fps) = (Vec::with_capacity(fresh * w), Vec::with_capacity(fresh));
        for (i, _) in keep.iter().enumerate().filter(|(_, k)| **k) {
            words.extend_from_slice(&m.words[i * w..(i + 1) * w]);
            fps.push(m.fps[i]);
        }

        m.words.clear();
        m.fps.clear();
        acc.expand.add(self.eng.check_new(&words)?);
        if acc.expand.err != 0 || self.full.is_some() {
            // the level ends the run, so no next level needs them, but while more of the level
            // follows the visited set does: a later copy of one, under a SYMMETRY maybe a
            // different state that fails another invariant, must be dropped as TLC drops it. A
            // failed insert leaves the failure already found as the run's, and no later miss is
            // checked. After the last batch nothing is written, where a spill could fail
            if batch == Batch::Last {
                return Ok(());
            }
            if let Err(e) = self.insert(&fps) {
                self.blind = Some(e);
            }
            return Ok(());
        }
        next.push(&mut self.store, &words)?;
        self.insert(&fps)
    }

    /// Whether the visited set lacks states the level found, so that it can no longer tell a
    /// new state from a copy of one: a write of a failing level's states failed, or, under a
    /// SYMMETRY, the level dropped some, the successors of a state that overflowed or, without
    /// `--spill`, those the compact set found no entry for. Every miss of the level not yet
    /// checked, found before the drop or after, may then be a copy of a dropped state, so none
    /// is checked or written; the expansion's faults and the failures checked before stay the
    /// run's, ahead of the limit. Without a SYMMETRY a later copy of a dropped state is that
    /// state, so checking it checks what TLC checks, and a violation later in the level still
    /// outranks the limit, as TLC finds it
    fn blinded(&self) -> bool {
        self.blind.is_some() || (self.orbits && self.full.is_some())
    }

    /// Adds new states' fingerprints to the hot tier, flushing it whenever it would pass
    /// `limit`
    fn insert(&mut self, fps: &[u64]) -> Result<()> {
        let mut i = 0;
        while i < fps.len() {
            if self.held >= self.limit {
                self.flush()?;
            }

            let mut take = (fps.len() - i).min((self.limit - self.held) as usize);
            loop {
                let was = self.held;
                self.held += take as u64;
                let lost = self.eng.insert(&fps[i..i + take])?;
                if lost == 0 {
                    break;
                }

                if !self.spilling {
                    // the keys that found no entry are not held, and the first full insert is
                    // the one reported
                    self.held -= lost;
                    if !matches!(self.full, Some(Limit::SetFull { .. })) {
                        let g = self.eng.geo();
                        self.full = Some(Limit::SetFull {
                            depth: self.depth,
                            lost,
                            held: self.held,
                            cap: g.nb * g.per as u64,
                            buckets: g.nb,
                            per: g.per,
                        });
                    }
                    return Ok(());
                }

                // what went in moves to a run with the rest of the hot tier, and the batch goes
                // again into the empty set; a key both hold is dropped when their runs merge
                self.flush()?;
                if was == 0 {
                    if take == 1 {
                        bail!(
                            "checker error: compact set full: an empty compact set of {} buckets found no entry for a state",
                            self.eng.geo().nb
                        );
                    }

                    take /= 2;
                }
            }

            i += take;
        }

        Ok(())
    }

    /// Moves every key of the hot tier into runs, and empties it
    fn flush(&mut self) -> Result<()> {
        if self.held == 0 {
            return Ok(());
        }

        self.store.stats.flushes += 1;
        let (store, threads) = (&mut self.store, self.threads);
        self.eng.flush_hot(self.piece, &mut |mut keys| {
            par_sort(&mut keys, |&k| k, threads);
            keys.dedup();
            store.add_run(keys)
        })?;
        self.held = 0;
        Ok(())
    }
}

/// The ERR_* bits a span of one state that overflowed may report before the overflow
pub(crate) const SPEC_ERRS: u64 = ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT;

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::ops::Range;

    use super::*;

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
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../target/metal-spill-tests")
            .join(name)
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

    /// Runs in memory and in files, merged and looked up, against a set that holds the same
    /// keys; a budget of a few runs puts some of each kind in play
    #[test]
    fn runs_answer_lookups_like_a_set() {
        for (budget, threads) in [(0, 1), (40_000, 3), (1 << 30, 4)] {
            let cfg = Config {
                dir: dir(&format!("runs-{budget}")),
                ram: budget,
            };
            let mut st = Store::new(Some(&cfg), threads).unwrap();
            let mut r = rng(budget + 1);
            let mut all = BTreeSet::new();
            for round in 0..40 {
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

            if budget == 0 {
                assert!(st.runs.iter().all(|r| matches!(r.at, Place::File { .. })));
            }

            let mut q: Vec<u64> = all.iter().copied().step_by(3).collect();
            q.extend((0..50_000).map(|_| r() % (1 << 40)));
            q.extend([0, u64::MAX, *all.first().unwrap(), *all.last().unwrap()]);
            q.sort_unstable();
            q.dedup();
            let found = st.lookup(&q).unwrap();
            for (k, f) in q.iter().zip(&found) {
                assert_eq!(*f, all.contains(k), "key {k} budget {budget}");
            }
        }
    }

    #[test]
    fn frontier_chunks_round_trip_through_files() {
        // room for three chunks of 10 states of 2 words
        let cfg = Config {
            dir: dir("frontier"),
            ram: 3 * 10 * 2 * 8,
        };
        let mut st = Store::new(Some(&cfg), 2).unwrap();
        let mut f = Frontier::new(2, 10);
        let words: Vec<u64> = (0..2 * 95).collect();
        f.push(&mut st, &words[..30]).unwrap();
        f.push(&mut st, &words[30..]).unwrap();
        f.seal(&mut st).unwrap();
        assert_eq!(f.states, 95);
        assert_eq!(st.stats.file_chunks, 10 - 3);
        let mut back = Vec::new();
        while let Some(c) = f.pop(&mut st).unwrap() {
            back.extend(c);
        }

        assert_eq!(back, words);
        assert_eq!(st.used, 0);
    }

    /// An engine of one-word states. State `s` has the successors `miss(s, i)` for each `i` of
    /// `succ(s)`, through a candidate buffer of `cap`: a span with more overflows, a one-state
    /// span keeping its first `cap`. A successor fails the invariant its state's low 8 bits
    /// name, when nonzero, and its fingerprint leaves those bits out, so states that differ
    /// only there are SYMMETRY copies. The successors whose fingerprints the hot tier lacks are
    /// the misses. A state with no successor deadlocks
    struct Mock {
        succ: fn(u64) -> Range<u64>,
        cap: u64,
        /// Inserts fail once `check_new` found a fault
        failing_writes: bool,
        /// Keys the hot tier holds, past which an insert finds no entry
        room: usize,
        /// A spill directory deleted once a span overflows, as a disk lost just then would be
        lose_on_overflow: Option<PathBuf>,
        /// The hot tier's buckets
        nb: u64,
        hot: BTreeSet<u64>,
        /// The states each `check_new` call took
        checked: Vec<usize>,
        failed: bool,
        inserts: usize,
        flushes: usize,
    }

    /// A miss of state `s`, and its fingerprint
    fn miss(s: u64, i: u64) -> (u64, u64) {
        (s << 32 | i, (s & !0xff) << 32 | i)
    }

    impl Mock {
        fn new(succ: fn(u64) -> Range<u64>, cap: u64) -> Self {
            Self {
                succ,
                cap,
                failing_writes: false,
                room: usize::MAX,
                lose_on_overflow: None,
                nb: 1 << 24,
                hot: BTreeSet::new(),
                checked: Vec::new(),
                failed: false,
                inserts: 0,
                flushes: 0,
            }
        }

        fn misses(&self, s: u64, take: u64, out: &mut Misses) {
            for (w, f) in (self.succ)(s).take(take as usize).map(|i| miss(s, i)) {
                if !self.hot.contains(&f) {
                    out.words.push(w);
                    out.fps.push(f);
                }
            }
        }
    }

    impl Engine for Mock {
        fn words(&self) -> usize {
            1
        }

        fn chunk(&self) -> usize {
            256
        }

        fn geo(&self) -> cset::Geo {
            cset::Geo::new(self.nb)
        }

        fn expand(&mut self, words: &[u64], _seed: bool, out: &mut Misses) -> Result<Expanded> {
            let n: u64 = words.iter().map(|&s| (self.succ)(s).count() as u64).sum();
            if n > self.cap {
                if let [s] = words {
                    self.misses(*s, self.cap, out);
                }
                if let Some(d) = self.lose_on_overflow.take() {
                    std::fs::remove_dir_all(d)?;
                }
                return Ok(Expanded::Overflow(Faults::default(), Full::Candidates));
            }
            let mut expand = Faults::default();
            for &s in words {
                if (self.succ)(s).is_empty() {
                    expand.err |= ERR_DEADLOCK;
                }
                self.misses(s, u64::MAX, out);
            }
            Ok(Expanded::Done(Counts {
                gen_all: n,
                gen_in: n,
                expand,
            }))
        }

        fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
            self.checked.push(words.len());
            let mut f = Faults::default();
            for &w in words {
                let code = ((w >> 32) & 0xff) as u32;
                if code != 0 {
                    f.add(Faults {
                        err: ERR_INVARIANT,
                        inv: code,
                    });
                }
            }
            self.failed |= f.err != 0;
            Ok(f)
        }

        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }

        fn insert(&mut self, fps: &[u64]) -> Result<u64> {
            self.inserts += 1;
            if self.failing_writes && self.failed {
                bail!("disk full");
            }
            let fit = fps.len().min(self.room.saturating_sub(self.hot.len()));
            self.hot.extend(&fps[..fit]);
            Ok((fps.len() - fit) as u64)
        }

        fn flush_hot(
            &mut self,
            _piece: u64,
            f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
        ) -> Result<()> {
            self.flushes += 1;
            f(std::mem::take(&mut self.hot).into_iter().collect())
        }
    }

    fn shape(init: &[u64], orbits: bool) -> Shape<'_> {
        Shape {
            init,
            init_generated: init.len() as u64,
            init_faults: Faults::default(),
            orbits,
        }
    }

    fn spill_to(name: &str) -> Config {
        Config {
            dir: dir(name),
            ram: 0,
        }
    }

    /// Every one-state span that overflows appends the successors it kept, and the batch they
    /// make drains as a finished span's does, so no check takes more than a batch and a span
    #[test]
    fn repeated_overflows_drain_in_batches() {
        // 129 states that each overflow alone and keep 1,024 misses, against a batch of 2^16
        let init: Vec<u64> = (1..=129).map(|i| i << 8).collect();
        let mut eng = Mock::new(|_| 0..4096, 1024);
        let cfg = spill_to("overflow-batches");
        let err = search(&mut eng, &shape(&init, false), Some(&cfg), 2, false)
            .err()
            .expect("a full candidate buffer stops the search");
        assert_eq!(
            err.downcast_ref::<Limit>(),
            Some(&Limit::Span(Full::Candidates))
        );
        assert_eq!(eng.checked.iter().sum::<usize>(), 129 * 1024);
        let most = eng.checked.iter().copied().max().unwrap();
        assert!(
            most <= MIN_BATCH + 1024,
            "a check took {most} misses: {:?}",
            eng.checked
        );
    }

    /// Once the write of a failing level's misses fails, the level checks no later miss, so
    /// the failure it found first stays the run's rather than one a copy of a lost state fails
    #[test]
    fn a_failed_write_keeps_the_failure_found_first() {
        // the first state's misses fail invariant 5 and fill a batch; the second's are copies
        // of them that would fail invariant 2, which outranks it
        let init = [1 << 8 | 5, 1 << 8 | 2];
        let mut eng = Mock::new(|_| 0..MIN_BATCH as u64, MIN_BATCH as u64);
        eng.failing_writes = true;
        let cfg = spill_to("blind");
        let searched = search(&mut eng, &shape(&init, true), Some(&cfg), 2, false).expect("search");
        let Searched::Stopped { stop, .. } = searched else {
            panic!("the search should stop on the invariant");
        };
        assert_eq!((stop.err, stop.inv), (ERR_INVARIANT, 5));
        assert_eq!(eng.checked, [MIN_BATCH]);
    }

    /// Without `--spill`, once the compact set found no entry for a state, a later SYMMETRY
    /// copy of it is no new state, so it is never checked: the run stops on the full set, not
    /// on an invariant the copy breaks and TLC never checks
    #[test]
    fn a_full_set_never_checks_a_copy_of_a_lost_state() {
        // without --spill a batch is four times 2^16 misses; the first state's fill one, and the
        // set loses the last of them, whose copy the second state, failing invariant 2, makes
        let batch = 4 * MIN_BATCH;
        let init = [1 << 8, 1 << 8 | 2];
        let mut eng = Mock::new(|_| 0..4 * MIN_BATCH as u64, batch as u64);
        eng.room = batch - 1;
        let err = search(&mut eng, &shape(&init, true), None, 2, false)
            .err()
            .expect("the full set stops the search");
        let Some(&Limit::SetFull { lost, .. }) = err.downcast_ref::<Limit>() else {
            panic!("the search should stop on the full set: {err:#}");
        };
        assert_eq!(lost, 1);
        assert_eq!(eng.checked, [batch]);
    }

    /// One state's successors overflow the candidate buffer, which keeps two of its four and
    /// drops the one another state's successor is a SYMMETRY copy of (OverflowOrbit in the
    /// CLI's specs). The copy is no new orbit, so it is never checked, and the run stops on the
    /// full buffer, not on the invariant it breaks. A level's states need not run in TLC's
    /// order, as CUDA's filter appends them in any order, so the copy may come first, from a
    /// span that fits, and wait as a miss for the overflow: none of the level's misses is
    /// checked once one state's successors were dropped
    #[test]
    fn an_overflow_never_checks_a_copy_of_a_dropped_successor() {
        fn succ(s: u64) -> Range<u64> {
            if s & 0xff == 0 { 0..4 } else { 3..4 }
        }
        let cfg = spill_to("overflow-orbit");
        for init in [[1 << 8, 1 << 8 | 2], [1 << 8 | 2, 1 << 8]] {
            for spill in [None, Some(&cfg)] {
                let mut eng = Mock::new(succ, 2);
                let err = search(&mut eng, &shape(&init, true), spill, 2, false)
                    .err()
                    .expect("the full buffer stops the search");
                assert_eq!(
                    err.downcast_ref::<Limit>(),
                    Some(&Limit::Span(Full::Candidates)),
                    "{err:#}"
                );
                assert!(eng.checked.is_empty(), "{init:?}: {:?}", eng.checked);
            }
        }
    }

    /// Once an overflow under a SYMMETRY dropped successors the level writes nothing more, so
    /// a disk lost just then cannot take the place of a deadlock later in the level
    #[test]
    fn a_lost_disk_after_an_orbit_overflow_keeps_the_deadlock() {
        // the first state keeps 300 of its 400 successors, past a frontier chunk of 256, and
        // the second has none
        fn succ(s: u64) -> Range<u64> {
            if s >> 8 == 1 { 0..400 } else { 0..0 }
        }
        let cfg = spill_to("orbit-overflow-lost-disk");
        let mut eng = Mock::new(succ, 300);
        eng.lose_on_overflow = Some(cfg.dir.clone());
        let searched = search(
            &mut eng,
            &shape(&[1 << 8, 2 << 8], true),
            Some(&cfg),
            2,
            false,
        )
        .expect("search");
        let Searched::Stopped { stop, .. } = searched else {
            panic!("the search should stop on the deadlock");
        };
        assert_eq!(stop.err, ERR_DEADLOCK);
        assert!(eng.checked.is_empty(), "{:?}", eng.checked);
    }

    /// Without a SYMMETRY a full set goes on checking the level, and the set is reported as the
    /// first insert that found it full left it, however many inserts follow
    #[test]
    fn a_full_set_reports_its_first_loss() {
        let batch = 4 * MIN_BATCH;
        let mut eng = Mock::new(|_| 0..4 * MIN_BATCH as u64, batch as u64);
        eng.room = 100;
        let err = search(&mut eng, &shape(&[1 << 8, 2 << 8], false), None, 2, false)
            .err()
            .expect("the full set stops the search");
        let Some(&Limit::SetFull { lost, held, .. }) = err.downcast_ref::<Limit>() else {
            panic!("the search should stop on the full set: {err:#}");
        };
        assert_eq!((lost, held), (batch as u64 - 100, 100));
        assert_eq!(eng.checked, [batch, batch]);
    }

    /// A level whose last batch fails an invariant ends the run, so its new states go to no
    /// hot tier and no spill run is written
    #[test]
    fn a_last_batch_that_fails_writes_nothing() {
        // past the hot tier's flush limit, so an insert would flush it to a run
        let mut eng = Mock::new(|_| 0..2000, 4096);
        eng.nb = cset::MIN_NB;
        let cfg = spill_to("last-batch");
        let searched =
            search(&mut eng, &shape(&[1 << 8 | 5], true), Some(&cfg), 2, false).expect("search");
        let Searched::Stopped { stop, .. } = searched else {
            panic!("the search should stop on the invariant");
        };
        assert_eq!((stop.err, stop.inv), (ERR_INVARIANT, 5));
        assert_eq!(eng.checked, [2000]);
        assert_eq!((eng.inserts, eng.flushes), (0, 0));
    }

    #[test]
    fn the_in_memory_store_never_writes_files() {
        let mut st = Store::new(None, 2).unwrap();
        let mut f = Frontier::new(1, 4);
        let words: Vec<u64> = (0..1000).collect();
        f.push(&mut st, &words).unwrap();
        f.seal(&mut st).unwrap();
        assert_eq!(st.stats.file_chunks, 0);
        assert!(st.dir.is_none());
    }
}
