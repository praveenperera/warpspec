//! Pause and resume for the CPU searches. `--checkpoint DIR` saves the search at level
//! boundaries, at most every `--checkpoint-interval` seconds and whenever SIGINT or SIGTERM
//! asks the run to pause, and `--recover DIR` continues a saved search to the end
//!
//! A checkpoint is what a level boundary holds: the totals, the visited fingerprint keys, the
//! lineage log for rebuilding traces without retaining earlier levels, and the next level's
//! states packed in the model's own words each (`Spec::words`, without the padding a model the
//! drivers run at a wider width has). The run that resumes restores visited keys, lineage, and
//! the current level directly, so a checkpoint does not depend on how the run that saved it
//! kept them, and a generated model's checkpoint resumes whether rustc or Cranelift compiled
//! the model. `DIR/manifest.json` names the one valid checkpoint; its data sits in
//! `DIR/ckpt-<seq>/`, written first under a `.tmp` name, synced and renamed, before a new
//! manifest replaces the old one by a rename. A run killed while it saves leaves the last
//! committed checkpoint whole, and the next save removes what it left. One run at a time holds
//! `DIR/lock`. The manifest carries its own checksum and the model's identity (a hash of its
//! generated code, which covers the spec, the cfg and every generator flag, and its layout),
//! and `--recover` refuses a checkpoint of another model or an older format version
//!
//! The interpreter's search saves through [`SearchCheckpoints`] into the same directory, under the
//! same lock, interval, signals and commits, as one file of its own form. The manifest's identity
//! names the engine, as neither goes on from what the other saved

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};
use warpspec_abi::wire::VisitedIndex;

use crate::Totals;
use crate::generated::{ArenaUnanswered, InternHooks, ModelCode, Spec, SpecMeta};
use warpspec_store::spill::{as_bytes, as_bytes_mut};

const MANIFEST: &str = "manifest.json";
const LOCK: &str = "lock";
const FORMAT: &str = "warpspec-checkpoint";
const VERSION: u64 = 2;
/// The interned-value arena's snapshot in a data directory, for a model whose states hold
/// handles into it
const ARENA: &str = "arena.bin";
/// Words one read or write of a data file moves: 8 MiB
const BLOCK: usize = 1 << 20;
/// Seconds between checkpoints without `--checkpoint-interval`
const DEFAULT_INTERVAL: u64 = 300;
/// Testing hook: pause, as a signal would, at the first level boundary at this depth or deeper
const PAUSE_AT_DEPTH: &str = "TLAGPU_PAUSE_AT_DEPTH";

/// `--checkpoint`, `--checkpoint-interval` and `--recover`, as the command line gives them
#[derive(clap::Args, Clone, Debug, Default, PartialEq, Eq)]
pub struct CheckpointArgs {
    /// Save the search into DIR at level boundaries, every --checkpoint-interval seconds and
    /// when SIGINT or SIGTERM asks the run to pause (a second SIGINT stops it at once). A
    /// paused run exits 3 and resumes with --recover DIR. CPU safety search only
    #[arg(long, value_name = "DIR")]
    pub checkpoint: Option<PathBuf>,
    /// Least seconds between checkpoints; 0 saves every level [default: 300]
    #[arg(long, value_name = "SECS")]
    pub checkpoint_interval: Option<u64>,
    /// Resume the search the checkpoint in DIR saved, and keep checkpointing into DIR unless
    /// --checkpoint names another directory
    #[arg(long, value_name = "DIR")]
    pub recover: Option<PathBuf>,
}

impl CheckpointArgs {
    pub fn active(&self) -> bool {
        self.checkpoint.is_some() || self.recover.is_some()
    }

    /// Checks the flags alone, touching no file
    pub fn validate(&self) -> Result<()> {
        if self.checkpoint_interval.is_some() && !self.active() {
            bail!("--checkpoint-interval spaces the checkpoints --checkpoint or --recover saves; it needs one of them");
        }

        Ok(())
    }
}

/// The report's name for how a run kept its visited set; any of them resumes any other
fn mode(index: VisitedIndex) -> &'static str {
    match index {
        VisitedIndex::Bitmap | VisitedIndex::Narrow | VisitedIndex::Wide => "plain",
        VisitedIndex::Compact => "compact",
        VisitedIndex::Spill { .. } => "spill",
    }
}

/// A word-at-a-time checksum of a data file, to catch a file that changed after it was saved
#[derive(Clone, Copy)]
struct Sum(u64);

impl Sum {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }

    fn add(&mut self, words: &[u64]) {
        for &w in words {
            self.0 = (self.0 ^ w).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
        }
    }
}

/// FNV-1a of `bytes`, which identifies a model's code and checks a manifest
pub(crate) fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3))
}

/// `v` as compact JSON with every object's keys in order, which the manifest's checksum
/// covers: a runner whose serde_json keeps insertion order and one that sorts keys then agree
/// on the same manifest, and the sorted form is what a sorting runner always wrote
fn canonical(v: &Value) -> String {
    match v {
        Value::Object(o) => {
            let mut keys: Vec<&String> = o.keys().collect();
            keys.sort();
            let fields: Vec<String> = keys.iter().map(|k| format!("{}:{}", Value::String((*k).clone()), canonical(&o[k.as_str()]))).collect();
            format!("{{{}}}", fields.join(","))
        }
        Value::Array(a) => format!("[{}]", a.iter().map(canonical).collect::<Vec<_>>().join(",")),
        v => v.to_string(),
    }
}

/// The hash of a generated model's code: its lines without comments, since the header names
/// the spec and cfg by path, and the same files elsewhere give the same model
fn source_hash(src: &[u8]) -> u64 {
    let code: Vec<&[u8]> = src.split(|&b| b == b'\n').filter(|l| !l.trim_ascii_start().starts_with(b"//")).collect();
    fnv(&code.join(&b'\n'))
}

/// What must match between the run that saved a checkpoint and the one that resumes it;
/// `deadlock` is whether the run checks deadlock, which `--no-deadlock` turns off, and `bits`
/// the width of the keys that tell its states apart. Nothing in
/// it depends on how the model was compiled (its name in the runner, or the width the drivers
/// pad its states to), so a generated model's checkpoint resumes under any CPU backend
fn identity(meta: &'static SpecMeta, words: usize, deadlock: bool, bits: u64) -> Value {
    let mut id = json!({
        "source_hash": format!("{:016x}", match meta.code {
            ModelCode::Generated(src) => source_hash(src),
            // a library's bytes, whatever built them, are the model it runs
            ModelCode::Library(hash) => hash,
        }),
        "state_words": words,
        "invariants": meta.invariant_names,
        "check_deadlock": deadlock,
        "init_generated": meta.init_generated,
        "little_endian": cfg!(target_endian = "little"),
    });
    if meta.symmetry {
        id["symmetry_frontier_order"] = json!("bfs-1-worker");
    }
    if bits != 64 {
        id[FINGERPRINT_BITS] = json!(bits);
    }
    id
}

/// The identity's engine, absent for a compiled search
const ENGINE: &str = "engine";

/// The engine that saved a checkpoint, which alone can go on from it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SavedBy {
    Compiled,
    Interpreter,
}

impl SavedBy {
    fn of(id: &Value) -> Option<Self> {
        match id.get(ENGINE).map(Value::as_str) {
            None => Some(Self::Compiled),
            Some(Some("interpreter")) => Some(Self::Interpreter),
            Some(_) => None,
        }
    }

    /// The engine the manifest in `dir` names, where there is one to read. The run that goes on
    /// from the checkpoint says what is wrong with any other
    pub fn read(dir: &Path) -> Option<Self> {
        let m: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST)).ok()?).ok()?;
        Self::of(m.get("identity")?)
    }
}

/// The identity's width of the keys the visited set holds, absent for 64
const FINGERPRINT_BITS: &str = "fingerprint_bits";

/// The width of the keys a checkpoint's identity says its visited set holds
fn fingerprint_bits(id: &Value) -> Option<u64> {
    match id.get(FINGERPRINT_BITS) {
        None => Some(64),
        Some(v) => v.as_u64(),
    }
}

/// A saved data file: its name in the checkpoint's data directory, its length and checksum
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    name: String,
    words: u64,
    sum: u64,
}

impl Entry {
    fn to_json(&self) -> Value {
        json!({"file": self.name, "words": self.words, "sum": format!("{:016x}", self.sum)})
    }

    fn parse(v: &Value) -> Option<Self> {
        let name = v.get("file")?.as_str()?;
        // a file name of the checkpoint's own, never a path out of its directory
        if name.is_empty() || name.contains(['/', '\\']) || name.starts_with('.') {
            return None;
        }

        Some(Self { name: name.to_string(), words: v.get("words")?.as_u64()?, sum: u64::from_str_radix(v.get("sum")?.as_str()?, 16).ok()? })
    }
}

/// A data file being written
pub(crate) struct Out {
    file: BufWriter<File>,
    name: String,
    words: u64,
    sum: Sum,
    /// For states the drivers pad: the padded width, the model's own, and how far into the
    /// current padded state the words put so far reach; only the model's own words are saved
    trim: Option<(usize, usize, usize)>,
}

impl Out {
    fn create(dir: &Path, name: String) -> Result<Self> {
        let path = dir.join(&name);
        let file = File::create(&path).map_err(|e| eyre!("checkpoint {}: {e}", path.display()))?;
        Ok(Self { file: BufWriter::with_capacity(1 << 20, file), name, words: 0, sum: Sum::new(), trim: None })
    }

    pub(crate) fn put(&mut self, words: &[u64]) -> Result<()> {
        let Some((w, own, mut at)) = self.trim else { return self.put_words(words) };
        let mut rest = words;
        while !rest.is_empty() {
            let n = rest.len().min(w - at);
            let keep = own.saturating_sub(at).min(n);
            self.put_words(&rest[..keep])?;
            at = (at + n) % w;
            rest = &rest[n..];
        }
        self.trim = Some((w, own, at));
        Ok(())
    }

    fn put_words(&mut self, words: &[u64]) -> Result<()> {
        self.sum.add(words);
        self.file.write_all(as_bytes(words))?;
        self.words += words.len() as u64;
        Ok(())
    }

    fn finish(self) -> Result<Entry> {
        let file = self.file.into_inner().map_err(|e| e.into_error())?;
        file.sync_all()?;
        Ok(Entry { name: self.name, words: self.words, sum: self.sum.0 })
    }
}

/// A checkpoint's data, written into its staging directory
pub(crate) struct Stage {
    dir: PathBuf,
    visited: Option<(Entry, Option<u64>)>,
    lineage: Option<Entry>,
    frontier: Option<(Entry, u64)>,
    /// The model's own words per state, which the frontier saves of each state
    words: usize,
}

impl Stage {
    /// Writes the visited fingerprint keys through `f`
    pub(crate) fn visited(&mut self, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let mut out = Out::create(&self.dir, "visited.bin".to_string())?;
        f(&mut out)?;
        self.visited = Some((out.finish()?, None));
        Ok(())
    }

    /// Writes raw compact-set buckets (`buckets` buckets of `cset::WORDS` words) through `f`
    pub(crate) fn visited_buckets(&mut self, buckets: u64, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let mut out = Out::create(&self.dir, "visited.bin".to_string())?;
        f(&mut out)?;
        self.visited = Some((out.finish()?, Some(buckets)));
        Ok(())
    }

    /// Writes the lineage log through `f`
    pub(crate) fn lineage(&mut self, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let mut out = Out::create(&self.dir, "lineage.bin".to_string())?;
        f(&mut out)?;
        self.lineage = Some(out.finish()?);
        Ok(())
    }

    /// Writes the next level's states, `w` words each, through `f`
    pub(crate) fn frontier(&mut self, w: usize, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let own = self.words;
        let mut out = Out::create(&self.dir, "frontier.bin".to_string())?;
        if own > w {
            bail!("checker error: states of {own} words held in {w}");
        }
        if own < w {
            out.trim = Some((w, own, 0));
        }
        f(&mut out)?;
        if out.trim.is_some_and(|(_, _, at)| at != 0) || out.words % own as u64 != 0 {
            bail!("checker error: a frontier of {} words does not hold whole states of {own} words", out.words);
        }

        let states = out.words / own as u64;
        self.frontier = Some((out.finish()?, states));
        Ok(())
    }

    /// Everything a checkpoint holds, once each part was written
    fn finish(self) -> Result<Staged> {
        let missing = |part| eyre!("checker error: a checkpoint without its {part}");
        let (visited, visited_buckets) = self.visited.ok_or_else(|| missing("visited set"))?;
        let (frontier, states) = self.frontier.ok_or_else(|| missing("frontier"))?;
        let lineage = self.lineage.ok_or_else(|| missing("lineage log"))?;
        Ok(Staged { visited, visited_buckets, lineage, frontier, states })
    }
}

/// What the manifest says of the data files about to be committed
struct Segments {
    visited: Vec<Value>,
    frontier: Value,
    arena: Option<Arena>,
}

/// The data files of a checkpoint about to be committed
struct Staged {
    visited: Entry,
    visited_buckets: Option<u64>,
    lineage: Entry,
    frontier: Entry,
    states: u64,
}

/// The checkpoint a directory's manifest names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Committed {
    seq: u64,
    /// None where a search that starts again replaces it
    depth: Option<u64>,
}

/// The name of the data directory of save `seq`
fn data_name(seq: u64) -> String {
    format!("ckpt-{seq}")
}

/// A committed checkpoint of either engine, read back for `--recover`
enum Resume {
    Compiled(Loaded),
    Search(LoadedSearch),
}

/// A committed checkpoint of the interpreter's search
struct LoadedSearch {
    from: PathBuf,
    data: PathBuf,
    seq: u64,
    depth: u64,
    seconds: f64,
    saved: Entry,
}

/// A committed checkpoint of a compiled search, read back for `--recover`
pub(crate) struct Loaded {
    /// The directory `--recover` named
    from: PathBuf,
    data: PathBuf,
    seq: u64,
    pub(crate) tot: Totals,
    visited: Entry,
    visited_buckets: Option<u64>,
    lineage: Entry,
    frontier: Entry,
    pub(crate) states: u64,
    /// The model's own words per state, which the frontier holds of each
    words: usize,
    seconds: f64,
    /// The arena snapshot's length and FNV-1a, for a model whose states hold interned handles
    arena: Option<(u64, u64)>,
}

impl Loaded {
    /// Compact bucket count when `visited.bin` stores raw compact-set buckets, else None
    pub(crate) fn visited_buckets(&self) -> Option<u64> {
        self.visited_buckets
    }

    /// Streams raw compact-set bucket words (`cset::WORDS` words per bucket) to `f`
    pub(crate) fn read_visited_buckets(&self, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        if self.visited_buckets.is_none() {
            bail!("--recover {}: checkpoint visited set is not stored as compact buckets", self.from.display());
        }
        self.read_entry_in(&self.visited, BLOCK / crate::cset::WORDS * crate::cset::WORDS, f)
    }

    /// Streams the saved visited keys (1 word each, or 2 words each when `wide`) to `f`
    pub(crate) fn read_visited(&self, wide: bool, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        if let Some(nb) = self.visited_buckets {
            if wide {
                bail!("--recover {}: compact bucket checkpoint cannot provide 128-bit keys", self.from.display());
            }
            let g = crate::cset::Geo::new(nb);
            let mut j0 = 0u64;
            let mut keys = Vec::new();
            return self.read_entry_in(&self.visited, BLOCK / crate::cset::WORDS * crate::cset::WORDS, |words| {
                keys.clear();
                for w in words.as_chunks::<{ crate::cset::WORDS }>().0 {
                    g.keys(j0, w, |k| keys.push(k));
                    j0 += 1;
                }
                if !keys.is_empty() {
                    f(&keys)?;
                }
                Ok(())
            });
        }
        let stride = if wide { 2 } else { 1 };
        self.read_entry_in(&self.visited, BLOCK / stride * stride, f)
    }

    /// Streams the saved lineage words to `f`
    pub(crate) fn read_lineage(&self, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read_entry_in(&self.lineage, BLOCK, f)
    }

    /// Calls `f` with the frontier's packed states, `w` words each with the words past the
    /// model's own zero, in blocks of whole states
    pub(crate) fn read_frontier(&self, w: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let own = self.words;
        if own == w {
            return self.read_entry_in(&self.frontier, BLOCK / w * w, f);
        }
        if own > w {
            bail!("checker error: states of {own} words held in {w}");
        }
        let mut wide = Vec::with_capacity(BLOCK / own * w);
        self.read_entry_in(&self.frontier, BLOCK / own * own, |words| {
            wide.clear();
            for s in words.chunks_exact(own) {
                wide.extend_from_slice(s);
                wide.resize(wide.len() + (w - own), 0);
            }
            f(&wide)
        })
    }

    fn read_entry_in(&self, e: &Entry, block: usize, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        e.read_in(&self.from, &self.data, block, f)
    }
}

impl Entry {
    /// Gives `f` the file in `data` a block at a time, and fails where it differs from what the
    /// checkpoint in `from` saved
    fn read_in(&self, from: &Path, data: &Path, block: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let path = data.join(&self.name);
        let mut r = BufReader::with_capacity(1 << 20, File::open(&path).map_err(|err| eyre!("--recover {}: {err}", path.display()))?);
        let mut sum = Sum::new();
        let mut left = self.words;
        let mut buf = vec![0u64; block.max(1)];
        while left > 0 {
            let n = left.min(buf.len() as u64) as usize;
            r.read_exact(as_bytes_mut(&mut buf[..n])).map_err(|err| eyre!("--recover {}: {err}", path.display()))?;
            sum.add(&buf[..n]);
            f(&buf[..n])?;
            left -= n as u64;
        }

        if sum.0 != self.sum || r.read(&mut [0u8])? != 0 {
            bail!("--recover {}: {} is corrupt: its contents differ from what the checkpoint saved", from.display(), path.display());
        }

        Ok(())
    }

    /// Fails where the file in `data` is missing or truncated, before the run starts; its
    /// contents are checked as they are read
    fn check_length(&self, from: &Path, data: &Path) -> Result<()> {
        let bad = |why: String| eyre!("--recover {}: {why}", from.display());
        let path = data.join(&self.name);
        let len = fs::metadata(&path).map_err(|err| bad(format!("{}: {err}", path.display())))?.len();
        if Some(len) != self.words.checked_mul(8) {
            return Err(bad(format!("{} is truncated or corrupt: {len} bytes where the checkpoint saved {}", path.display(), self.words.saturating_mul(8))));
        }
        Ok(())
    }
}

/// Outcome of a checkpoint level boundary
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Boundary {
    /// Proceed with expanding the next level
    Continue,
    /// Stop cleanly at the committed checkpoint
    Pause,
    /// The interned-value arena left an operation unanswered, so nothing was committed
    Unanswered(ArenaUnanswered),
}

/// A run's checkpointing: where it saves, when, and the checkpoint it resumed from
pub(crate) struct Session {
    dir: PathBuf,
    report_dir: NonEmpty,
    interval: Duration,
    last: Instant,
    started: Instant,
    /// What `dir` holds, saved by this run or resumed from. The next save takes the next number,
    /// so it never touches the data of this one
    committed: Option<Committed>,
    pause_at: Option<u64>,
    saves: u64,
    save_s: f64,
    identity: Value,
    /// The model's own words per state, none for the interpreter's search
    words: usize,
    /// The model's arena, saved with each checkpoint, when its states hold interned handles
    intern: Option<InternHooks>,
    resume: Option<Resume>,
    /// `--recover`'s directory and depth, for the report
    resumed: Option<(NonEmpty, u64)>,
    prior_s: f64,
    /// `dir/lock`, and `--recover`'s when it is another directory, held for the whole run
    _locks: Vec<File>,
    /// Restores the caller's SIGINT and SIGTERM handlers when the session ends, or once its search
    /// turns out to be one it cannot save
    signals: Option<SignalHandlers>,
}

/// Previous SIGINT and SIGTERM dispositions saved while a checkpointing session runs,
/// restored on drop so later in-process work keeps the caller's signal handling
struct SignalHandlers {
    #[cfg(unix)]
    saved: [(libc::c_int, Option<libc::sigaction>); 2],
}

impl Drop for SignalHandlers {
    fn drop(&mut self) {
        #[cfg(unix)]
        for (sig, old) in &self.saved {
            if let Some(old) = old {
                // SAFETY: `old` is a disposition returned by `sigaction`
                unsafe {
                    libc::sigaction(*sig, old, std::ptr::null_mut());
                }
            }
        }
        #[cfg(windows)]
        // SAFETY: removes the handler installed by `install_handlers`
        unsafe {
            windows_sys::Win32::System::Console::SetConsoleCtrlHandler(Some(on_ctrl), 0);
        }
        // clear PAUSE after restoring handlers so a signal delivered during restore cannot
        // leave PAUSE set for a later session
        PAUSE.store(false, Ordering::SeqCst);
    }
}

impl SignalHandlers {
    /// Gives the signals back to the caller's handlers, along with one that asked for a pause no
    /// checkpoint can serve
    fn hand_back(self) {
        drop(self);
        match ASKED.swap(0, Ordering::SeqCst) {
            0 => {}
            #[cfg(unix)]
            // SAFETY: `sig` is a signal `on_signal` handled, whose handler is the caller's again
            sig => unsafe {
                libc::raise(sig);
            },
            #[cfg(not(unix))]
            _ => std::process::exit(130),
        }
    }
}

/// Set by SIGINT or SIGTERM: pause at the next level boundary
static PAUSE: AtomicBool = AtomicBool::new(false);
/// The signal that set [`PAUSE`], 0 before any. Windows has the one value 1
static ASKED: AtomicI32 = AtomicI32::new(0);
/// What a second Ctrl-C prints as it stops the run
#[cfg(any(unix, windows))]
const STOPPED: &str = "\nstopped by a second Ctrl-C before the next checkpoint; the last one is kept\n";

#[cfg(unix)]
extern "C" fn on_signal(sig: libc::c_int) {
    // a second Ctrl-C stops the run at once; SIGTERM may arrive twice from a supervisor
    // signalling the whole process group, so it only ever pauses
    ASKED.store(sig, Ordering::SeqCst);
    if PAUSE.swap(true, Ordering::SeqCst) && sig == libc::SIGINT {
        let msg = STOPPED.as_bytes();
        // SAFETY: write and _exit are async-signal-safe, and msg outlives the call
        unsafe {
            libc::write(2, msg.as_ptr().cast(), msg.len());
            libc::_exit(130);
        }
    }
}

#[cfg(unix)]
fn install_handlers() -> SignalHandlers {
    ASKED.store(0, Ordering::SeqCst);
    PAUSE.store(false, Ordering::SeqCst);
    let saved = [libc::SIGINT, libc::SIGTERM].map(|sig| {
        // SAFETY: the handler only touches an atomic and calls write/_exit, all async-signal-safe
        unsafe {
            let mut old: libc::sigaction = std::mem::zeroed();
            let mut act: libc::sigaction = std::mem::zeroed();
            act.sa_sigaction = on_signal as *const () as libc::sighandler_t;
            act.sa_flags = libc::SA_RESTART;
            libc::sigemptyset(&mut act.sa_mask);
            let prev = (libc::sigaction(sig, &act, &mut old) == 0).then_some(old);
            (sig, prev)
        }
    });
    // unblock signals the parent held across exec so a startup pause delivers to on_signal now
    // SAFETY: sigemptyset, sigaddset and sigprocmask only touch the stack-local sigset_t
    unsafe {
        let mut set: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        libc::sigaddset(&mut set, libc::SIGINT);
        libc::sigaddset(&mut set, libc::SIGTERM);
        libc::sigprocmask(libc::SIG_UNBLOCK, &set, std::ptr::null_mut());
    }
    SignalHandlers { saved }
}

#[cfg(windows)]
unsafe extern "system" fn on_ctrl(kind: u32) -> windows_sys::core::BOOL {
    use windows_sys::Win32::System::Console::{CTRL_BREAK_EVENT, CTRL_C_EVENT};
    if kind != CTRL_C_EVENT && kind != CTRL_BREAK_EVENT {
        return 0;
    }

    ASKED.store(1, Ordering::SeqCst);
    if PAUSE.swap(true, Ordering::SeqCst) && kind == CTRL_C_EVENT {
        eprint!("{STOPPED}");
        std::process::exit(130);
    }

    1
}

#[cfg(windows)]
fn install_handlers() -> SignalHandlers {
    ASKED.store(0, Ordering::SeqCst);
    PAUSE.store(false, Ordering::SeqCst);
    // SAFETY: the handler only touches an atomic or exits the process
    unsafe { windows_sys::Win32::System::Console::SetConsoleCtrlHandler(Some(on_ctrl), 1) };
    SignalHandlers {}
}

#[cfg(not(any(unix, windows)))]
fn install_handlers() -> SignalHandlers {
    ASKED.store(0, Ordering::SeqCst);
    PAUSE.store(false, Ordering::SeqCst);
    SignalHandlers {}
}

/// Syncs a directory's entries to disk, so a rename or a new entry in it outlives a crash; on
/// Windows `rename` writes through instead
fn sync_dir(dir: &Path) -> Result<()> {
    #[cfg(unix)]
    File::open(dir)?.sync_all()?;
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

/// Renames `from` to `to` in `dir`, replacing a file `to`, and returns once the rename is on
/// disk
fn rename(from: &Path, to: &Path, dir: &Path) -> Result<()> {
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        use windows_sys::Win32::Storage::FileSystem::{MOVEFILE_REPLACE_EXISTING, MOVEFILE_WRITE_THROUGH, MoveFileExW};
        // the raw call gets no long-path handling from std, so it gets `\\?\` paths, which
        // must be absolute and normalized as `absolute` leaves them
        let wide = |p: &Path| -> Result<Vec<u16>> {
            let abs = std::path::absolute(p)?;
            let text = abs.to_string_lossy();
            // `\\server\share\x` becomes `\\?\UNC\server\share\x`, and `C:\x` becomes `\\?\C:\x`
            let (prefix, skip) = if text.starts_with(r"\\?\") {
                ("", 0)
            } else if text.starts_with(r"\\") {
                (r"\\?\UNC", 1)
            } else {
                (r"\\?\", 0)
            };
            Ok(prefix.encode_utf16().chain(abs.as_os_str().encode_wide().skip(skip)).chain([0]).collect())
        };
        // a directory cannot be renamed with MOVEFILE_REPLACE_EXISTING
        let flags = if from.is_dir() { MOVEFILE_WRITE_THROUGH } else { MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH };
        let (src, dst) = (wide(from)?, wide(to)?);
        // SAFETY: both paths are NUL-terminated wide strings that outlive the call
        if unsafe { MoveFileExW(src.as_ptr(), dst.as_ptr(), flags) } == 0 {
            bail!("rename {} to {}: {}", from.display(), to.display(), std::io::Error::last_os_error());
        }

        let _ = dir;
        Ok(())
    }

    #[cfg(not(windows))]
    {
        fs::rename(from, to)?;
        sync_dir(dir)
    }
}

/// Takes `dir/lock` for this run, creating `dir` and any missing parents durably
fn lock(dir: &Path, flag: &str) -> Result<File> {
    let made = |e: std::io::Error| eyre!("{flag} {}: {e}", dir.display());
    // each directory this creates is an entry in its parent, which must reach the disk too
    let absent: Vec<&Path> = dir.ancestors().take_while(|a| !a.as_os_str().is_empty() && !a.exists()).collect();
    fs::create_dir_all(dir).map_err(made)?;
    for a in absent.iter().rev() {
        let parent = a.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        sync_dir(parent).map_err(|e| eyre!("{flag} {}: {e}", parent.display()))?;
    }

    let path = dir.join(LOCK);
    let f = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&path).map_err(|e| eyre!("{flag} {}: {e}", path.display()))?;
    match try_lock(&f) {
        Ok(true) => Ok(f),
        Ok(false) => bail!("{flag} {}: another run is using this checkpoint directory", dir.display()),
        Err(e) => bail!("{flag} {}: {e}", path.display()),
    }
}

/// Takes the exclusive lock std's `File::try_lock` takes, without needing its Rust 1.89, and
/// says whether it got it
fn try_lock(f: &File) -> std::io::Result<bool> {
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd;
        // SAFETY: the descriptor is open for the call, and flock touches nothing else
        if unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } == 0 {
            return Ok(true);
        }

        let e = std::io::Error::last_os_error();
        if e.kind() == std::io::ErrorKind::WouldBlock { Ok(false) } else { Err(e) }
    }

    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Foundation::{ERROR_IO_PENDING, ERROR_LOCK_VIOLATION};
        use windows_sys::Win32::Storage::FileSystem::{LOCKFILE_EXCLUSIVE_LOCK, LOCKFILE_FAIL_IMMEDIATELY, LockFileEx};
        // SAFETY: OVERLAPPED is plain data, all zeros locks from offset 0
        let mut at = unsafe { std::mem::zeroed() };
        // SAFETY: the handle is open for the call, and `at` outlives it
        if unsafe { LockFileEx(f.as_raw_handle(), LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, u32::MAX, u32::MAX, &mut at) } != 0 {
            return Ok(true);
        }

        let e = std::io::Error::last_os_error();
        let held = [ERROR_LOCK_VIOLATION, ERROR_IO_PENDING].map(|c| Some(c as i32));
        if held.contains(&e.raw_os_error()) { Ok(false) } else { Err(e) }
    }

    #[cfg(not(any(unix, windows)))]
    {
        let _ = f;
        Ok(true)
    }
}

use warpspec_abi::wire::{Arena, CheckpointManifest, CheckpointTotals, NonEmpty};

/// The checkpoint `dir/manifest.json` names, checked against the model `id` and its files
fn load(dir: &Path, id: &Value) -> Result<Resume> {
    let body = manifest(dir, id)?;
    match SavedBy::of(id) {
        Some(SavedBy::Interpreter) => load_search(dir, body).map(Resume::Search),
        Some(SavedBy::Compiled) | None => load_compiled(dir, id, body).map(Resume::Compiled),
    }
}

/// The interpreter's checkpoint the checked manifest `body` in `dir` describes
fn load_search(dir: &Path, body: Value) -> Result<LoadedSearch> {
    let parse = || -> Option<LoadedSearch> {
        let body: CheckpointManifest = serde_json::from_value(body).ok()?;
        let data = body.data.as_str();
        (data == data_name(body.seq)).then_some(())?;
        Some(LoadedSearch {
            from: dir.to_path_buf(),
            data: dir.join(data),
            seq: body.seq,
            depth: body.totals.depth,
            seconds: body.milliseconds as f64 / 1000.0,
            saved: Entry::parse(&body.frontier)?,
        })
    };
    let l = parse().ok_or_else(|| eyre!("--recover {}: {MANIFEST} is corrupt: a field is missing or malformed", dir.display()))?;
    l.saved.check_length(dir, &l.data)?;
    Ok(l)
}

/// What `dir/manifest.json` says besides its checksum, checked against the search `id`
fn manifest(dir: &Path, id: &Value) -> Result<Value> {
    let bad = |why: &str| eyre!("--recover {}: {why}", dir.display());
    let text = match fs::read(dir.join(MANIFEST)) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(bad(&format!("no checkpoint here ({MANIFEST} is missing); --checkpoint DIR saves one")));
        }
        Err(e) => return Err(bad(&format!("{MANIFEST}: {e}"))),
    };
    let m: Value = serde_json::from_slice(&text).map_err(|e| bad(&format!("{MANIFEST} is corrupt or truncated ({e})")))?;
    if m.get("format").and_then(Value::as_str) != Some(FORMAT) {
        return Err(bad(&format!("{MANIFEST} is not a warpspec checkpoint")));
    }

    let version = m.get("version").and_then(Value::as_u64);
    match version {
        Some(VERSION) => {}
        v => return Err(bad(&format!("checkpoint format version {} is not this build's {VERSION}", v.map_or("?".to_string(), |v| v.to_string())))),
    }

    let mut body = m.clone();
    let sum = body.as_object_mut().and_then(|o| o.remove("checksum"));
    if sum.as_ref().and_then(Value::as_str) != Some(format!("{:016x}", fnv(canonical(&body).as_bytes())).as_str()) {
        return Err(bad(&format!("{MANIFEST} is corrupt: its contents do not match its checksum")));
    }

    let saved = m.get("identity").ok_or_else(|| bad(&format!("{MANIFEST} has no model identity")))?;
    match (SavedBy::of(saved), SavedBy::of(id)) {
        (Some(was), Some(is)) if was == is => {}
        (Some(SavedBy::Interpreter), _) => {
            return Err(bad("the interpreter's search saved this checkpoint, and no compiled search goes on from it; resume without --cpu-backend"));
        }
        (Some(SavedBy::Compiled), _) => {
            return Err(bad("a compiled search saved this checkpoint, and the interpreter does not go on from it; resume without --cpu-backend"));
        }
        (None, _) => return Err(bad(&format!("{MANIFEST} names an engine this build does not have"))),
    }
    // the width before the model, so a run at the other width is told how to resume rather
    // than that it checks another model
    match (fingerprint_bits(saved), fingerprint_bits(id)) {
        (Some(n), Some(m)) if n == m => {}
        (Some(n), Some(m)) => {
            let how = if m > 64 { "without" } else { "with" };
            return Err(bad(&format!("the checkpoint keys its visited set on {n}-bit fingerprints and this run on {m}; resume {how} --fp128")));
        }
        _ => return Err(bad(&format!("{MANIFEST} is corrupt: its {FINGERPRINT_BITS} is not a width"))),
    }
    if let Some(obj) = id.as_object() {
        // what a reader can tell two models apart by comes before the hash of their code, and
        // the deadlock check, which differs only between runs of one model, comes last
        let mut fields: Vec<_> = obj.iter().filter(|(k, _)| *k != FINGERPRINT_BITS).collect();
        fields.sort_by_key(|(k, _)| match k.as_str() {
            "source_hash" => 1,
            "check_deadlock" => 2,
            _ => 0,
        });
        for (k, want) in fields {
            let got = saved.get(k).unwrap_or(&Value::Null);
            if got != want {
                let why = match k.as_str() {
                    "source_hash" => "the checkpoint is of a different model: the spec, its cfg, a generator flag such as --int-bits or the --lib library differs from the run that saved it".to_string(),
                    "check_deadlock" => format!("the run that saved the checkpoint had deadlock checking {got}, and this one has it {want}; resume with --no-deadlock exactly when the saving run had it"),
                    "symmetry_frontier_order" => "the checkpoint was saved without deterministic SYMMETRY frontier ordering and cannot be resumed safely; start a fresh check".to_string(),
                    "search" => "the checkpoint is of a different check: the spec, a module it loads, its cfg, an option of the check or the warpspec build differs from the run that saved it".to_string(),
                    _ => format!("the checkpoint is of a different model: its {k} is {got}, this model's is {want}"),
                };
                return Err(bad(&why));
            }
        }
    }
    Ok(body)
}

/// The compiled search's checkpoint the checked manifest `body` in `dir` describes, for the
/// model `id`
fn load_compiled(dir: &Path, id: &Value, body: Value) -> Result<Loaded> {
    let bad = |why: &str| eyre!("--recover {}: {why}", dir.display());
    let parse = || -> Option<Loaded> {
        let body: CheckpointManifest = serde_json::from_value(body).ok()?;
        let t = body.totals;
        let tot = Totals {
            init: t.init?,
            gen_all: t.generated_all,
            gen_in: t.generated_in_model,
            distinct: t.distinct,
            depth: t.depth,
            widest: t.widest_level,
        };
        let data = body.data.as_str();
        if data != data_name(body.seq) {
            return None;
        }
        let [visited_v] = body.visited.as_slice() else {
            return None;
        };
        let visited_buckets = match visited_v.get("buckets") {
            None => None,
            Some(v) => Some(v.as_u64()?),
        };
        let f = &body.frontier;
        Some(Loaded {
            from: dir.to_path_buf(),
            data: dir.join(data),
            seq: body.seq,
            tot,
            visited: Entry::parse(visited_v)?,
            visited_buckets,
            lineage: Entry::parse(f.get("lineage")?)?,
            frontier: Entry::parse(f)?,
            states: f.get("states")?.as_u64()?,
            words: usize::try_from(id.get("state_words")?.as_u64()?).ok().filter(|&w| w > 0)?,
            seconds: body.milliseconds as f64 / 1000.0,
            arena: match body.intern {
                None => None,
                Some(a) => Some((a.bytes, u64::from_str_radix(a.fnv.as_str(), 16).ok()?)),
            },
        })
    };
    let l = parse().ok_or_else(|| bad(&format!("{MANIFEST} is corrupt: a field is missing or malformed")))?;
    if Some(l.frontier.words) != l.states.checked_mul(l.words as u64) {
        return Err(bad(&format!("{MANIFEST} is corrupt: its frontier's length does not match its states")));
    }
    if let Some(nb) = l.visited_buckets {
        if nb < crate::cset::MIN_NB
            || fingerprint_bits(id) != Some(64)
            || Some(l.visited.words) != nb.checked_mul(crate::cset::WORDS as u64)
        {
            return Err(bad(&format!("{MANIFEST} is corrupt: its visited buckets length does not match its geometry")));
        }
    } else {
        let key_words = match fingerprint_bits(id) {
            Some(128) => 2u64,
            _ => 1u64,
        };
        if Some(l.visited.words) != l.tot.distinct.checked_mul(key_words) {
            return Err(bad(&format!("{MANIFEST} is corrupt: its visited set length does not match its distinct count")));
        }
    }

    for e in [&l.visited, &l.lineage, &l.frontier] {
        e.check_length(dir, &l.data)?;
    }

    Ok(l)
}

impl Session {
    /// The run's checkpointing, or None without `--checkpoint` or `--recover`; loads the
    /// checkpoint `--recover` names and catches SIGINT and SIGTERM. `deadlock` is whether the
    /// run checks deadlock and `wide` whether it tells states apart by 128-bit fingerprints,
    /// which must both match the run that saved the checkpoint
    pub(crate) fn open<P: Spec>(args: &CheckpointArgs, deadlock: bool, wide: bool) -> Result<Option<Self>> {
        Self::open_meta(P::meta(), P::words(), args, deadlock, wide)
    }

    fn open_meta(meta: &'static SpecMeta, words: usize, args: &CheckpointArgs, deadlock: bool, wide: bool) -> Result<Option<Self>> {
        Self::identified(words, meta.intern, args, identity(meta, words, deadlock, if wide { 128 } else { 64 }), Begins::Asked)
    }

    /// The packed artifact identifies both the code and its seed across CPU engines
    pub(crate) fn claim<P: Spec>(
        args: &CheckpointArgs,
        request: &warpspec_abi::wire::claim::Request,
        wide: bool,
    ) -> Result<Option<Self>> {
        Self::claim_meta(P::meta(), P::words(), args, request, wide)
    }

    fn claim_meta(
        meta: &'static SpecMeta,
        words: usize,
        args: &CheckpointArgs,
        request: &warpspec_abi::wire::claim::Request,
        wide: bool,
    ) -> Result<Option<Self>> {
        args.validate()?;
        if !args.active() {
            return Ok(None);
        }
        use warpspec_abi::wire::claim::{Encoding, Search};
        if request.seen_states {
            bail!("checkpoint recovery does not support specs that inspect seen states");
        }
        if request.search != Search::Bfs
            || !matches!(request.encoding, Encoding::Packed { .. })
            || meta.runtime.is_some()
        {
            bail!("checkpoint recovery requires a CPU safety search without runtime effects");
        }
        let mut id = json!({"state_words":words,"claim":request.encoding,"model":request.model,"check_deadlock":request.deadlock});
        if wide {
            id[FINGERPRINT_BITS] = json!(128);
        }
        Self::identified(words, meta.intern, args, id, Begins::Asked)
    }

    fn identified(words: usize, intern: Option<InternHooks>, args: &CheckpointArgs, id: Value, begins: Begins) -> Result<Option<Self>> {
        args.validate()?;
        let Some(dir) = args.checkpoint.clone().or_else(|| args.recover.clone()) else {
            return Ok(None);
        };
        // refuse unreportable paths before creating or locking either directory
        let path = |d: &Path| NonEmpty::try_from(d.display().to_string()).map_err(|_| eyre!("checkpoint directory cannot be blank"));
        let report_dir = path(&dir)?;
        let recovered_from = args.recover.as_deref().map(path).transpose()?;

        // a signal from here on pauses at the first level boundary rather than ending the run;
        // dropping the guard restores the caller's handlers on early error or when the session ends
        let signals = install_handlers();
        let flag = if args.checkpoint.is_some() { "--checkpoint" } else { "--recover" };
        // the locks come first, so no other run saves into a checkpoint while this one reads it
        let mut locks = vec![lock(&dir, flag)?];
        let same = args.recover.as_deref().is_some_and(|r| same_dir(r, &dir));
        if let (Some(r), false) = (&args.recover, same) {
            locks.push(lock(r, "--recover")?);
        }

        let again = begins == Begins::Again;
        let resume = args.recover.as_deref().map(|d| load(d, &id)).transpose()?;
        if let Some(Resume::Compiled(l)) = &resume {
            restore_arena(l, intern)?;
        }
        if !same && !again {
            if dir.join(MANIFEST).exists() {
                bail!("--checkpoint {}: the directory holds a checkpoint already; resume it with --recover {}, or remove it", dir.display(), dir.display());
            }

            // a new checkpoint goes in a directory of its own, so no save removes another's file;
            // a first save that never committed leaves only names the next first save replaces
            let (data, manifest) = (data_name(0), format!("{MANIFEST}.tmp"));
            let first = [LOCK, &data, &format!("{data}.tmp"), &manifest];
            let other = fs::read_dir(&dir)?.flatten().map(|e| e.file_name()).find(|n| !first.iter().any(|f| n == f));
            if let Some(n) = other {
                bail!("--checkpoint {}: the directory holds {} already; checkpoints go in a new or empty directory", dir.display(), n.to_string_lossy());
            }
        }

        let pause_at = match std::env::var(PAUSE_AT_DEPTH) {
            Ok(v) => Some(v.trim().parse::<u64>().map_err(|_| eyre!("{PAUSE_AT_DEPTH}={v:?} is not a depth"))?),
            Err(_) => None,
        };
        let now = Instant::now();
        // the sequence, depth and time of the search this one goes on from
        let prior = resume.as_ref().map(|l| match l {
            Resume::Compiled(l) => (l.seq, l.tot.depth, l.seconds),
            Resume::Search(l) => (l.seq, l.depth, l.seconds),
        });
        let committed = match prior {
            Some((seq, depth, _)) => same.then_some(Committed { seq, depth: Some(depth) }),
            None if again => replaced(&dir),
            None => None,
        };
        Ok(Some(Self {
            dir,
            report_dir,
            interval: Duration::from_secs(args.checkpoint_interval.unwrap_or(DEFAULT_INTERVAL)),
            last: now,
            started: now,
            committed,
            pause_at,
            saves: 0,
            save_s: 0.0,
            identity: id,
            words,
            intern,
            resumed: recovered_from.zip(prior.map(|(_, depth, _)| depth)),
            prior_s: prior.map_or(0.0, |(_, _, seconds)| seconds),
            resume,
            _locks: locks,
            signals: Some(signals),
        }))
    }

    /// The checkpoint to resume from, once
    pub(crate) fn take_resume(&mut self) -> Option<Loaded> {
        match self.resume.take()? {
            Resume::Compiled(l) => Some(l),
            Resume::Search(_) => unreachable!("the identity told the engines apart"),
        }
    }

    /// Whether a signal or the testing hook asks the run to pause at `depth`
    fn is_asked_to_pause(&self, depth: u64) -> bool {
        PAUSE.load(Ordering::SeqCst) || self.pause_at.is_some_and(|d| depth >= d)
    }

    /// At the boundary before the level at `tot.depth` expands: saves when the run is asked to
    /// pause or the interval has passed since the last save, unless `dir` holds this boundary
    /// already, writing the visited set and the frontier through `write`
    pub(crate) fn boundary(&mut self, tot: &Totals, write: impl FnOnce(&mut Stage) -> Result<()>) -> Result<Boundary> {
        let mut write = Some(write);
        self.boundary_dyn(tot, &mut |stage| write.take().expect("checkpoint write runs once")(stage))
    }

    fn boundary_dyn(&mut self, tot: &Totals, write: &mut dyn FnMut(&mut Stage) -> Result<()>) -> Result<Boundary> {
        let (words, intern) = (self.words, self.intern);
        self.boundary_with(tot, &mut |tmp| {
            if let Some(why) = intern.and_then(|h| (h.unanswered)()) {
                return Ok(Err(why));
            }
            let mut st = Stage { dir: tmp.to_path_buf(), visited: None, lineage: None, frontier: None, words };
            write(&mut st)?;
            let Staged { visited, visited_buckets, lineage, frontier, states } = st.finish()?;
            // the saved states name values by handle, so the arena goes with them; at a level
            // boundary no thread interns
            let arena = match intern {
                Some(h) => {
                    let bytes = match h.checkpoint() {
                        Ok(bytes) => bytes,
                        Err(why) => return Ok(Err(why)),
                    };
                    let mut f = File::create(tmp.join(ARENA)).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
                    f.write_all(&bytes)?;
                    f.sync_all()?;
                    Some(Arena { name: ARENA.to_string().try_into().expect("arena file"), bytes: bytes.len() as u64, fnv: format!("{:016x}", fnv(&bytes)).try_into().expect("hex checksum") })
                }
                None => None,
            };
            let mut fr = frontier.to_json();
            fr["states"] = json!(states);
            fr["lineage"] = lineage.to_json();
            let mut vis = visited.to_json();
            if let Some(nb) = visited_buckets {
                vis["buckets"] = json!(nb);
            }
            Ok(Ok(Segments { visited: vec![vis], frontier: fr, arena }))
        })
        .map(|at| match at {
            At::Continue => Boundary::Continue,
            At::Pause => Boundary::Pause,
            At::Unsaved(why) => Boundary::Unanswered(why),
        })
    }

    /// [`Self::boundary`] with the data files `fill` writes into the staging directory, or why it
    /// cannot
    fn boundary_with<U>(&mut self, tot: &Totals, fill: &mut dyn FnMut(&Path) -> Result<Result<Segments, U>>) -> Result<At<U>> {
        if self.committed.is_none_or(|c| c.depth != Some(tot.depth)) {
            if !self.is_asked_to_pause(tot.depth) && self.last.elapsed() < self.interval {
                return Ok(At::Continue);
            }
            if let Some(why) = self.save(tot, fill)? {
                return Ok(At::Unsaved(why));
            }
        }
        // a signal that came during the save pauses here too, on the checkpoint just written
        Ok(if self.is_asked_to_pause(tot.depth) { At::Pause } else { At::Continue })
    }

    fn save<U>(&mut self, tot: &Totals, fill: &mut dyn FnMut(&Path) -> Result<Result<Segments, U>>) -> Result<Option<U>> {
        let t = Instant::now();
        let seq = match self.committed {
            Some(last) => last.seq.checked_add(1).ok_or_else(|| eyre!("checkpoint sequence overflow"))?,
            None => 0,
        };
        let name = data_name(seq);

        // what an interrupted save left under this save's names was never committed
        let (tmp, data) = (self.dir.join(format!("{name}.tmp")), self.dir.join(&name));
        for stale in [&tmp, &data] {
            if stale.exists() {
                fs::remove_dir_all(stale)?;
            }
        }

        fs::create_dir(&tmp).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
        let Segments { visited, frontier, arena } = match fill(&tmp) {
            Ok(Ok(segments)) => segments,
            Ok(Err(why)) => {
                let _ = fs::remove_dir_all(&tmp);
                return Ok(Some(why));
            }
            Err(e) => return Err(e),
        };
        sync_dir(&tmp)?;
        rename(&tmp, &data, &self.dir)?;
        let mut manifest = serde_json::to_value(CheckpointManifest {
            format: FORMAT.into(), version: VERSION, seq,
            data: name.try_into().expect("checkpoint directory"), mode: None,
            identity: self.identity.clone(),
            totals: CheckpointTotals { init: Some(tot.init), generated_all: tot.gen_all, generated_in_model: tot.gen_in, distinct: tot.distinct, depth: tot.depth, widest_level: tot.widest },
            visited, frontier, intern: arena,
            milliseconds: ((self.prior_s + self.started.elapsed().as_secs_f64()) * 1000.0).round() as u64,
        })?;
        manifest["checksum"] = json!(format!("{:016x}", fnv(canonical(&manifest).as_bytes())));
        let next = self.dir.join(format!("{MANIFEST}.tmp"));
        {
            let mut f = File::create(&next)?;
            f.write_all(serde_json::to_string_pretty(&manifest)?.as_bytes())?;
            f.sync_all()?;
        }

        rename(&next, &self.dir.join(MANIFEST), &self.dir)?;
        // the new manifest is on disk, so the data the last one named is stale; nothing else
        // here is removed, as a save knows only the names it wrote
        if let Some(old) = self.committed.replace(Committed { seq, depth: Some(tot.depth) }) {
            let _ = fs::remove_dir_all(self.dir.join(data_name(old.seq)));
        }

        self.saves += 1;
        self.last = Instant::now();
        self.save_s += t.elapsed().as_secs_f64();
        Ok(None)
    }

    /// Sequence of the last committed save
    pub(crate) fn sequence(&self) -> Result<u64> {
        self.committed.map(|c| c.seq).ok_or_else(|| eyre!("pause without a checkpoint"))
    }

    /// The checkpointing report of a search that ended with its visited set in `index`
    pub(crate) fn summary(&self, index: VisitedIndex) -> warpspec_abi::wire::CheckpointReport {
        self.report(mode(index))
    }

    fn report(&self, mode: &str) -> warpspec_abi::wire::CheckpointReport {
        warpspec_abi::wire::CheckpointReport {
            dir: self.report_dir.clone(), saves: Some(self.saves), save_s: Some(self.save_s),
            depth: self.committed.and_then(|c| c.depth), mode: Some(mode.into()),
            recovered_from: self.resumed.as_ref().map(|(d, _)| d.clone()),
            recovered_depth: self.resumed.as_ref().map(|(_, d)| *d),
            seconds_total: Some(self.prior_s + self.started.elapsed().as_secs_f64()),
        }
    }
}

/// How a search begins under `--recover`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Begins {
    /// Where the options say
    Asked,
    /// At Init, in place of a search of the same check that could not go on, whose checkpoint the
    /// first save replaces
    Again,
}

/// What [`Session::boundary_with`] did, `U` why it could not save
enum At<U> {
    Continue,
    Pause,
    Unsaved(U),
}

/// The checkpoint in `dir` that the next save there replaces
fn replaced(dir: &Path) -> Option<Committed> {
    let m: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST)).ok()?).ok()?;
    Some(Committed { seq: m.get("seq")?.as_u64()?, depth: None })
}

/// What [`SearchCheckpoints::boundary`] did, `U` why the search could not be saved, which goes on
pub enum SearchBoundary<U> {
    Continue,
    Pause,
    Unsaved(U),
}

/// What the interpreter's search counted at a level boundary
#[derive(Clone, Copy, Debug)]
pub struct SearchTotals {
    pub init: u64,
    pub generated: u64,
    pub distinct: u64,
    /// The level about to expand
    pub depth: u64,
    pub widest: u64,
}

/// Checkpoints of the interpreter's search, in the directory, at the times and with the signals
/// of a compiled search's
pub struct SearchCheckpoints(Session);

/// The one data file of an interpreter's checkpoint
const SEARCH: &str = "search.bin";

impl SearchCheckpoints {
    /// The checkpoints `args` asks for of the search `identity` names, which goes on from the one
    /// `--recover` names
    pub fn open(args: &CheckpointArgs, identity: &str) -> Result<Option<Self>> {
        Self::begin(args, identity, Begins::Asked)
    }

    /// [`Self::open`] for a search that starts at Init in place of a compiled search of the same
    /// check, whose checkpoint the first save replaces
    pub fn open_again(args: &CheckpointArgs, identity: &str) -> Result<Option<Self>> {
        Self::begin(args, identity, Begins::Again)
    }

    fn begin(args: &CheckpointArgs, identity: &str, begins: Begins) -> Result<Option<Self>> {
        let id = json!({ENGINE: "interpreter", "search": identity});
        Session::identified(0, None, args, id, begins).map(|s| s.map(Self))
    }

    /// The bytes of the search to go on from, once, checked against what was saved
    pub fn resume(&mut self) -> Result<Option<impl Read + use<>>> {
        let l = match self.0.resume.take() {
            None => return Ok(None),
            Some(Resume::Compiled(_)) => unreachable!("the identity told the engines apart"),
            Some(Resume::Search(l)) => l,
        };
        l.saved.read_in(&l.from, &l.data, BLOCK, |_| Ok(()))?;
        let path = l.data.join(&l.saved.name);
        let file = File::open(&path).map_err(|e| eyre!("--recover {}: {e}", path.display()))?;
        Ok(Some(BufReader::with_capacity(1 << 20, file)))
    }

    /// At the boundary before the level at `tot.depth` expands: saves the bytes `write` gives when
    /// the run is asked to pause or a save is due. Where `write` cannot, a signal ends the process
    /// as it would without checkpoints
    pub fn boundary<U>(&mut self, tot: SearchTotals, write: &mut dyn FnMut(&mut dyn Write) -> std::io::Result<Result<(), U>>) -> Result<SearchBoundary<U>> {
        let tot = Totals { init: tot.init, gen_all: tot.generated, gen_in: tot.generated, distinct: tot.distinct, depth: tot.depth, widest: tot.widest };
        let at = self.0.boundary_with(&tot, &mut |tmp| {
            let mut out = Bytes { out: Out::create(tmp, SEARCH.to_string())?, rest: Vec::new() };
            if let Err(why) = write(&mut out).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))? {
                return Ok(Err(why));
            }
            Ok(Ok(Segments { visited: Vec::new(), frontier: out.finish()?.to_json(), arena: None }))
        })?;
        Ok(match at {
            At::Continue => SearchBoundary::Continue,
            At::Pause => SearchBoundary::Pause,
            At::Unsaved(why) => {
                // the search goes on with no checkpoint to pause on
                if let Some(signals) = self.0.signals.take() {
                    signals.hand_back();
                }
                SearchBoundary::Unsaved(why)
            }
        })
    }

    /// The checkpointing report of the search
    pub fn summary(&self) -> warpspec_abi::wire::CheckpointReport {
        self.0.report("interpreter")
    }
}

/// Puts bytes into a file of words, the last one filled with zeros
struct Bytes {
    out: Out,
    rest: Vec<u8>,
}

impl Bytes {
    fn put(&mut self, whole: usize) -> std::io::Result<()> {
        let words: Vec<u64> = self.rest[..whole].chunks_exact(8).map(|w| u64::from_ne_bytes(w.try_into().expect("eight bytes"))).collect();
        self.out.put_words(&words).map_err(std::io::Error::other)?;
        self.rest.drain(..whole);
        Ok(())
    }

    fn finish(mut self) -> Result<Entry> {
        self.rest.resize(self.rest.len().next_multiple_of(8), 0);
        self.put(self.rest.len())?;
        self.out.finish()
    }
}

impl Write for Bytes {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.rest.extend_from_slice(bytes);
        if self.rest.len() >= 1 << 16 {
            self.put(self.rest.len() / 8 * 8)?;
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Whether two paths name one directory
fn same_dir(a: &Path, b: &Path) -> bool {
    match (fs::canonicalize(a), fs::canonicalize(b)) {
        (Ok(x), Ok(y)) => x == y,
        _ => a == b,
    }
}

/// Restores the arena snapshot a checkpoint of a model with interned states saved, before the
/// model first uses its arena, so the saved states' handles mean what they meant
fn restore_arena(l: &Loaded, intern: Option<InternHooks>) -> Result<()> {
    let bad = |why: String| eyre!("--recover {}: {why}", l.from.display());
    match (intern, l.arena) {
        (None, None) => Ok(()),
        (Some(h), Some((len, sum))) => {
            let path = l.data.join(ARENA);
            let bytes = fs::read(&path).map_err(|e| bad(format!("{}: {e}", path.display())))?;
            if bytes.len() as u64 != len || fnv(&bytes) != sum {
                return Err(bad(format!("{} is truncated or corrupt", path.display())));
            }

            (h.install)(&bytes).map_err(|e| bad(format!("restoring the interned values: {e}")))
        }
        (Some(_), None) => Err(bad(format!("{MANIFEST} has no interned-value arena, which this model's states need"))),
        (None, Some(_)) => Err(bad(format!("{MANIFEST} saved an interned-value arena, which this model has none of"))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A claim search's report names the index it ended with, not the one it began with, and a
    /// checkpoint saved under one index resumes under another
    #[cfg(warpspec_repo_models)]
    #[test]
    fn claim_reports_name_the_index_the_search_ended_with() {
        use crate::generated::{ClaimSearch, WithModel};
        use crate::{Memory, Storage, StorageTable};
        use warpspec_abi::wire::claim::{ArtifactId, Encoding, ExecutionId, Request, Search, StartupId};

        type P = crate::generated::trace_diehard::Params;
        let _runtime = crate::rt::test_support::runtime_alone();
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Packed { artifact: ArtifactId::from_hex(&"a5".repeat(32)).expect("digest") },
            model: P::meta().name.to_owned().try_into().expect("model name"),
            words: (P::words() as u64).try_into().expect("state width"),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let root = std::env::temp_dir().join(format!("warpspec-ck-index-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let spill = |ram| Memory::Spill { dir: root.join("runs"), ram: Some(ram) };
        let compact = StorageTable::Compact(crate::cset::MIN_NB.try_into().expect("bucket count"));
        let run = |checkpoint: CheckpointArgs, table, memory| {
            let storage = Storage { checkpoint, table, memory, ..Default::default() }.resolve().expect("storage");
            let exit = ClaimSearch { model: P::meta().name, request: &request, storage: &storage }.run::<P>().expect("search");
            exit.checkpoint().expect("checkpointing report").clone()
        };
        for (name, table, memory, mode) in [
            ("exact", StorageTable::Exact, Memory::Automatic, "plain"),
            ("wide", StorageTable::Wide, Memory::Automatic, "plain"),
            ("compact", compact, Memory::Automatic, "compact"),
            ("in-memory", StorageTable::Exact, spill(1 << 30), "plain"),
            ("spilled", StorageTable::Exact, spill(32), "spill"),
        ] {
            let dir = root.join(name);
            let saving = CheckpointArgs { checkpoint: Some(dir.clone()), checkpoint_interval: Some(0), recover: None };
            let saved = run(saving, table, memory);
            assert_eq!(saved.mode.as_deref(), Some(mode), "{name}");
            assert!(saved.saves.is_some_and(|n| n > 1), "{name}: {saved:?}");
            let manifest: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST)).expect("manifest")).expect("json");
            assert_eq!(manifest["mode"], Value::Null, "{name}");

            let (resume_table, want_mode) = if table == StorageTable::Wide {
                let wrong = Storage {
                    checkpoint: CheckpointArgs { recover: Some(dir.clone()), ..Default::default() },
                    table: compact,
                    ..Default::default()
                }
                .resolve()
                .expect("storage");
                let err = ClaimSearch { model: P::meta().name, request: &request, storage: &wrong }
                    .run::<P>()
                    .expect_err("64-bit resume of 128-bit checkpoint must fail");
                assert!(err.to_string().contains("--fp128"), "{err}");
                (StorageTable::Wide, "plain")
            } else {
                (compact, "compact")
            };
            let resumed = run(CheckpointArgs { recover: Some(dir), ..Default::default() }, resume_table, Memory::Automatic);
            assert_eq!(resumed.mode.as_deref(), Some(want_mode), "{name}");
            assert_eq!(resumed.recovered_depth, saved.depth, "{name}");
        }

        let _ = fs::remove_dir_all(&root);
    }

    #[cfg(warpspec_repo_models)]
    #[test]
    fn blank_checkpoint_paths_fail_before_locking() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = crate::generated::trace_diehard::Params;
        for args in [
            CheckpointArgs { checkpoint: Some(PathBuf::new()), ..Default::default() },
            CheckpointArgs { recover: Some(PathBuf::from("   ")), ..Default::default() },
        ] {
            let err = Session::open::<P>(&args, true, false).err().expect("blank path");
            assert_eq!(err.to_string(), "checkpoint directory cannot be blank");
        }
        let mut seen_req = warpspec_abi::wire::claim::Request {
            startup: warpspec_abi::wire::claim::StartupId::fresh(),
            execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
            encoding: warpspec_abi::wire::claim::Encoding::Packed {
                artifact: warpspec_abi::wire::claim::ArtifactId::from_hex(&"a5".repeat(32)).expect("digest"),
            },
            model: P::meta().name.to_owned().try_into().expect("model name"),
            words: (P::words() as u64).try_into().expect("state width"),
            deadlock: false,
            liveness: false,
            seen_states: true,
            search: warpspec_abi::wire::claim::Search::Bfs,
        };
        let ck = CheckpointArgs { checkpoint: Some(PathBuf::from("unused")), ..Default::default() };
        let err = Session::claim::<P>(&ck, &seen_req, false).err().expect("seen_states refused");
        assert_eq!(err.to_string(), "checkpoint recovery does not support specs that inspect seen states");
        seen_req.seen_states = false;
        seen_req.search = warpspec_abi::wire::claim::Search::Continue;
        let err = Session::claim::<P>(&ck, &seen_req, false).err().expect("continue refused");
        assert_eq!(err.to_string(), "checkpoint recovery requires a CPU safety search without runtime effects");
    }

    /// Older v1 checkpoints are refused cleanly by version, never guessed at, and missing or
    /// malformed `totals.init` in v2 manifests is rejected as corrupt
    #[cfg(warpspec_repo_models)]
    #[test]
    fn v1_checkpoint_is_refused_by_version_and_v2_requires_init() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = crate::generated::trace_diehard::Params;
        let dir = std::env::temp_dir().join(format!("warpspec-v1-ckpt-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("temp dir");
        let data_name = "ckpt-0";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("data dir");
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited.bin"), &[1]);
        let l_sum = write_words(&data.join("lineage.bin"), &[1, 0, 0, 0, 0]);
        let f_sum = write_words(&data.join("frontier.bin"), &[0]);
        let id = identity(P::meta(), P::words(), true, 64);
        let write_manifest = |version: u64, totals: Value| {
            let mut m = json!({
                "format": FORMAT,
                "version": version,
                "seq": 0,
                "mode": "plain",
                "data": data_name,
                "identity": id,
                "totals": totals,
                "visited": [{"file": "visited.bin", "words": 1, "sum": v_sum}],
                "frontier": {"file": "frontier.bin", "words": 1, "sum": f_sum, "states": 1, "lineage": {"file": "lineage.bin", "words": 5, "sum": l_sum}},
                "milliseconds": 10,
            });
            let sum = format!("{:016x}", fnv(canonical(&m).as_bytes()));
            m["checksum"] = Value::String(sum);
            fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");
        };
        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };

        // v1 checkpoint is refused cleanly by version
        write_manifest(1, json!({"init": 1, "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 1, "widest_level": 1}));
        let err = Session::open::<P>(&args, true, false).err().expect("v1 refused");
        assert!(format!("{err:#}").contains("checkpoint format version 1 is not this build's 2"), "{err:#}");

        // v2 checkpoint without `init` or with malformed `init` is rejected as corrupt
        for totals in [
            json!({"generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 1, "widest_level": 1}),
            json!({"init": "bad", "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 1, "widest_level": 1}),
        ] {
            write_manifest(VERSION, totals);
            let err = Session::open::<P>(&args, true, false).err().expect("bad init fails");
            assert!(format!("{err:#}").contains("corrupt"), "{err:#}");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    /// A non-SYMMETRY model keeps its exact prior checkpoint identity, while a SYMMETRY model
    /// requires `symmetry_frontier_order` so pre-fix checkpoints whose frontiers may hold
    /// race-selected orbit representatives are refused on recovery
    #[test]
    fn symmetry_checkpoints_refuse_pre_ordered_manifests() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type NonSym = crate::generated::trace_diehard::Params;
        type Sym = crate::generated::voting::Params;
        assert!(identity(NonSym::meta(), NonSym::words(), true, 64).get("symmetry_frontier_order").is_none());
        let sym_id = identity(Sym::meta(), Sym::words(), true, 64);
        assert_eq!(sym_id.get("symmetry_frontier_order"), Some(&json!("bfs-1-worker")));

        let dir = std::env::temp_dir().join(format!("warpspec-ck-sym-order-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let data_name = "ckpt-0";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("create checkpoint dir");
        let w = Sym::words();
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited.bin"), &[1]);
        let l_sum = write_words(&data.join("lineage.bin"), &[1, 0, 0, 0, 0]);
        let f_sum = write_words(&data.join("frontier.bin"), &vec![0u64; w]);

        // Pre-fix manifest: same model identity except `symmetry_frontier_order` is absent
        let mut old_id = sym_id;
        old_id.as_object_mut().expect("object").remove("symmetry_frontier_order");
        let mut m = json!({
            "format": FORMAT,
            "version": VERSION,
            "seq": 0,
            "mode": "plain",
            "data": data_name,
            "identity": old_id,
            "totals": {"init": 1, "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 1, "widest_level": 1},
            "visited": [{"file": "visited.bin", "words": 1, "sum": v_sum}],
            "frontier": {"file": "frontier.bin", "words": w, "sum": f_sum, "states": 1, "lineage": {"file": "lineage.bin", "words": 5, "sum": l_sum}},
            "milliseconds": 10,
        });
        let sum = format!("{:016x}", fnv(canonical(&m).as_bytes()));
        m["checksum"] = Value::String(sum);
        fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");

        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };
        let err = Session::open::<Sym>(&args, true, false).err().expect("pre-fix symmetry checkpoint must be refused");
        assert!(format!("{err:#}").contains("deterministic SYMMETRY frontier ordering"), "{err:#}");

        let _ = fs::remove_dir_all(&dir);
    }

    /// A generated model's identity is its code: comments, such as the header that names the
    /// spec and cfg by path, leave it as it was, and any change to the code is another model
    #[test]
    fn the_source_hash_is_the_models_code_without_comments() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let hash = |s: &str| source_hash(s.as_bytes());
        let header = "//! Generated by warpspec-gen from DieHard.tla with DieHard.cfg; do not edit";
        let moved = src.replacen(header, "//! Generated by warpspec-gen from /elsewhere/DieHard.tla with /elsewhere/DieHard.cfg; do not edit", 1);
        let reworded = src.replacen("    // emitted from warpspec-lir\n", "    // emitted by the lowering\n", 1);
        for same in [moved, reworded] {
            assert_ne!(same, src);
            assert_eq!(hash(&same), hash(src));
        }
        for (old, new) in [
            ("pub const INIT_AT: &[u32] = &[];", "pub const INIT_AT: &[u32] = &[1, 0];"),
            ("pub const TLC_ACTION_IDS: &[u32] = &[0, 1, 2, 3, 4, 5];", "pub const TLC_ACTION_IDS: &[u32] = &[0, 1, 2, 3, 5, 4];"),
            ("        const PRUNED: bool = true;", "        const PRUNED: bool = false;"),
            ("pub const INIT_EVAL_ERROR: &str = \"\";", "pub const INIT_EVAL_ERROR: &str = \"boom\";"),
        ] {
            let edited = src.replacen(old, new, 1);
            assert_ne!(edited, src, "{old}");
            assert_ne!(hash(&edited), hash(src), "{old}");
        }
    }

    /// A checkpoint whose identity is this model's resumes with its counts, while one saved
    /// from other code, or at another fingerprint width, is refused with why
    #[cfg(warpspec_repo_models)]
    #[test]
    fn a_checkpoint_resumes_only_on_the_code_that_saved_it() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = crate::generated::trace_diehard::Params;
        let id = identity(P::meta(), P::words(), true, 64);
        let ModelCode::Generated(src) = P::meta().code else { panic!("trace_diehard is generated") };
        assert_eq!(src, include_str!("../../../model/gen/trace_diehard.rs").as_bytes());
        assert_eq!(id["source_hash"], json!(format!("{:016x}", source_hash(src))));
        assert!(id.get(FINGERPRINT_BITS).is_none(), "a 64-bit run names no width");

        let dir = std::env::temp_dir().join(format!("warpspec-ck-code-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let data_name = "ckpt-0";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("data dir");
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited.bin"), &[1]);
        let l_sum = write_words(&data.join("lineage.bin"), &[1, 0, 0, 0, 0]);
        let f_sum = write_words(&data.join("frontier.bin"), &[0]);
        let write_manifest = |identity: &Value| {
            let mut m = json!({
                "format": FORMAT,
                "version": VERSION,
                "seq": 0,
                "mode": "plain",
                "data": data_name,
                "identity": identity,
                "totals": {"init": 1, "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 1, "widest_level": 1},
                "visited": [{"file": "visited.bin", "words": 1, "sum": v_sum}],
                "frontier": {"file": "frontier.bin", "words": 1, "sum": f_sum, "states": 1, "lineage": {"file": "lineage.bin", "words": 5, "sum": l_sum}},
                "milliseconds": 10,
            });
            m["checksum"] = Value::String(format!("{:016x}", fnv(canonical(&m).as_bytes())));
            fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");
        };
        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };

        write_manifest(&id);
        let mut sess = Session::open::<P>(&args, true, false).expect("open checkpoint").expect("active");
        let loaded = sess.take_resume().expect("resume");
        assert_eq!((loaded.tot.init, loaded.tot.distinct, loaded.tot.depth), (1, 1, 1));
        drop(sess);

        let edited = String::from_utf8(src.to_vec()).expect("utf-8").replacen("pub const INIT_AT: &[u32] = &[];", "pub const INIT_AT: &[u32] = &[1, 0];", 1);
        let mut other = id.clone();
        other["source_hash"] = json!(format!("{:016x}", source_hash(edited.as_bytes())));
        assert_ne!(other, id);
        write_manifest(&other);
        let err = Session::open::<P>(&args, true, false).err().expect("other code is refused");
        assert!(format!("{err:#}").contains("the checkpoint is of a different model"), "{err:#}");

        let mut wide = id.clone();
        wide[FINGERPRINT_BITS] = json!(128);
        write_manifest(&wide);
        let err = Session::open::<P>(&args, true, false).err().expect("another width is refused");
        assert!(format!("{err:#}").contains("resume with --fp128"), "{err:#}");

        let _ = fs::remove_dir_all(&dir);
    }

    /// SIGINT and SIGTERM handled by a caller that counts them, until this is dropped
    #[cfg(unix)]
    struct Caller([(libc::c_int, libc::sigaction); 2]);

    #[cfg(unix)]
    static HEARD: AtomicI32 = AtomicI32::new(0);

    #[cfg(unix)]
    extern "C" fn sentinel(_: libc::c_int) {
        HEARD.fetch_add(1, Ordering::SeqCst);
    }

    #[cfg(unix)]
    impl Caller {
        fn listen() -> Self {
            HEARD.store(0, Ordering::SeqCst);
            Self([libc::SIGINT, libc::SIGTERM].map(|sig| {
                // SAFETY: installs an async-signal-safe sentinel handler and saves the old one
                unsafe {
                    let mut old: libc::sigaction = std::mem::zeroed();
                    let mut act: libc::sigaction = std::mem::zeroed();
                    act.sa_sigaction = sentinel as *const () as libc::sighandler_t;
                    act.sa_flags = libc::SA_RESTART;
                    libc::sigemptyset(&mut act.sa_mask);
                    assert_eq!(libc::sigaction(sig, &act, &mut old), 0);
                    (sig, old)
                }
            }))
        }
    }

    #[cfg(unix)]
    impl Drop for Caller {
        fn drop(&mut self) {
            for (sig, old) in &self.0 {
                // SAFETY: `old` is a disposition returned by `sigaction`
                unsafe {
                    libc::sigaction(*sig, old, std::ptr::null_mut());
                }
            }
            PAUSE.store(false, Ordering::SeqCst);
        }
    }

    #[cfg(unix)]
    fn current_handler(sig: libc::c_int) -> libc::sighandler_t {
        // SAFETY: querying sigaction with a null new action reads the current disposition
        unsafe {
            let mut cur: libc::sigaction = std::mem::zeroed();
            assert_eq!(libc::sigaction(sig, std::ptr::null(), &mut cur), 0);
            cur.sa_sigaction
        }
    }

    /// A search that cannot be saved has nothing to pause on, so a signal that came before it
    /// found out reaches the caller's handler, as every later one does
    #[cfg(unix)]
    #[test]
    fn a_search_that_cannot_be_saved_gives_its_signals_back() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _caller = Caller::listen();
        let sentinel_addr = sentinel as *const () as libc::sighandler_t;
        let dir = std::env::temp_dir().join(format!("warpspec-ck-hand-back-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let args = CheckpointArgs { checkpoint: Some(dir.clone()), ..Default::default() };
        let mut saves = SearchCheckpoints::open(&args, "search").unwrap().unwrap();
        // SAFETY: SIGTERM is handled by `on_signal`, then by `sentinel`
        unsafe { assert_eq!(libc::raise(libc::SIGTERM), 0) };
        assert_eq!(HEARD.load(Ordering::SeqCst), 0);
        let at = SearchTotals { init: 1, generated: 1, distinct: 1, depth: 1, widest: 1 };
        let unsaved = saves.boundary(at, &mut |_| Ok(Err("a draw")));
        assert!(matches!(unsaved, Ok(SearchBoundary::Unsaved("a draw"))));
        assert_eq!(HEARD.load(Ordering::SeqCst), 1);
        assert_eq!(current_handler(libc::SIGINT), sentinel_addr);
        assert_eq!(current_handler(libc::SIGTERM), sentinel_addr);
        assert!(!dir.join(MANIFEST).exists());
        drop(saves);
        let _ = fs::remove_dir_all(&dir);
    }

    /// Dropping the checkpoint signal guard restores the prior SIGINT and SIGTERM handlers and
    /// clears `PAUSE`, including when `Session::open` fails before returning a session
    #[cfg(unix)]
    #[test]
    fn dropping_signal_handlers_restores_prior_dispositions_and_clears_pause() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _caller = Caller::listen();
        let sentinel_addr = sentinel as *const () as libc::sighandler_t;
        let on_signal_addr = on_signal as *const () as libc::sighandler_t;

        let guard = install_handlers();
        assert_eq!(current_handler(libc::SIGINT), on_signal_addr);
        assert_eq!(current_handler(libc::SIGTERM), on_signal_addr);
        assert!(!PAUSE.load(Ordering::SeqCst));
        // SAFETY: SIGTERM is handled by `on_signal`, which only sets `PAUSE` and returns
        unsafe {
            assert_eq!(libc::raise(libc::SIGTERM), 0);
        }
        assert!(PAUSE.load(Ordering::SeqCst));

        drop(guard);
        assert!(!PAUSE.load(Ordering::SeqCst));
        assert_eq!(ASKED.load(Ordering::SeqCst), libc::SIGTERM);
        assert_eq!(current_handler(libc::SIGINT), sentinel_addr);
        assert_eq!(current_handler(libc::SIGTERM), sentinel_addr);

        #[cfg(warpspec_repo_models)]
        {
            type P = crate::generated::trace_diehard::Params;
            let dir = std::env::temp_dir().join(format!("warpspec-ck-sig-err-{}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            let args = CheckpointArgs { recover: Some(dir.clone()), ..Default::default() };
            assert!(Session::open::<P>(&args, true, false).is_err());
            assert!(!PAUSE.load(Ordering::SeqCst));
            assert_eq!(current_handler(libc::SIGINT), sentinel_addr);
            assert_eq!(current_handler(libc::SIGTERM), sentinel_addr);
            let _ = fs::remove_dir_all(&dir);
        }
    }

    #[cfg(warpspec_repo_models)]
    #[test]
    fn boundary_returns_unanswered_without_committing_checkpoint() {
        use std::sync::atomic::AtomicU8;
        type P = crate::generated::trace_diehard::Params;
        static MODE: AtomicU8 = AtomicU8::new(0);
        fn export_sets_unanswered() -> std::result::Result<Vec<u8>, ArenaUnanswered> {
            // simulate an arena recording an unanswered state by the time export completes
            if MODE.load(Ordering::SeqCst) == 3 {
                MODE.store(1, Ordering::SeqCst);
            }
            Ok(vec![1, 2, 3])
        }
        fn noop_install(_: &[u8]) -> Result<(), String> {
            Ok(())
        }
        fn hook_unanswered() -> Option<ArenaUnanswered> {
            match MODE.load(Ordering::SeqCst) {
                1 => Some(ArenaUnanswered::Unsettled("declined op".into())),
                2 => Some(ArenaUnanswered::Internal("invalid handle".into())),
                _ => None,
            }
        }

        let _runtime = crate::rt::test_support::runtime_alone();
        let root = std::env::temp_dir().join(format!("warpspec-ck-unanswered-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let tot = Totals { init: 1, gen_all: 2, gen_in: 2, distinct: 2, depth: 1, widest: 1 };
        let hooks = InternHooks {
            export: export_sets_unanswered,
            install: noop_install,
            unanswered: hook_unanswered,
        };
        for (label, mode, want) in [
            ("pre-save-unsettled", 1u8, Boundary::Unanswered(ArenaUnanswered::Unsettled("declined op".into()))),
            ("pre-save-internal", 2u8, Boundary::Unanswered(ArenaUnanswered::Internal("invalid handle".into()))),
            ("post-export-unsettled", 3u8, Boundary::Unanswered(ArenaUnanswered::Unsettled("declined op".into()))),
        ] {
            MODE.store(mode, Ordering::SeqCst);
            let dir = root.join(label);
            let args = CheckpointArgs { checkpoint: Some(dir.clone()), checkpoint_interval: Some(0), recover: None };
            let mut session = Session::open::<P>(&args, true, false).expect("open session").expect("session");
            session.intern = Some(hooks);
            let got = session
                .boundary(&tot, |stage| {
                    stage.visited(|_| Ok(()))?;
                    stage.lineage(|_| Ok(()))?;
                    stage.frontier(P::words(), |_| Ok(()))?;
                    Ok(())
                })
                .expect("boundary");
            assert_eq!(got, want, "{label}");
            assert!(!dir.join(MANIFEST).exists(), "{label}: manifest must not commit");
            assert!(!dir.join("ckpt-0.tmp").exists(), "{label}: temp dir must be cleaned up");
            assert!(!dir.join("ckpt-0").exists(), "{label}: data dir must not commit");
        }
        let _ = fs::remove_dir_all(&root);
    }
}
