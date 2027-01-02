//! Pause and resume for the CPU searches. `--checkpoint DIR` saves the search at level
//! boundaries, at most every `--checkpoint-interval` seconds and whenever SIGINT or SIGTERM
//! asks the run to pause, and `--recover DIR` continues a saved search to the end
//!
//! A checkpoint is what a level boundary holds: the totals, the visited fingerprint keys, the
//! lineage log for rebuilding traces without retaining earlier levels, and the next level's
//! states packed in the model's own words each (`Spec::words`, without the padding a model the
//! search runs at a wider width has). A model that calls TLC's runtime operators also saves the
//! lines it printed, which the run that finishes the search shows unless the run that saved
//! them did ([`lines_shown`]). TLC's registers are not saved, so no run resumes a model that
//! writes them ([`REGISTERS`]). The run that resumes restores visited keys, lineage, and
//! the current level directly, so a checkpoint does not depend on how the run that saved it
//! kept them, and a generated model's checkpoint resumes whether rustc or Cranelift compiled
//! the model. `DIR/manifest.json` names the one valid checkpoint; its data sits in
//! `DIR/ckpt-<seq>/`, written first under a `.tmp` name, synced and renamed, before a new
//! manifest replaces the old one by a rename. A run killed while it saves leaves the last
//! committed checkpoint whole, and the next save removes what it left. One run at a time holds
//! `DIR/lock`.
//!
//! [`CheckpointManifest`] owns the file's format and its checksum, and its
//! [`CheckpointIdentity`] owns what two runs must share. This module derives every length it
//! can from the manifest's counts, and checks the others before a save replaces the manifest

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, bail, ensure, eyre};
use warpspec_abi::wire::claim::Request;
use warpspec_abi::wire::{
    CheckpointIdentity, CheckpointManifest, CheckpointTotals, KeyWidth, NonEmpty, SavedArena,
    SavedFrontier, SavedLines, SavedVisited, SavedWords, VisitedIndex,
};

<<<<<<< HEAD
use crate::Totals;
use crate::generated::{ArenaUnanswered, InternHooks, ModelCode, Spec, SpecMeta};
use crate::search::SearchClock;
||||||| 3e86a7b80
use crate::Totals;
use crate::generated::{ArenaUnanswered, InternHooks, ModelCode, Spec, SpecMeta};
=======
use crate::generated::{ArenaUnanswered, InternHooks, Spec, SpecMeta};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_store::spill::{as_bytes, as_bytes_mut};

const MANIFEST: &str = CheckpointManifest::FILE;
const LOCK: &str = "lock";
const VISITED: &str = "visited.bin";
const LINEAGE: &str = "lineage.bin";
const FRONTIER: &str = "frontier.bin";
const LINES: &str = "lines.bin";
/// The interned-value arena's snapshot in a data directory, for a model whose states hold
/// handles into it
const ARENA: &str = "arena.bin";
/// A data directory holds this file once the lines it saves were shown
const SHOWN: &str = "shown";
/// Why `--recover` refuses a model that writes TLC's registers
pub(crate) const REGISTERS: &str = "a checkpoint does not save TLC's registers, so a model that calls TLCSet cannot resume from one; rerun it from the start";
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

/// A data file being written
pub(crate) struct Out {
    file: BufWriter<File>,
    words: u64,
    sum: Sum,
    /// For states the search pads: the padded width, the model's own, and how far into the
    /// current padded state the words put so far reach; only the model's own words are saved
    trim: Option<(usize, usize, usize)>,
}

impl Out {
    fn create(dir: &Path, name: &str) -> Result<Self> {
        let path = dir.join(name);
        let file = File::create(&path).map_err(|e| eyre!("checkpoint {}: {e}", path.display()))?;
        Ok(Self { file: BufWriter::with_capacity(1 << 20, file), words: 0, sum: Sum::new(), trim: None })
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

    fn finish(self) -> Result<SavedWords> {
        let file = self.file.into_inner().map_err(|e| e.into_error())?;
        file.sync_all()?;
        Ok(SavedWords { words: self.words, sum: self.sum.0 })
    }
}

/// A checkpoint's data, written into its staging directory
pub(crate) struct Stage<'a> {
    dir: &'a Path,
    identity: &'a CheckpointIdentity,
    /// Distinct states, which the visited set must hold
    distinct: u64,
    visited: Option<SavedVisited>,
    lineage: Option<SavedWords>,
    frontier: Option<SavedFrontier>,
    lines: Option<SavedLines>,
}

/// Everything a checkpoint holds
struct Staged {
    visited: SavedVisited,
    lineage: SavedWords,
    frontier: SavedFrontier,
    lines: Option<SavedLines>,
}

impl Stage<'_> {
    fn write(&self, name: &str, words: Option<u64>, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<SavedWords> {
        let mut out = Out::create(self.dir, name)?;
        f(&mut out)?;
        let saved = out.finish()?;
        if let Some(words) = words {
            ensure!(saved.words == words, "checker error: a checkpoint's {name} of {} words, not {words}", saved.words);
        }
        Ok(saved)
    }

    /// Writes the visited fingerprint keys through `f`
    pub(crate) fn visited(&mut self, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let saved = self.write(VISITED, self.distinct.checked_mul(self.identity.keys().words()), f)?;
        self.visited = Some(SavedVisited::Keys { sum: saved.sum });
        Ok(())
    }

    /// Writes raw compact-set buckets (`buckets` buckets of `cset::WORDS` words) through `f`
    pub(crate) fn visited_buckets(&mut self, buckets: u64, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let buckets = NonZeroU64::new(buckets).ok_or_else(|| eyre!("checker error: a compact set of no buckets"))?;
        let saved = self.write(VISITED, buckets.get().checked_mul(crate::cset::WORDS as u64), f)?;
        self.visited = Some(SavedVisited::Buckets { buckets, sum: saved.sum });
        Ok(())
    }

    /// Writes the lineage log through `f`
    pub(crate) fn lineage(&mut self, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        self.lineage = Some(self.write(LINEAGE, None, f)?);
        Ok(())
    }

    /// Writes the search's lines, which no one has seen yet, as `bytes`
    pub(crate) fn lines(&mut self, bytes: &[u8]) -> Result<()> {
        let words = (bytes.len() as u64).div_ceil(8);
        let saved = self.write(LINES, Some(words), |out| {
            for chunk in bytes.chunks(8) {
                let mut word = [0; 8];
                word[..chunk.len()].copy_from_slice(chunk);
                out.put(&[u64::from_le_bytes(word)])?;
            }
            Ok(())
        })?;
        self.lines = Some(SavedLines { bytes: bytes.len() as u64, sum: saved.sum });
        Ok(())
    }

    /// Writes the next level's states, `w` words each, through `f`
    pub(crate) fn frontier(&mut self, w: usize, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let own = usize::try_from(self.identity.state_words().get())?;
        ensure!(own <= w, "checker error: states of {own} words held in {w}");
        let saved = self.write(FRONTIER, None, |out| {
            out.trim = (own < w).then_some((w, own, 0));
            f(out)?;
            ensure!(out.trim.is_none_or(|(_, _, at)| at == 0), "checker error: a frontier of partial states");
            Ok(())
        })?;
        let states = NonZeroU64::new(saved.words / own as u64).filter(|n| n.get().checked_mul(own as u64) == Some(saved.words));
        let states = states.ok_or_else(|| {
            eyre!("checker error: a frontier of {} words does not hold whole states of {own} words", saved.words)
        })?;
        self.frontier = Some(SavedFrontier { states, sum: saved.sum });
        Ok(())
    }

    /// Everything a checkpoint holds, once each part was written
    fn finish(self) -> Result<Staged> {
        let missing = |part| eyre!("checker error: a checkpoint without its {part}");
        Ok(Staged {
            visited: self.visited.ok_or_else(|| missing("visited set"))?,
            lineage: self.lineage.ok_or_else(|| missing("lineage log"))?,
            frontier: self.frontier.ok_or_else(|| missing("frontier"))?,
            lines: self.lines,
        })
    }
}

/// The checkpoint a directory's manifest names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Committed {
    seq: u64,
    depth: u64,
}

/// The name of the data directory of save `seq`
fn data_name(seq: u64) -> String {
    format!("ckpt-{seq}")
}

/// A committed checkpoint, read back for `--recover`
pub(crate) struct Loaded {
    /// The directory `--recover` named
    from: PathBuf,
    manifest: CheckpointManifest,
}

impl Loaded {
    pub(crate) fn totals(&self) -> &CheckpointTotals {
        &self.manifest.totals
    }

    /// States of the level to expand first
    pub(crate) fn states(&self) -> NonZeroU64 {
        self.manifest.frontier.states
    }

    fn data(&self) -> PathBuf {
        self.from.join(data_name(self.manifest.seq))
    }

    /// Each data file with the length the manifest's counts give it, `None` where no file
    /// is that long
    fn files(&self) -> Vec<(&'static str, Option<u64>, u64)> {
        let CheckpointManifest { identity, totals, visited, lineage, frontier, lines, .. } = &self.manifest;
        let (visited, visited_sum) = match *visited {
            SavedVisited::Keys { sum } => (totals.distinct.checked_mul(identity.keys().words()), sum),
            SavedVisited::Buckets { buckets, sum } => (buckets.get().checked_mul(crate::cset::WORDS as u64), sum),
        };
        let states = frontier.states.get().checked_mul(identity.state_words().get());
        let mut files =
            vec![(VISITED, visited, visited_sum), (LINEAGE, Some(lineage.words), lineage.sum), (FRONTIER, states, frontier.sum)];
        files.extend(lines.map(|lines| (LINES, Some(lines.bytes.div_ceil(8)), lines.sum)));
        files
    }

    /// Compact bucket count when `visited.bin` stores raw compact-set buckets, else None
    pub(crate) fn visited_buckets(&self) -> Option<u64> {
        match self.manifest.visited {
            SavedVisited::Keys { .. } => None,
            SavedVisited::Buckets { buckets, .. } => Some(buckets.get()),
        }
    }

    /// Streams raw compact-set bucket words (`cset::WORDS` words per bucket) to `f`
    pub(crate) fn read_visited_buckets(&self, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        if self.visited_buckets().is_none() {
            bail!("--recover {}: checkpoint visited set is not stored as compact buckets", self.from.display());
        }
        self.read(VISITED, BLOCK / crate::cset::WORDS * crate::cset::WORDS, f)
    }

    /// Streams the saved visited keys, each of the identity's width, to `f`
    pub(crate) fn read_visited(&self, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let Some(nb) = self.visited_buckets() else {
            let stride = self.manifest.identity.keys().words() as usize;
            return self.read(VISITED, BLOCK / stride * stride, f);
        };
        let g = crate::cset::Geo::new(nb);
        let mut j0 = 0u64;
        let mut keys = Vec::new();
        self.read_visited_buckets(|words| {
            keys.clear();
            for w in words.as_chunks::<{ crate::cset::WORDS }>().0 {
                g.keys(j0, w, |k| keys.push(k));
                j0 += 1;
            }
            if !keys.is_empty() {
                f(&keys)?;
            }
            Ok(())
        })
    }

    /// Streams the saved lineage words to `f`
    pub(crate) fn read_lineage(&self, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read(LINEAGE, BLOCK, f)
    }

    /// The lines [`Stage::lines`] wrote, or none where the check that saved them showed them
    pub(crate) fn read_lines(&self) -> Result<Option<Vec<u8>>> {
        if self.data().join(SHOWN).try_exists()? {
            return Ok(None);
        }
        let lines = self.manifest.lines.ok_or_else(|| {
            eyre!("--recover {}: the checkpoint does not say what the search printed", self.from.display())
        })?;
        let mut bytes = Vec::new();
        self.read(LINES, BLOCK, |words| {
            bytes.extend(words.iter().flat_map(|w| w.to_le_bytes()));
            Ok(())
        })?;
        bytes.truncate(usize::try_from(lines.bytes)?);
        Ok(Some(bytes))
    }

    /// Calls `f` with the frontier's packed states, `w` words each with the words past the
    /// model's own zero, in blocks of whole states
    pub(crate) fn read_frontier(&self, w: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let own = usize::try_from(self.manifest.identity.state_words().get())?;
        if own == w {
            return self.read(FRONTIER, BLOCK / w * w, f);
        }
        ensure!(own < w, "checker error: states of {own} words held in {w}");
        let mut wide = Vec::with_capacity(BLOCK / own * w);
        self.read(FRONTIER, BLOCK / own * own, |words| {
            wide.clear();
            for s in words.chunks_exact(own) {
                wide.extend_from_slice(s);
                wide.resize(wide.len() + (w - own), 0);
            }
            f(&wide)
        })
    }

    fn read(&self, file: &'static str, block: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let (name, words, want) = self.files().into_iter().find(|(name, ..)| *name == file).expect("a data file of a checkpoint");
        let path = self.data().join(name);
        let mut r = BufReader::with_capacity(1 << 20, File::open(&path).map_err(|err| eyre!("--recover {}: {err}", path.display()))?);
        let mut sum = Sum::new();
        let mut left = words.ok_or_else(|| eyre!("--recover {}: {MANIFEST} is corrupt: {name} is too long", self.from.display()))?;
        let mut buf = vec![0u64; block.max(1)];
        while left > 0 {
            let n = left.min(buf.len() as u64) as usize;
            r.read_exact(as_bytes_mut(&mut buf[..n])).map_err(|err| eyre!("--recover {}: {err}", path.display()))?;
            sum.add(&buf[..n]);
            f(&buf[..n])?;
            left -= n as u64;
        }

        if sum.0 != want || r.read(&mut [0u8])? != 0 {
            bail!("--recover {}: {} is corrupt: its contents differ from what the checkpoint saved", self.from.display(), path.display());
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
    /// The search's clock, none before it begins
    clock: Option<SearchClock>,
    /// What `dir` holds, saved by this run or resumed from. The next save takes the next number,
    /// so it never touches the data of this one
    committed: Option<Committed>,
    pause_at: Option<u64>,
    saves: u64,
    save_s: f64,
    identity: CheckpointIdentity,
    /// The model's arena, saved with each checkpoint, when its states hold interned handles
    intern: Option<InternHooks>,
    resume: Option<Loaded>,
    /// Whether `--recover` takes what this session saves ([`REGISTERS`])
    resumable: bool,
    /// `--recover`'s directory and depth, for the report
    resumed: Option<(NonEmpty, u64)>,
    prior_s: f64,
    /// `dir/lock`, and `--recover`'s when it is another directory, held for the whole run
    _locks: Vec<File>,
    /// Restores the caller's SIGINT and SIGTERM handlers when the session ends
    _signals: SignalHandlers,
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

/// Set by SIGINT or SIGTERM: pause at the next level boundary
static PAUSE: AtomicBool = AtomicBool::new(false);
/// What a second Ctrl-C prints as it stops the run
#[cfg(any(unix, windows))]
const STOPPED: &str = "\nstopped by a second Ctrl-C before the next checkpoint; the last one is kept\n";

#[cfg(unix)]
extern "C" fn on_signal(sig: libc::c_int) {
    // a second Ctrl-C stops the run at once; SIGTERM may arrive twice from a supervisor
    // signalling the whole process group, so it only ever pauses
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

    if PAUSE.swap(true, Ordering::SeqCst) && kind == CTRL_C_EVENT {
        eprint!("{STOPPED}");
        std::process::exit(130);
    }

    1
}

#[cfg(windows)]
fn install_handlers() -> SignalHandlers {
    PAUSE.store(false, Ordering::SeqCst);
    // SAFETY: the handler only touches an atomic or exits the process
    unsafe { windows_sys::Win32::System::Console::SetConsoleCtrlHandler(Some(on_ctrl), 1) };
    SignalHandlers {}
}

#[cfg(not(any(unix, windows)))]
fn install_handlers() -> SignalHandlers {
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

/// The checkpoint `dir/manifest.json` names, which the run `run` may resume, with its files in
/// place. A file cut short or missing fails here, before the run starts, and a changed one as
/// it is read
fn load(dir: &Path, run: &CheckpointIdentity) -> Result<Loaded> {
    let bad = |why: &dyn std::fmt::Display| eyre!("--recover {}: {why}", dir.display());
    let text = match fs::read(dir.join(MANIFEST)) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(bad(&format!("no checkpoint here ({MANIFEST} is missing); --checkpoint DIR saves one")));
        }
        Err(e) => return Err(bad(&format!("{MANIFEST}: {e}"))),
    };
    let manifest = CheckpointManifest::decode(&text).map_err(|e| bad(&e))?;
    run.resumes(&manifest.identity).map_err(|e| bad(&e))?;
    if let SavedVisited::Buckets { buckets, .. } = manifest.visited
        && (buckets.get() < crate::cset::MIN_NB || manifest.identity.keys() != KeyWidth::Bits64)
    {
        return Err(bad(&format!("{MANIFEST} is corrupt: no compact set has its visited buckets")));
    }

    let loaded = Loaded { from: dir.to_path_buf(), manifest };
    for (name, words, _) in loaded.files() {
        let path = loaded.data().join(name);
        let len = fs::metadata(&path).map_err(|err| bad(&format!("{}: {err}", path.display())))?.len();
        let want = words.and_then(|n| n.checked_mul(8));
        if Some(len) != want {
            let want = want.map_or("more than a file holds".to_owned(), |n| n.to_string());
            return Err(bad(&format!("{} is truncated or corrupt: {len} bytes where the checkpoint saved {want}", path.display())));
        }
    }
    Ok(loaded)
}

impl Session {
    /// The checkpointing of the search `request` asks of `P`, or `None` without `--checkpoint`
    /// or `--recover`; loads the checkpoint `--recover` names and catches SIGINT and SIGTERM.
    /// A request with no checkpoint to keep fails with its [`warpspec_abi::wire::CheckpointRefusal`], before any
    /// file is touched
    pub(crate) fn open<P: Spec>(args: &CheckpointArgs, request: &Request, keys: KeyWidth) -> Result<Option<Self>> {
        Self::open_meta(P::meta(), args, request, keys)
    }

    fn open_meta(meta: &'static SpecMeta, args: &CheckpointArgs, request: &Request, keys: KeyWidth) -> Result<Option<Self>> {
        args.validate()?;
        let Some(dir) = args.checkpoint.clone().or_else(|| args.recover.clone()) else {
            return Ok(None);
        };
        let identity = CheckpointIdentity::of(request, keys)?;
        let intern = meta.intern;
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

        let resume = args.recover.as_deref().map(|d| load(d, &identity)).transpose()?;
        if let Some(l) = &resume {
            restore_arena(l, intern)?;
        }
        if !same {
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
        let saved = resume.as_ref().map(|l| Committed { seq: l.manifest.seq, depth: l.totals().depth });
        Ok(Some(Self {
            dir,
            report_dir,
            interval: Duration::from_secs(args.checkpoint_interval.unwrap_or(DEFAULT_INTERVAL)),
            last: now,
<<<<<<< HEAD
            clock: None,
            committed,
||||||| 3e86a7b80
            started: now,
            committed,
=======
            started: now,
            committed: saved.filter(|_| same),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            pause_at,
            saves: 0,
            save_s: 0.0,
            identity,
            intern,
            resumed: recovered_from.zip(saved.map(|c| c.depth)),
            prior_s: resume.as_ref().map_or(0.0, |l| l.manifest.milliseconds as f64 / 1000.0),
            resume,
            resumable: true,
            _locks: locks,
            _signals: signals,
        }))
    }

    /// The checkpoint to resume from, once, for the search `clock` times, which
    /// the saves and the report read
    pub(crate) fn take_resume(&mut self, clock: SearchClock) -> Option<Loaded> {
        self.clock = Some(clock);
        self.resume.take()
    }

    /// Whether a signal or the testing hook asks the run to pause at `depth`
    fn is_asked_to_pause(&self, depth: u64) -> bool {
        PAUSE.load(Ordering::SeqCst) || self.pause_at.is_some_and(|d| depth >= d)
    }

    /// At the boundary before the level at `tot.depth` expands: saves when the run is asked to
    /// pause or the interval has passed since the last save, unless `dir` holds this boundary
    /// already, writing the visited set and the frontier through `write`
    pub(crate) fn boundary(&mut self, tot: &CheckpointTotals, write: impl FnOnce(&mut Stage) -> Result<()>) -> Result<Boundary> {
        let mut write = Some(write);
        self.boundary_dyn(tot, &mut |stage| write.take().expect("checkpoint write runs once")(stage))
    }

    fn boundary_dyn(&mut self, tot: &CheckpointTotals, write: &mut dyn FnMut(&mut Stage) -> Result<()>) -> Result<Boundary> {
        if self.committed.is_none_or(|c| c.depth != tot.depth) {
            if !self.is_asked_to_pause(tot.depth) && self.last.elapsed() < self.interval {
                return Ok(Boundary::Continue);
            }
            if let Some(why) = self.save(tot, write)? {
                return Ok(Boundary::Unanswered(why));
            }
        }
        // a signal that came during the save pauses here too, on the checkpoint just written
        Ok(if self.is_asked_to_pause(tot.depth) { Boundary::Pause } else { Boundary::Continue })
    }

    fn save(&mut self, tot: &CheckpointTotals, write: &mut dyn FnMut(&mut Stage) -> Result<()>) -> Result<Option<ArenaUnanswered>> {
        if let Some(why) = self.intern.and_then(|h| (h.unanswered)()) {
            return Ok(Some(why));
        }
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
        let mut st = Stage { dir: &tmp, identity: &self.identity, distinct: tot.distinct, visited: None, lineage: None, frontier: None, lines: None };
        write(&mut st)?;
        let Staged { visited, lineage, frontier, lines } = st.finish()?;
        // the saved states name values by handle, so the arena goes with them; at a level
        // boundary no thread interns
        let arena = match self.intern {
            Some(h) => {
                let bytes = match h.checkpoint() {
                    Ok(bytes) => bytes,
                    Err(why) => {
                        let _ = fs::remove_dir_all(&tmp);
                        return Ok(Some(why));
                    }
                };
                let mut f = File::create(tmp.join(ARENA)).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
                f.write_all(&bytes)?;
                f.sync_all()?;
                Some(SavedArena { bytes: bytes.len() as u64, sum: fnv(&bytes) })
            }
            None => None,
        };
        sync_dir(&tmp)?;
        rename(&tmp, &data, &self.dir)?;
        let manifest = CheckpointManifest {
            seq,
            identity: self.identity.clone(),
<<<<<<< HEAD
            totals: CheckpointTotals { init: Some(tot.init), generated_all: tot.gen_all, generated_in_model: tot.gen_in, distinct: tot.distinct, depth: tot.depth, widest_level: tot.widest },
            visited: vec![vis],
            frontier: fr, intern: arena,
            milliseconds: ((self.prior_s + self.clock.map_or(Duration::ZERO, |clock| clock.elapsed()).as_secs_f64()) * 1000.0).round() as u64,
        })?;
        manifest["checksum"] = json!(format!("{:016x}", fnv(canonical(&manifest).as_bytes())));
||||||| 3e86a7b80
            totals: CheckpointTotals { init: Some(tot.init), generated_all: tot.gen_all, generated_in_model: tot.gen_in, distinct: tot.distinct, depth: tot.depth, widest_level: tot.widest },
            visited: vec![vis],
            frontier: fr, intern: arena,
            milliseconds: ((self.prior_s + self.started.elapsed().as_secs_f64()) * 1000.0).round() as u64,
        })?;
        manifest["checksum"] = json!(format!("{:016x}", fnv(canonical(&manifest).as_bytes())));
=======
            totals: *tot,
            visited,
            lineage,
            frontier,
            lines,
            milliseconds: ((self.prior_s + self.started.elapsed().as_secs_f64()) * 1000.0).round() as u64,
            intern: arena,
        };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let next = self.dir.join(format!("{MANIFEST}.tmp"));
        {
            let mut f = File::create(&next)?;
            f.write_all(&manifest.encode()?)?;
            f.sync_all()?;
        }

        rename(&next, &self.dir.join(MANIFEST), &self.dir)?;
        // the new manifest is on disk, so the data the last one named is stale; nothing else
        // here is removed, as a save knows only the names it wrote
        if let Some(old) = self.committed.replace(Committed { seq, depth: tot.depth }) {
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

<<<<<<< HEAD
    /// The checkpointing report of a search that took `elapsed` and ended with its visited set
    /// in `index`
    pub(crate) fn summary(&self, index: VisitedIndex, elapsed: Duration) -> warpspec_abi::wire::CheckpointReport {
||||||| 3e86a7b80
    /// The checkpointing report of a search that ended with its visited set in `index`
    pub(crate) fn summary(&self, index: VisitedIndex) -> warpspec_abi::wire::CheckpointReport {
=======
    /// Records that the search writes registers, which no checkpoint holds ([`REGISTERS`])
    pub(crate) fn loses_registers(&mut self) {
        self.resumable = false;
    }

    /// The checkpointing report of a search that ended with its visited set in `index`
    pub(crate) fn summary(&self, index: VisitedIndex) -> warpspec_abi::wire::CheckpointReport {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        warpspec_abi::wire::CheckpointReport {
            dir: self.report_dir.clone(), saves: Some(self.saves), save_s: Some(self.save_s),
            depth: self.committed.map(|c| c.depth), resumable: self.resumable, mode: Some(mode(index).into()),
            recovered_from: self.resumed.as_ref().map(|(d, _)| d.clone()),
            recovered_depth: self.resumed.as_ref().map(|(_, d)| *d),
            seconds_total: Some(self.prior_s + elapsed.as_secs_f64()),
        }
    }
}

/// Records that the lines of the run `saved` reports were shown, so a run that recovers the
/// checkpoint it wrote, or the one it recovered, prints only what follows
pub fn lines_shown(saved: &warpspec_abi::wire::CheckpointReport) -> Result<()> {
    let written = saved.depth.map(|depth| (&saved.dir, depth));
    let recovered = saved.recovered_from.as_ref().zip(saved.recovered_depth);
    for (dir, depth) in written.into_iter().chain(recovered) {
        let dir = Path::new(dir.as_str());
        let manifest = CheckpointManifest::decode(&fs::read(dir.join(MANIFEST))?)?;
        if manifest.totals.depth == depth && manifest.lines.is_some() {
            let data = dir.join(data_name(manifest.seq));
            File::create(data.join(SHOWN))?.sync_all()?;
            sync_dir(&data)?;
        }
    }
    Ok(())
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
    match (intern, l.manifest.intern) {
        (None, None) => Ok(()),
        (Some(h), Some(SavedArena { bytes: len, sum })) => {
            let path = l.data().join(ARENA);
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


#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use super::*;
    use warpspec_abi::wire::CheckpointRefusal;
    use crate::generated::{ClaimSearch, WithModel};
    use crate::generated::trace_diehard::Params as Diehard;
    use crate::search::test_support;
    use crate::{HostExit, Storage, StorageTable};
    use std::collections::BTreeMap;
    use warpspec_abi::wire::claim::{ArtifactId, Encoding, Search};

    /// An empty directory of this test's own
    fn fresh(name: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!("warpspec-ck-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        root
    }

    fn request<P: Spec>() -> Request {
        let artifact = ArtifactId::from_hex(&"a5".repeat(32)).expect("digest");
        Request { encoding: Encoding::Packed { artifact }, liveness: false, ..test_support::request::<P>(Search::Bfs) }
    }

    fn saving(dir: &Path) -> CheckpointArgs {
        CheckpointArgs { checkpoint: Some(dir.to_path_buf()), checkpoint_interval: Some(0), recover: None }
    }

    fn recovering(dir: &Path) -> CheckpointArgs {
        CheckpointArgs { recover: Some(dir.to_path_buf()), ..Default::default() }
    }

    fn run<P: Spec>(request: &Request, storage: Storage) -> Result<HostExit> {
        ClaimSearch { model: P::meta().name, request, storage: &storage.resolve()? }.run::<P>()
    }

    /// Every file under `dir` with its bytes
    fn contents(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
        let mut files = BTreeMap::new();
        for entry in fs::read_dir(dir).expect("directory") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                files.extend(contents(&path));
            } else {
                files.insert(path.clone(), fs::read(&path).expect("file"));
            }
        }
        files
    }

    /// A claim search's report names the index it ended with, not the one it began with, and a
    /// checkpoint saved under one index resumes under another
    #[test]
    fn claim_reports_name_the_index_the_search_ended_with() {
        use crate::Memory;

        let _runtime = crate::rt::test_support::runtime_alone();
        let request = Request { deadlock: false, ..request::<Diehard>() };
        let root = fresh("index");
        let spill = |ram| Memory::Spill { dir: root.join("runs"), ram: Some(ram) };
        let compact = StorageTable::Compact(crate::cset::MIN_NB.try_into().expect("bucket count"));
        let run = |checkpoint: CheckpointArgs, table, memory| {
            let exit = run::<Diehard>(&request, Storage { checkpoint, table, memory, ..Default::default() }).expect("search");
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
            let saved = run(saving(&dir), table, memory);
            assert_eq!(saved.mode.as_deref(), Some(mode), "{name}");
            assert!(saved.saves.is_some_and(|n| n > 1), "{name}: {saved:?}");

            let (resume_table, want_mode) =
                if table == StorageTable::Wide { (StorageTable::Wide, "plain") } else { (compact, "compact") };
            if table == StorageTable::Wide {
                let wrong = Storage { checkpoint: recovering(&dir), table: compact, ..Default::default() };
                let err = super::tests::run::<Diehard>(&request, wrong).expect_err("64-bit resume of 128-bit checkpoint must fail");
                assert!(err.to_string().contains("resume with --fp128"), "{err}");
            }
            let resumed = run(recovering(&dir), resume_table, Memory::Automatic);
            assert_eq!(resumed.mode.as_deref(), Some(want_mode), "{name}");
            assert_eq!(resumed.recovered_depth, saved.depth, "{name}");
        }

        let _ = fs::remove_dir_all(&root);
    }

    /// A blank path, and a search whose progress no checkpoint records, fail before any file
    /// is made
    #[test]
    fn unsupported_requests_fail_before_locking() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let bfs = request::<Diehard>();
        let open = |args: &CheckpointArgs, request: &Request| {
            Session::open::<Diehard>(args, request, KeyWidth::Bits64).err().expect("refused")
        };
        for args in [saving(Path::new("")), recovering(Path::new("   "))] {
            assert_eq!(open(&args, &bfs).to_string(), "checkpoint directory cannot be blank");
        }

        let dir = fresh("unsupported");
        for (request, why) in [
            (Request { seen_states: true, ..bfs.clone() }, CheckpointRefusal::SeenStates),
            (Request { liveness: true, ..bfs.clone() }, CheckpointRefusal::Temporal),
            (Request { search: Search::Continue, ..bfs.clone() }, CheckpointRefusal::Search),
            (Request { encoding: Encoding::Scalar, ..bfs }, CheckpointRefusal::Search),
        ] {
            assert_eq!(open(&saving(&dir), &request).downcast::<CheckpointRefusal>().expect("refusal"), why);
            assert!(!dir.exists(), "{why}");
        }
    }

    /// A manifest with a field changed, missing, unknown or repeated is refused, and the run
    /// that refuses it leaves every saved file as it was
    #[test]
    fn a_manifest_that_is_not_exactly_this_formats_is_refused_untouched() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let request = request::<Diehard>();
        let dir = fresh("strict");
        run::<Diehard>(&request, Storage { checkpoint: saving(&dir), ..Default::default() }).expect("search");
        let manifest = dir.join(MANIFEST);
        let keep = fs::read_to_string(&manifest).expect("manifest");
        let line = |name: &str| {
            let quoted = format!("\"{name}\": ");
            let mut lines = keep.lines().skip_while(|l| !l.trim_start().starts_with(&quoted));
            let mut field = lines.next().unwrap_or_else(|| panic!("{name}")).to_owned() + "\n";
            while field.ends_with("[\n") || (field.contains("[\n") && !field.contains(']')) {
                field += lines.next().expect("a list's end");
                field.push('\n');
            }
            field
        };
        // a line cut from the end of an object leaves a comma before the brace
        let closed = |text: String| {
            let mut lines: Vec<&str> = text.lines().collect();
            for i in 1..lines.len() {
                if lines[i].trim_start().starts_with('}') {
                    lines[i - 1] = lines[i - 1].trim_end_matches(',');
                }
            }
            lines.join("\n")
        };
        let mut edits = vec![
            (keep.replacen("\"identity\": {", "\"identity\": { \"extra\": 1,", 1), "unknown field `extra`"),
            (keep.replacen("\"totals\": {", "\"totals\": { \"extra\": 1,", 1), "unknown field `extra`"),
            (keep.replacen("\"deadlock\": true", "\"deadlock\": false", 1), "do not match its checksum"),
            (keep.replacen("\"version\": 3", "\"version\": 2", 1), "an older WarpSpec release saved this checkpoint (format version 2, this release reads 3)"),
        ];
        for name in ["artifact", "model", "state_words", "deadlock", "fingerprint_bits", "byte_order", "init", "generated_all"] {
            let line = line(name);
            edits.push((closed(keep.replacen(&line, "", 1)), "missing field"));
            let again = format!("{},\n{line}", line.trim_end().trim_end_matches(','));
            edits.push((keep.replacen(&line, &again, 1), "duplicate field"));
        }
        for (text, want) in edits {
            assert_ne!(text, keep, "{want}");
            fs::write(&manifest, &text).expect("edit");
            let before = contents(&dir);
            let args = CheckpointArgs { checkpoint_interval: Some(0), ..recovering(&dir) };
            let err = run::<Diehard>(&request, Storage { checkpoint: args, ..Default::default() }).expect_err(want);
            assert!(err.to_string().contains(want), "wanted {want:?} in {err}");
            assert_eq!(contents(&dir), before, "{want}");
        }
        fs::write(&manifest, &keep).expect("restore");
        run::<Diehard>(&request, Storage { checkpoint: recovering(&dir), ..Default::default() }).expect("resume");
        let _ = fs::remove_dir_all(&dir);
    }

<<<<<<< HEAD
        write_manifest(&id);
        let mut sess = Session::open::<P>(&args, true, false).expect("open checkpoint").expect("active");
        let loaded = sess.take_resume(SearchClock::start::<P>()).expect("resume");
        assert_eq!((loaded.tot.init, loaded.tot.distinct, loaded.tot.depth), (1, 1, 1));
        drop(sess);
||||||| 3e86a7b80
        write_manifest(&id);
        let mut sess = Session::open::<P>(&args, true, false).expect("open checkpoint").expect("active");
        let loaded = sess.take_resume().expect("resume");
        assert_eq!((loaded.tot.init, loaded.tot.distinct, loaded.tot.depth), (1, 1, 1));
        drop(sess);
=======
    const TOTALS: CheckpointTotals =
        CheckpointTotals { init: 1, generated_all: 2, generated_in_model: 2, distinct: 2, depth: 1, widest_level: 1 };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

    /// Writes what [`TOTALS`] counts, with `keys` words of visited keys
    fn write_parts(stage: &mut Stage, keys: usize) -> Result<()> {
        stage.visited(|out| out.put(&vec![7; keys]))?;
        stage.lineage(|out| out.put(&[1]))?;
        stage.frontier(Diehard::words(), |out| out.put(&vec![0; Diehard::words()]))
    }

    /// A save whose data does not match its totals fails with the last checkpoint in place
    #[test]
    fn a_save_of_the_wrong_length_keeps_the_last_checkpoint() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let dir = fresh("length");
        let mut session = Session::open::<Diehard>(&saving(&dir), &request::<Diehard>(), KeyWidth::Bits64)
            .expect("open session")
            .expect("session");
        assert_eq!(session.boundary(&TOTALS, |stage| write_parts(stage, 2)).expect("first save"), Boundary::Continue);
        let committed = fs::read(dir.join(MANIFEST)).expect("manifest");

        let next = CheckpointTotals { depth: 2, ..TOTALS };
        let err = session.boundary(&next, |stage| write_parts(stage, 3)).expect_err("three keys of two states");
        assert!(err.to_string().contains("visited.bin of 3 words, not 2"), "{err}");
        let err = session.boundary(&next, |stage| stage.visited(|out| out.put(&[7, 7]))).expect_err("no lineage");
        assert!(err.to_string().contains("without its lineage log"), "{err}");
        assert_eq!(fs::read(dir.join(MANIFEST)).expect("manifest"), committed);
        drop(session);
        let _ = fs::remove_dir_all(&dir);
    }

    /// Dropping the checkpoint signal guard restores the prior SIGINT and SIGTERM handlers and
    /// clears `PAUSE`, including when `Session::open` fails before returning a session
    #[cfg(unix)]
    #[test]
    fn dropping_signal_handlers_restores_prior_dispositions_and_clears_pause() {
        extern "C" fn sentinel(_: libc::c_int) {}

        struct Restore([(libc::c_int, libc::sigaction); 2]);
        impl Drop for Restore {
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

        let current_handler = |sig: libc::c_int| -> libc::sighandler_t {
            // SAFETY: querying sigaction with a null new action reads the current disposition
            unsafe {
                let mut cur: libc::sigaction = std::mem::zeroed();
                assert_eq!(libc::sigaction(sig, std::ptr::null(), &mut cur), 0);
                cur.sa_sigaction
            }
        };

        let _runtime = crate::rt::test_support::runtime_alone();
        let sentinel_addr = sentinel as *const () as libc::sighandler_t;
        let on_signal_addr = on_signal as *const () as libc::sighandler_t;
        let saved = [libc::SIGINT, libc::SIGTERM].map(|sig| {
            // SAFETY: installs an empty async-signal-safe sentinel handler and saves the old one
            unsafe {
                let mut old: libc::sigaction = std::mem::zeroed();
                let mut act: libc::sigaction = std::mem::zeroed();
                act.sa_sigaction = sentinel_addr;
                act.sa_flags = libc::SA_RESTART;
                libc::sigemptyset(&mut act.sa_mask);
                assert_eq!(libc::sigaction(sig, &act, &mut old), 0);
                (sig, old)
            }
        });
        let _restore = Restore(saved);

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
        assert_eq!(current_handler(libc::SIGINT), sentinel_addr);
        assert_eq!(current_handler(libc::SIGTERM), sentinel_addr);

        {
            let dir = fresh("sig-err");
            let opened = Session::open::<Diehard>(&recovering(&dir), &request::<Diehard>(), KeyWidth::Bits64);
            assert!(opened.is_err());
            assert!(!PAUSE.load(Ordering::SeqCst));
            assert_eq!(current_handler(libc::SIGINT), sentinel_addr);
            assert_eq!(current_handler(libc::SIGTERM), sentinel_addr);
            let _ = fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn boundary_returns_unanswered_without_committing_checkpoint() {
        use std::sync::atomic::AtomicU8;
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
        let root = fresh("unanswered");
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
            let mut session = Session::open::<Diehard>(&saving(&dir), &request::<Diehard>(), KeyWidth::Bits64)
                .expect("open session")
                .expect("session");
            session.intern = Some(hooks);
            let got = session.boundary(&TOTALS, |stage| write_parts(stage, 2)).expect("boundary");
            assert_eq!(got, want, "{label}");
            assert!(!dir.join(MANIFEST).exists(), "{label}: manifest must not commit");
            assert!(!dir.join("ckpt-0.tmp").exists(), "{label}: temp dir must be cleaned up");
            assert!(!dir.join("ckpt-0").exists(), "{label}: data dir must not commit");
        }
        let _ = fs::remove_dir_all(&root);
    }
}
