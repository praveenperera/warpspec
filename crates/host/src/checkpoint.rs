//! Pause and resume for the CPU searches. `--checkpoint DIR` saves the search at level
//! boundaries, at most every `--checkpoint-interval` seconds and whenever SIGINT or SIGTERM
//! asks the run to pause, and `--recover DIR` continues a saved search to the end
//!
//! A checkpoint is what a level boundary holds: the totals, the visited set as fingerprints
//! and the next level's states, packed in the model's own words each (`Spec::words`, without
//! the padding a model the drivers run at a wider width has). The fingerprints do not depend
//! on how the run kept them, so a checkpoint of the plain table, of the compact set or of the
//! spill tier's runs resumes under any of the three, and a generated model's checkpoint
//! resumes whether rustc or Cranelift compiled the model. `DIR/manifest.json` names the one valid
//! checkpoint; its data sits in `DIR/ckpt-<seq>/`, written first under a `.tmp` name, synced
//! and renamed, before a new manifest replaces the old one by a rename. A run killed while it
//! saves leaves the last committed checkpoint whole, and the next save removes what it left.
//! One run at a time holds `DIR/lock`. The manifest carries its own checksum and the model's
//! identity (a hash of its generated code, which covers the spec, the cfg and every generator
//! flag, and its layout), and `--recover` refuses a checkpoint of another model. The compact
//! set is saved bucket for bucket, so it comes back exactly as it was when the bucket count is
//! the same, and decodes to fingerprints for any other set. Counterexample traces need nothing
//! saved: as in every run, the trace search explores the model again from Init (`trace.rs`)

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};
use warpspec_abi::wire::VisitedIndex;

use crate::Totals;
use crate::cset;
use crate::generated::{CSet, FpKey, FpTable, InternHooks, ModelCode, Spec, par_over};
use crate::spill::{as_bytes, as_bytes_mut, decode};

const MANIFEST: &str = "manifest.json";
const LOCK: &str = "lock";
const FORMAT: &str = "warpspec-checkpoint";
const VERSION: u64 = 1;
/// The format version of a checkpoint whose visited set holds 128-bit keys
/// ([`Kind::WideKeys`]): a runner that reads only version 1 refuses it rather than take each
/// key's two words for two 64-bit fingerprints
const WIDE_VERSION: u64 = 2;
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

/// How the run keeps its visited set, recorded for the report; any of them resumes any other
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Plain,
    Compact,
    Spill,
}

impl Mode {
    fn of(index: VisitedIndex) -> Self {
        match index {
            VisitedIndex::Bitmap | VisitedIndex::Narrow | VisitedIndex::Wide => Mode::Plain,
            VisitedIndex::Compact => Mode::Compact,
            VisitedIndex::Spill { .. } => Mode::Spill,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Mode::Plain => "plain",
            Mode::Compact => "compact",
            Mode::Spill => "spill",
        }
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
/// `deadlock` is whether the run checks deadlock, which `--no-deadlock` turns off. Nothing in
/// it depends on how the model was compiled (its name in the runner, or the width the drivers
/// pad its states to), so a generated model's checkpoint resumes under any CPU backend
fn identity<P: Spec>(deadlock: bool) -> Value {
    let mut id = json!({
        "source_hash": format!("{:016x}", match P::meta().code {
            ModelCode::Generated(src) => source_hash(src),
            // a library's bytes, whatever built them, are the model it runs
            ModelCode::Library(hash) => hash,
        }),
        "state_words": P::words(),
        "invariants": P::meta().invariant_names,
        "check_deadlock": deadlock,
        "init_generated": P::meta().init_generated,
        "little_endian": cfg!(target_endian = "little"),
    });
    if P::meta().symmetry {
        id["symmetry_frontier_order"] = json!("bfs-1-worker");
    }
    // a 64-bit run writes nothing new, so a checkpoint saved before `--fp128` still resumes
    if P::Fp::BITS != 64 {
        id[FINGERPRINT_BITS] = json!(P::Fp::BITS);
    }
    id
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

/// How a segment of the visited set holds its fingerprints
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// Distinct fingerprints in no order
    Keys,
    /// Distinct 128-bit fingerprints in no order, two words a key, low word first
    WideKeys,
    /// Distinct fingerprints in ascending order, as a spill run holds them
    Sorted,
    /// The words of a compact set of this many buckets, which `cset::Geo::keys` decodes
    Buckets(u64),
}

impl Kind {
    /// Words one key of such a segment takes once read
    pub(crate) fn key_words(self) -> usize {
        match self {
            Kind::WideKeys => 2,
            Kind::Keys | Kind::Sorted | Kind::Buckets(_) => 1,
        }
    }
}

/// One file of the visited set
#[derive(Clone, Debug)]
pub(crate) struct Segment {
    entry: Entry,
    pub(crate) kind: Kind,
}

impl Segment {
    /// Words the file holds: one a key, or `cset::WORDS` a bucket
    pub(crate) fn words(&self) -> u64 {
        self.entry.words
    }

    fn to_json(&self) -> Value {
        let mut v = self.entry.to_json();
        match self.kind {
            Kind::Keys => v["kind"] = json!("keys"),
            Kind::WideKeys => v["kind"] = json!("keys128"),
            Kind::Sorted => v["kind"] = json!("sorted"),
            Kind::Buckets(nb) => {
                v["kind"] = json!("buckets");
                v["buckets"] = json!(nb);
            }
        }

        v
    }

    fn parse(v: &Value) -> Option<Self> {
        let entry = Entry::parse(v)?;
        let kind = match v.get("kind")?.as_str()? {
            "keys" => Kind::Keys,
            "keys128" if entry.words % 2 == 0 => Kind::WideKeys,
            "sorted" => Kind::Sorted,
            "buckets" => {
                let nb = v.get("buckets")?.as_u64()?;
                if !(cset::MIN_NB..=1 << 32).contains(&nb) || entry.words != nb * cset::WORDS as u64 {
                    return None;
                }

                Kind::Buckets(nb)
            }
            _ => return None,
        };
        Some(Self { entry, kind })
    }
}

/// A checkpoint's data, written into its staging directory
pub(crate) struct Stage {
    dir: PathBuf,
    visited: Vec<Segment>,
    frontier: Option<(Entry, u64)>,
    history: Option<Entry>,
    /// The model's own words per state, which the frontier saves of each state
    words: usize,
}

impl Stage {
    /// Keep discovery order and every occurrence needed for a later counterexample
    pub(crate) fn history(&mut self, history: &warpspec_abi::wire::claim::History) -> Result<()> {
        let mut file = Out::create(&self.dir, "history.bin".into())?;
        let mut data = serde_json::to_vec(history)?;
        data.resize(data.len().next_multiple_of(8), b' ');
        for word in data.as_chunks::<8>().0 {
            file.put(&[u64::from_le_bytes(*word)])?;
        }
        self.history = Some(file.finish()?);
        Ok(())
    }

    /// Writes one segment of the visited set through `f`
    pub(crate) fn visited(&mut self, kind: Kind, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let mut out = Out::create(&self.dir, format!("visited-{}.bin", self.visited.len()))?;
        f(&mut out)?;
        self.visited.push(Segment { entry: out.finish()?, kind });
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
}

/// A committed checkpoint, read back for `--recover`
pub(crate) struct Loaded {
    /// The directory `--recover` named
    from: PathBuf,
    /// The committed data directory's name in `from`
    name: String,
    data: PathBuf,
    seq: u64,
    pub(crate) tot: Totals,
    visited: Vec<Segment>,
    frontier: Entry,
    history: Option<Entry>,
    pub(crate) states: u64,
    /// The model's own words per state, which the frontier holds of each
    words: usize,
    seconds: f64,
    /// The arena snapshot's length and FNV-1a, for a model whose states hold interned handles
    arena: Option<(u64, u64)>,
}

impl Loaded {
    /// Read the committed search prefix only after installing the arena
    pub(crate) fn history(&self) -> Result<warpspec_abi::wire::claim::History> {
        let mut bytes = Vec::new();
        let entry = self.history.as_ref().ok_or_else(|| eyre!("missing checkpoint history"))?;
        self.read_entry(entry, |words| {
            bytes.extend(words.iter().flat_map(|w| w.to_le_bytes()));
            Ok(())
        })?;
        Ok(serde_json::from_slice(&bytes)?)
    }

    pub(crate) fn segments(&self) -> &[Segment] {
        &self.visited
    }

    /// Calls `f` with the words of `seg` in blocks of whole buckets, then checks they are what
    /// was saved
    pub(crate) fn read(&self, seg: &Segment, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read_entry(&seg.entry, f)
    }

    /// Calls `f` with the 64-bit fingerprints of `seg` in blocks, decoding a compact set's
    /// buckets; a segment of 128-bit keys is refused, as no 64-bit set can hold them
    pub(crate) fn read_keys(&self, seg: &Segment, threads: usize, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        if seg.kind.key_words() != 1 {
            bail!("--recover {}: the checkpoint's visited set holds 128-bit fingerprints, which this run's set does not; resume with --fp128", self.from.display());
        }
        self.read_keys_of(seg, threads, f)
    }

    /// Calls `f` with the keys of `seg` in blocks of whole keys, `seg.kind.key_words()` words
    /// each, decoding a compact set's buckets
    fn read_keys_of(&self, seg: &Segment, threads: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let words = seg.kind.key_words();
        let Kind::Buckets(nb) = seg.kind else { return self.read_entry_in(&seg.entry, BLOCK / words * words, f) };
        let g = cset::Geo::new(nb);
        let mut j0 = 0;
        self.read(seg, |words| {
            let n = (words.len() / cset::WORDS) as u64;
            let keys = decode(&g, j0, n, |b| std::array::from_fn(|k| words[(b - j0) as usize * cset::WORDS + k]), threads);
            j0 += n;
            f(&keys)
        })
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

    fn read_entry(&self, e: &Entry, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read_entry_in(e, BLOCK, f)
    }

    fn read_entry_in(&self, e: &Entry, block: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let path = self.data.join(&e.name);
        let mut r = BufReader::with_capacity(1 << 20, File::open(&path).map_err(|err| eyre!("--recover {}: {err}", path.display()))?);
        let mut sum = Sum::new();
        let mut left = e.words;
        let mut buf = vec![0u64; block.max(1)];
        while left > 0 {
            let n = left.min(buf.len() as u64) as usize;
            r.read_exact(as_bytes_mut(&mut buf[..n])).map_err(|err| eyre!("--recover {}: {err}", path.display()))?;
            sum.add(&buf[..n]);
            f(&buf[..n])?;
            left -= n as u64;
        }

        if sum.0 != e.sum || r.read(&mut [0u8])? != 0 {
            bail!("--recover {}: {} is corrupt: its contents differ from what the checkpoint saved", self.from.display(), path.display());
        }

        Ok(())
    }
}

/// What a level boundary does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    Go,
    Save,
    Pause,
}

/// A run's checkpointing: where it saves, when, and the checkpoint it resumed from
pub(crate) struct Session {
    dir: PathBuf,
    report_dir: NonEmpty,
    interval: Duration,
    last: Instant,
    started: Instant,
    seq: u64,
    /// The depth of the checkpoint `dir` holds when this run saved it or resumed from it
    saved_depth: Option<u64>,
    pause_at: Option<u64>,
    saves: u64,
    save_s: f64,
    /// How the run keeps its visited set; None for a claim search, whose saved history is the
    /// same under any index and whose index can still move to disk ([`Session::claim_summary`])
    mode: Option<Mode>,
    identity: Value,
    /// The model's own words per state
    words: usize,
    /// The model's arena, saved with each checkpoint, when its states hold interned handles
    intern: Option<InternHooks>,
    resume: Option<Loaded>,
    /// `--recover`'s directory and depth, for the report
    resumed: Option<(NonEmpty, u64)>,
    prior_s: f64,
    /// The data directory `dir/manifest.json` names, which no save may touch
    committed: Option<String>,
    /// `dir/lock`, and `--recover`'s when it is another directory, held for the whole run
    _locks: Vec<File>,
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
fn install_handlers() {
    PAUSE.store(false, Ordering::SeqCst);
    for sig in [libc::SIGINT, libc::SIGTERM] {
        // SAFETY: the handler only touches an atomic and calls write/_exit, all async-signal-safe
        unsafe {
            let mut act: libc::sigaction = std::mem::zeroed();
            act.sa_sigaction = on_signal as *const () as libc::sighandler_t;
            act.sa_flags = libc::SA_RESTART;
            libc::sigemptyset(&mut act.sa_mask);
            libc::sigaction(sig, &act, std::ptr::null_mut());
        }
    }
    // unblock signals the parent held across exec so a startup pause delivers to on_signal now
    // SAFETY: sigemptyset, sigaddset and sigprocmask only touch the stack-local sigset_t
    unsafe {
        let mut set: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        libc::sigaddset(&mut set, libc::SIGINT);
        libc::sigaddset(&mut set, libc::SIGTERM);
        libc::sigprocmask(libc::SIG_UNBLOCK, &set, std::ptr::null_mut());
    }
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
fn install_handlers() {
    PAUSE.store(false, Ordering::SeqCst);
    // SAFETY: the handler only touches an atomic or exits the process
    unsafe { windows_sys::Win32::System::Console::SetConsoleCtrlHandler(Some(on_ctrl), 1) };
}

#[cfg(not(any(unix, windows)))]
fn install_handlers() {}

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

/// Whether `name` is one the checkpoint's saves write: `ckpt-<seq>` or `ckpt-<seq>.tmp`
fn ours(name: &str) -> bool {
    let seq = name.strip_prefix("ckpt-").map(|s| s.strip_suffix(".tmp").unwrap_or(s));
    seq.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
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

/// The checkpoint `dir/manifest.json` names, checked against the model `id` and its files.
/// Returns whether `totals.init` was absent (a checkpoint written before `init` was recorded),
/// so `Session::open` can recover it from the loaded model once its arena is restored
fn load(dir: &Path, id: &Value) -> Result<(Loaded, bool)> {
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
        Some(VERSION | WIDE_VERSION) => {}
        v => return Err(bad(&format!("checkpoint format version {} is not this build's {VERSION}", v.map_or("?".to_string(), |v| v.to_string())))),
    }

    let mut body = m.clone();
    let sum = body.as_object_mut().and_then(|o| o.remove("checksum"));
    if sum.as_ref().and_then(Value::as_str) != Some(format!("{:016x}", fnv(canonical(&body).as_bytes())).as_str()) {
        return Err(bad(&format!("{MANIFEST} is corrupt: its contents do not match its checksum")));
    }

    let saved = m.get("identity").ok_or_else(|| bad(&format!("{MANIFEST} has no model identity")))?;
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
        // the model's own identity first: the deadlock check differs only between runs of one
        // model
        let (run, model): (Vec<_>, Vec<_>) = obj.iter().filter(|(k, _)| *k != FINGERPRINT_BITS).partition(|(k, _)| *k == "check_deadlock");
        for (k, want) in model.into_iter().chain(run) {
            let got = saved.get(k).unwrap_or(&Value::Null);
            if got != want {
                let why = match k.as_str() {
                    "source_hash" => "the checkpoint is of a different model: the spec, its cfg, a generator flag such as --int-bits or the --lib library differs from the run that saved it".to_string(),
                    "check_deadlock" => format!("the run that saved the checkpoint had deadlock checking {got}, and this one has it {want}; resume with --no-deadlock exactly when the saving run had it"),
                    "symmetry_frontier_order" => "the checkpoint was saved without deterministic SYMMETRY frontier ordering and cannot be resumed safely; start a fresh check".to_string(),
                    _ => format!("the checkpoint is of a different model: its {k} is {got}, this model's is {want}"),
                };
                return Err(bad(&why));
            }
        }
    }

    let parse = || -> Option<(Loaded, bool)> {
        let body: CheckpointManifest = serde_json::from_value(body).ok()?;
        let t = body.totals;
        let init_missing = t.init.is_none();
        let tot = Totals { init: t.init.unwrap_or_default(), gen_all: t.generated_all, gen_in: t.generated_in_model, distinct: t.distinct, depth: t.depth, widest: t.widest_level };
        let data = body.data.as_str();
        if !ours(data) || data.ends_with(".tmp") {
            return None;
        }

        let visited = body.visited.iter().map(Segment::parse).collect::<Option<Vec<_>>>()?;
        // the version says whether the keys are 128-bit, and so does every segment
        if version != Some(version_of(&visited)) {
            return None;
        }
        let f = &body.frontier;
        Some((
            Loaded {
                from: dir.to_path_buf(),
                name: data.to_string(),
                data: dir.join(data),
                seq: body.seq,
                tot,
                visited,
                frontier: Entry::parse(f)?,
                history: if id.get("claim").is_some() { Some(Entry::parse(f.get("history")?)?) } else { None },
                states: f.get("states")?.as_u64()?,
                words: usize::try_from(id.get("state_words")?.as_u64()?).ok().filter(|&w| w > 0)?,
                seconds: body.milliseconds as f64 / 1000.0,
                arena: match body.intern {
                    None => None,
                    Some(a) => Some((a.bytes, u64::from_str_radix(a.fnv.as_str(), 16).ok()?)),
                },
            },
            init_missing,
        ))
    };
    let (l, init_missing) = parse().ok_or_else(|| bad(&format!("{MANIFEST} is corrupt: a field is missing or malformed")))?;
    if Some(l.frontier.words) != l.states.checked_mul(l.words as u64) {
        return Err(bad(&format!("{MANIFEST} is corrupt: its frontier's length does not match its states")));
    }

    // a truncated or missing file fails here, before the run starts; contents are checked as
    // they are read
    for e in l.visited.iter().map(|s| &s.entry).chain([&l.frontier]).chain(&l.history) {
        let path = l.data.join(&e.name);
        let len = fs::metadata(&path).map_err(|err| bad(&format!("{}: {err}", path.display())))?.len();
        if Some(len) != e.words.checked_mul(8) {
            return Err(bad(&format!("{} is truncated or corrupt: {len} bytes where the checkpoint saved {}", path.display(), e.words.saturating_mul(8))));
        }
    }

    Ok((l, init_missing))
}

impl Session {
    /// The run's checkpointing, or None without `--checkpoint` or `--recover`; loads the
    /// checkpoint `--recover` names and catches SIGINT and SIGTERM. `deadlock` is whether the
    /// run checks deadlock, which must match the run that saved the checkpoint
    pub(crate) fn open<P: Spec>(args: &CheckpointArgs, mode: Mode, deadlock: bool) -> Result<Option<Self>> {
        Self::identified::<P>(args, Some(mode), identity::<P>(deadlock))
    }

    /// The packed artifact identifies both the code and its seed across CPU engines
    pub(crate) fn claim<P: Spec>(
        args: &CheckpointArgs,
        request: &warpspec_abi::wire::claim::Request,
    ) -> Result<Option<Self>> {
        args.validate()?;
        if !args.active() {
            return Ok(None);
        }
        use warpspec_abi::wire::claim::{Encoding, Search};
        if request.search != Search::Bfs
            || !matches!(request.encoding, Encoding::Packed { .. })
            || P::meta().runtime.is_some()
        {
            bail!("checkpoint recovery requires a CPU safety search without runtime effects");
        }
        let id = json!({"state_words":P::words(),"claim":request.encoding,"model":request.model,"check_deadlock":request.deadlock});
        Self::identified::<P>(args, None, id)
    }

    fn identified<P: Spec>(args: &CheckpointArgs, mode: Option<Mode>, id: Value) -> Result<Option<Self>> {
        args.validate()?;
        let Some(dir) = args.checkpoint.clone().or_else(|| args.recover.clone()) else {
            return Ok(None);
        };
        // refuse unreportable paths before creating or locking either directory
        let path = |d: &Path| NonEmpty::try_from(d.display().to_string()).map_err(|_| eyre!("checkpoint directory cannot be blank"));
        let report_dir = path(&dir)?;
        let recovered_from = args.recover.as_deref().map(path).transpose()?;

        // a signal from here on pauses at the first level boundary rather than ending the run
        install_handlers();
        let flag = if args.checkpoint.is_some() { "--checkpoint" } else { "--recover" };
        // the locks come first, so no other run saves into a checkpoint while this one reads it
        let mut locks = vec![lock(&dir, flag)?];
        let same = args.recover.as_deref().is_some_and(|r| same_dir(r, &dir));
        if let (Some(r), false) = (&args.recover, same) {
            locks.push(lock(r, "--recover")?);
        }

        let mut resume = args.recover.as_deref().map(|d| load(d, &id)).transpose()?;
        let intern = P::meta().intern;
        if let Some((l, init_missing)) = &mut resume {
            restore_arena(l, intern)?;
            if *init_missing {
                l.tot.init = crate::init_order::distinct_init::<P>();
            }
        }
        let resume = resume.map(|(l, _)| l);
        if !same {
            if dir.join(MANIFEST).exists() {
                bail!("--checkpoint {}: the directory holds a checkpoint already; resume it with --recover {}, or remove it", dir.display(), dir.display());
            }

            // a new checkpoint goes in a directory of its own, so no save removes another's file;
            // a first save that never committed leaves only names the next first save replaces
            let first = [LOCK, "ckpt-0", "ckpt-0.tmp", "manifest.json.tmp"];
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
        let (seq, saved_depth, committed) = match (&resume, same) {
            (Some(l), true) => (l.seq.checked_add(1).ok_or_else(|| eyre!("checkpoint sequence overflow"))?, Some(l.tot.depth), Some(l.name.clone())),
            _ => (0, None, None),
        };
        Ok(Some(Self {
            dir,
            report_dir,
            interval: Duration::from_secs(args.checkpoint_interval.unwrap_or(DEFAULT_INTERVAL)),
            last: now,
            started: now,
            seq,
            saved_depth,
            pause_at,
            saves: 0,
            save_s: 0.0,
            mode,
            identity: id,
            words: P::words(),
            intern,
            resumed: recovered_from.zip(resume.as_ref().map(|l| l.tot.depth)),
            prior_s: resume.as_ref().map_or(0.0, |l| l.seconds),
            resume,
            committed,
            _locks: locks,
        }))
    }

    /// The checkpoint to resume from, once
    pub(crate) fn take_resume(&mut self) -> Option<Loaded> {
        self.resume.take()
    }

    /// The checkpoint the run will resume from, before it is taken, which sizes what the run
    /// keeps its visited set in
    pub(crate) fn resuming(&self) -> Option<&Loaded> {
        self.resume.as_ref()
    }

    /// Records that the run now keeps its visited set as `mode` says, as an auto-sized search
    /// does once it moves to the spill tier
    pub(crate) fn set_mode(&mut self, mode: Mode) {
        self.mode = Some(mode);
    }

    /// What the level boundary at `depth` does: pause when a signal or the testing hook asks,
    /// else save once the interval has passed since the last save
    fn step(&self, depth: u64) -> Step {
        if PAUSE.load(Ordering::SeqCst) || self.pause_at.is_some_and(|d| depth >= d) {
            Step::Pause
        } else if self.last.elapsed() >= self.interval && self.saved_depth != Some(depth) {
            Step::Save
        } else {
            Step::Go
        }
    }

    /// At the boundary before the level at `depth` (`tot.depth`) expands: saves when the step
    /// says to, writing the visited set and the frontier through `write`. True when the run
    /// should stop here, paused
    pub(crate) fn boundary(&mut self, tot: &Totals, write: impl FnOnce(&mut Stage) -> Result<()>) -> Result<bool> {
        let step = self.step(tot.depth);
        if step == Step::Go || self.saved_depth == Some(tot.depth) {
            return Ok(step == Step::Pause);
        }

        self.save(tot, write)?;
        // a signal that came during the save pauses here, on the checkpoint just written
        Ok(step == Step::Pause || PAUSE.load(Ordering::SeqCst))
    }

    fn save(&mut self, tot: &Totals, write: impl FnOnce(&mut Stage) -> Result<()>) -> Result<()> {
        let t = Instant::now();
        let name = format!("ckpt-{}", self.seq);
        if self.committed.as_deref() == Some(name.as_str()) {
            bail!("checker error: checkpoint {name} would replace the committed one");
        }

        // what an interrupted save left under this save's names was never committed
        let (tmp, data) = (self.dir.join(format!("{name}.tmp")), self.dir.join(&name));
        for stale in [&tmp, &data] {
            if stale.exists() {
                fs::remove_dir_all(stale)?;
            }
        }

        fs::create_dir(&tmp).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
        let mut st = Stage { dir: tmp.clone(), visited: Vec::new(), frontier: None, history: None, words: self.words };
        write(&mut st)?;
        let (frontier, states) = st.frontier.take().ok_or_else(|| eyre!("checker error: a checkpoint without its frontier"))?;
        // the saved states name values by handle, so the arena goes with them; at a level
        // boundary no thread interns
        let arena = match self.intern {
            Some(h) => {
                let bytes = (h.export)();
                if let Some(why) = (h.unanswered)() {
                    bail!("cannot save the model arena: {why}");
                }
                let mut f = File::create(tmp.join(ARENA)).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
                f.write_all(&bytes)?;
                f.sync_all()?;
                Some(Arena { name: ARENA.to_string().try_into().expect("arena file"), bytes: bytes.len() as u64, fnv: format!("{:016x}", fnv(&bytes)).try_into().expect("hex checksum") })
            }
            None => None,
        };
        sync_dir(&tmp)?;
        rename(&tmp, &data, &self.dir)?;
        let mut fr = frontier.to_json();
        fr["states"] = json!(states);
        if let Some(h) = st.history { fr["history"] = h.to_json(); }
        let mut manifest = serde_json::to_value(CheckpointManifest {
            format: FORMAT.into(), version: version_of(&st.visited), seq: self.seq,
            data: name.clone().try_into().expect("checkpoint directory"), mode: self.mode.map(|m| m.name().into()),
            identity: self.identity.clone(),
            totals: CheckpointTotals { init: Some(tot.init), generated_all: tot.gen_all, generated_in_model: tot.gen_in, distinct: tot.distinct, depth: tot.depth, widest_level: tot.widest },
            visited: st.visited.iter().map(Segment::to_json).collect(),
            frontier: fr, intern: arena,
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
        if let Some(old) = self.committed.replace(name) {
            let _ = fs::remove_dir_all(self.dir.join(old));
        }

        self.seq = self.seq.checked_add(1).ok_or_else(|| eyre!("checkpoint sequence overflow"))?;
        self.saves += 1;
        self.saved_depth = Some(tot.depth);
        self.last = Instant::now();
        self.save_s += t.elapsed().as_secs_f64();
        Ok(())
    }

    /// Sequence of the last committed save
    pub(crate) fn sequence(&self) -> Result<u64> {
        self.seq.checked_sub(1).ok_or_else(|| eyre!("pause without a checkpoint"))
    }

    /// Adds the checkpointing report to a run's summary, marking it paused when it stopped at
    /// a boundary
    pub(crate) fn report(&self, mut out: Value, paused: bool) -> Value {
        self.summary().attach(&mut out, paused);
        out
    }

    /// The checkpointing report of a claim search that ended with its visited set in `index`
    pub(crate) fn claim_summary(&self, index: VisitedIndex) -> warpspec_abi::wire::CheckpointReport {
        warpspec_abi::wire::CheckpointReport { mode: Some(Mode::of(index).name().into()), ..self.summary() }
    }

    fn summary(&self) -> warpspec_abi::wire::CheckpointReport {
        warpspec_abi::wire::CheckpointReport {
            dir: self.report_dir.clone(), saves: Some(self.saves), save_s: Some(self.save_s),
            depth: self.saved_depth, mode: self.mode.map(|m| m.name().into()),
            recovered_from: self.resumed.as_ref().map(|(d, _)| d.clone()),
            recovered_depth: self.resumed.as_ref().map(|(_, d)| *d),
            seconds_total: Some(self.prior_s + self.started.elapsed().as_secs_f64()),
        }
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

/// The format version of a checkpoint whose visited set is `visited`: [`WIDE_VERSION`] when it
/// holds 128-bit keys, which a runner of 64-bit keys alone must refuse
fn version_of(visited: &[Segment]) -> u64 {
    if visited.iter().any(|s| s.kind == Kind::WideKeys) { WIDE_VERSION } else { VERSION }
}

/// Saves the plain table's keys as one segment, `K::WORDS` words a key
pub(crate) fn put_table<K: FpKey>(st: &mut Stage, t: &FpTable<K>) -> Result<()> {
    st.visited(if K::WORDS == 1 { Kind::Keys } else { Kind::WideKeys }, |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        let mut w = [0u64; 2];
        for k in t.keys() {
            k.put(&mut w);
            buf.extend_from_slice(&w[..K::WORDS]);
            if buf.len() + K::WORDS > BLOCK {
                out.put(&buf)?;
                buf.clear();
            }
        }

        out.put(&buf)
    })
}

/// Saves the compact set's buckets as they are, as one segment
pub(crate) fn put_cset(st: &mut Stage, v: &CSet) -> Result<()> {
    st.visited(Kind::Buckets(v.g.nb), |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        for c in v.w.chunks(BLOCK) {
            buf.clear();
            buf.extend(c.iter().map(|w| w.load(Ordering::Relaxed)));
            out.put(&buf)?;
        }

        Ok(())
    })
}

/// Saves a level kept as vectors of states
pub(crate) fn put_states<P: Spec>(st: &mut Stage, cur: &[Vec<P::St>]) -> Result<()> {
    st.frontier(P::W, |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        for s in cur.iter().flatten() {
            buf.extend_from_slice(s.as_ref());
            if buf.len() >= BLOCK {
                out.put(&buf)?;
                buf.clear();
            }
        }

        out.put(&buf)
    })
}

/// Saves a packed level's states, `put_states` for the plain search's frontier; every block
/// is whole, as a checkpoint is taken before a level is expanded
pub(crate) fn put_packed<P: Spec>(st: &mut Stage, cur: &warpspec_store::packed::Level) -> Result<()> {
    st.frontier(P::W, |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        let mut one = vec![0u64; P::W];
        for m in &cur.blocks {
            let b = m.lock().unwrap_or_else(|e| e.into_inner());
            b.each(P::W, &mut one, |s| buf.extend_from_slice(s));
            if buf.len() >= BLOCK {
                out.put(&buf)?;
                buf.clear();
            }
        }

        out.put(&buf)
    })
}

/// Puts every saved key into the plain table
pub(crate) fn restore_table<P: Spec>(l: &Loaded, t: &FpTable<P::Fp>, threads: usize) -> Result<()> {
    let words = <P::Fp as FpKey>::WORDS;
    for seg in l.segments() {
        // the identity's width matched, so a segment of the other width is a corrupt manifest
        if seg.kind.key_words() != words {
            bail!("--recover {}: a segment of the visited set holds {}-bit keys where this run keys on {} bits", l.from.display(), 64 * seg.kind.key_words(), <P::Fp as FpKey>::BITS);
        }
        l.read_keys_of(seg, threads, |keys| {
            // a zero word is an empty slot's, and a wide slot with a zero high word reads as
            // one an insert has not finished, which a probe for its low word would wait on
            if keys.contains(&0) {
                bail!("--recover {}: a segment of the visited set holds a zero fingerprint word, which no state hashes to", l.from.display());
            }
            let keys: Vec<P::Fp> =keys.chunks_exact(words).map(<P::Fp as FpKey>::get).collect();
            let full: u64 = par_over(&[keys], threads, || 0u64, |full, &k| *full += u64::from(t.insert::<P>(k) == 2)).into_iter().sum();
            if full > 0 {
                return Err(color_eyre::Report::new(crate::HostStop::capacity(
                    warpspec_abi::CapacityKind::TableFull,
                    format!("checker error: table full: the checkpoint's {} states do not fit in {} slots; raise --slots", l.tot.distinct, t.cap()),
                )));
            }

            Ok(())
        })?;
    }

    Ok(())
}

/// Puts every saved fingerprint into the compact set, which starts empty: a saved compact set
/// of the same geometry comes back word for word, so it holds what it held however full it
/// was, and anything else is inserted key by key; keys repeat only across segments
pub(crate) fn restore_cset(l: &Loaded, v: &CSet, threads: usize) -> Result<()> {
    for (i, seg) in l.segments().iter().enumerate() {
        if i == 0 && seg.kind == Kind::Buckets(v.g.nb) {
            let mut at = 0;
            l.read(seg, |words| {
                for (a, &w) in v.w[at..at + words.len()].iter().zip(words) {
                    a.store(w, Ordering::Relaxed);
                }

                at += words.len();
                Ok(())
            })?;
            continue;
        }

        l.read_keys(seg, threads, |keys| {
            // a segment's keys are distinct, so the inserts after this filter race only with
            // each other on distinct keys, as `CSet::add` needs
            let fresh: Vec<u64> = par_over(&[keys], threads, Vec::new, |f: &mut Vec<u64>, &k| {
                if !v.has(k) {
                    f.push(k);
                }
            })
            .concat();
            let lost: u64 = par_over(&[fresh], threads, || 0u64, |lost, &k| *lost += u64::from(!v.add(k))).into_iter().sum();
            if lost > 0 {
                return Err(color_eyre::Report::new(crate::HostStop::capacity(
                    warpspec_abi::CapacityKind::CompactSetFull,
                    format!("checker error: compact set full: the checkpoint's {} states do not fit in {} buckets; raise --compact or add --spill", l.tot.distinct, v.g.nb),
                )));
            }

            Ok(())
        })?;
    }

    Ok(())
}

/// Stops `restore_packed` once the frontier it packs passes the bytes it may take
#[derive(Debug)]
struct PastBudget;

impl std::fmt::Display for PastBudget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the checkpoint's frontier passes the memory budget")
    }
}

impl std::error::Error for PastBudget {}

/// The saved frontier packed as the plain search keeps its levels (`put_packed` saved it whole),
/// or None once the bytes it packs to pass `most`, where reading it stops
pub(crate) fn restore_packed<P: Spec>(l: &Loaded, most: u64) -> Result<Option<warpspec_store::packed::Level>> {
    let mut p = warpspec_store::packed::Packer::new(P::W);
    let read = l.read_frontier(P::W, |words| {
        for s in words.chunks_exact(P::W) {
            p.push(s);
        }
        if p.held() > most {
            return Err(color_eyre::eyre::Report::new(PastBudget));
        }

        Ok(())
    });
    match read {
        Ok(()) => Ok(Some(warpspec_store::packed::Level::new(p.finish().0))),
        Err(e) if e.downcast_ref::<PastBudget>().is_some() => Ok(None),
        Err(e) => Err(e),
    }
}

/// The saved frontier as one vector of states
pub(crate) fn restore_states<P: Spec>(l: &Loaded) -> Result<Vec<Vec<P::St>>> {
    let mut states = Vec::with_capacity(l.states as usize);
    l.read_frontier(P::W, |words| {
        states.extend(words.chunks_exact(P::W).map(P::load));
        Ok(())
    })?;
    Ok(vec![states])
}

/// `out`, with the checkpointing report when the run has one
pub(crate) fn reported(ck: Option<Session>, out: Value, paused: bool) -> Value {
    match ck {
        Some(ck) => ck.report(out, paused),
        None => out,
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
        use crate::{Storage, StorageTable};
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
        let spill = |ram| Some((root.join("runs"), ram));
        let compact = StorageTable::Compact(crate::cset::MIN_NB.try_into().expect("bucket count"));
        let run = |checkpoint: CheckpointArgs, table, spill| {
            let storage = Storage { checkpoint, table, spill, ..Default::default() };
            let exit = ClaimSearch { model: P::meta().name, request: &request, storage: &storage }.run::<P>().expect("search");
            exit.checkpoint().expect("checkpointing report").clone()
        };
        for (name, table, spill, mode) in [
            ("exact", StorageTable::Exact, None, "plain"),
            ("wide", StorageTable::Wide, None, "plain"),
            ("compact", compact, None, "compact"),
            ("in-memory", StorageTable::Exact, spill(1 << 30), "plain"),
            ("spilled", StorageTable::Exact, spill(32), "spill"),
        ] {
            let dir = root.join(name);
            let saving = CheckpointArgs { checkpoint: Some(dir.clone()), checkpoint_interval: Some(0), recover: None };
            let saved = run(saving, table, spill);
            assert_eq!(saved.mode.as_deref(), Some(mode), "{name}");
            assert!(saved.saves.is_some_and(|n| n > 1), "{name}: {saved:?}");
            let manifest: Value = serde_json::from_slice(&fs::read(dir.join(MANIFEST)).expect("manifest")).expect("json");
            assert_eq!(manifest["mode"], Value::Null, "{name}");

            let resumed = run(CheckpointArgs { recover: Some(dir), ..Default::default() }, compact, None);
            assert_eq!(resumed.mode.as_deref(), Some("compact"), "{name}");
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
            let err = Session::open::<P>(&args, Mode::Plain, true).err().expect("blank path");
            assert_eq!(err.to_string(), "checkpoint directory cannot be blank");
        }
    }

    /// A v1 checkpoint saved before `totals.init` existed must recover the seed count from the
    /// loaded model rather than defaulting to 0, while a malformed `totals.init` is rejected
    #[cfg(warpspec_repo_models)]
    #[test]
    fn legacy_v1_checkpoint_without_init_recovers_seed_count() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = crate::generated::trace_diehard::Params;
        let dir = std::env::temp_dir().join(format!("warpspec-v1-ckpt-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("temp dir");
        let data_name = "ckpt-0";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("data dir");
        // one visited key and one frontier state (matching DieHard's 1-word state)
        let key: u64 = 0x1234_5678_9abc_def0;
        let state: u64 = 0;
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited-0.bin"), &[key]);
        let f_sum = write_words(&data.join("frontier.bin"), &[state]);
        let id = identity::<P>(true);
        let write_manifest = |totals: Value| {
            let mut m = json!({
                "format": FORMAT,
                "version": VERSION,
                "seq": 0,
                "mode": "plain",
                "data": data_name,
                "identity": id,
                "totals": totals,
                "visited": [{"kind": "keys", "file": "visited-0.bin", "words": 1, "sum": v_sum}],
                "frontier": {"file": "frontier.bin", "words": 1, "sum": f_sum, "states": 1},
                "milliseconds": 10,
            });
            let sum = format!("{:016x}", fnv(canonical(&m).as_bytes()));
            m["checksum"] = Value::String(sum);
            fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");
        };

        // missing `init` (v1 checkpoint from base)
        write_manifest(json!({"generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1}));
        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };
        let mut sess = Session::open::<P>(&args, Mode::Plain, true).expect("open legacy checkpoint").expect("active");
        let loaded = sess.take_resume().expect("resume");
        assert_eq!(loaded.tot.init, 1);
        drop(sess);

        // malformed `init` must be rejected as corrupt
        write_manifest(json!({"init": "bad", "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1}));
        let err = Session::open::<P>(&args, Mode::Plain, true).err().expect("malformed init fails");
        assert!(format!("{err:#}").contains("corrupt"), "{err:#}");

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
        assert!(identity::<NonSym>(true).get("symmetry_frontier_order").is_none());
        let sym_id = identity::<Sym>(true);
        assert_eq!(sym_id.get("symmetry_frontier_order"), Some(&json!("bfs-1-worker")));

        let dir = std::env::temp_dir().join(format!("warpspec-ck-sym-order-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let data_name = "data-000000";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("create checkpoint dir");
        let w = Sym::words();
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited-0.bin"), &[0x1234_5678_9abc_def0]);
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
            "totals": {"init": 1, "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1},
            "visited": [{"kind": "keys", "file": "visited-0.bin", "words": 1, "sum": v_sum}],
            "frontier": {"file": "frontier.bin", "words": w, "sum": f_sum, "states": 1},
            "milliseconds": 10,
        });
        let sum = format!("{:016x}", fnv(canonical(&m).as_bytes()));
        m["checksum"] = Value::String(sum);
        fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");

        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };
        let err = Session::open::<Sym>(&args, Mode::Plain, true).err().expect("pre-fix symmetry checkpoint must be refused");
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
        let id = identity::<P>(true);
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
        let v_sum = write_words(&data.join("visited-0.bin"), &[0x1234_5678_9abc_def0]);
        let f_sum = write_words(&data.join("frontier.bin"), &[0]);
        let write_manifest = |identity: &Value| {
            let mut m = json!({
                "format": FORMAT,
                "version": VERSION,
                "seq": 0,
                "mode": "plain",
                "data": data_name,
                "identity": identity,
                "totals": {"init": 1, "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1},
                "visited": [{"kind": "keys", "file": "visited-0.bin", "words": 1, "sum": v_sum}],
                "frontier": {"file": "frontier.bin", "words": 1, "sum": f_sum, "states": 1},
                "milliseconds": 10,
            });
            m["checksum"] = Value::String(format!("{:016x}", fnv(canonical(&m).as_bytes())));
            fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");
        };
        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };

        write_manifest(&id);
        let mut sess = Session::open::<P>(&args, Mode::Plain, true).expect("open checkpoint").expect("active");
        let loaded = sess.take_resume().expect("resume");
        assert_eq!((loaded.tot.init, loaded.tot.distinct, loaded.tot.depth), (1, 1, 0));
        drop(sess);

        let edited = String::from_utf8(src.to_vec()).expect("utf-8").replacen("pub const INIT_AT: &[u32] = &[];", "pub const INIT_AT: &[u32] = &[1, 0];", 1);
        let mut other = id.clone();
        other["source_hash"] = json!(format!("{:016x}", source_hash(edited.as_bytes())));
        assert_ne!(other, id);
        write_manifest(&other);
        let err = Session::open::<P>(&args, Mode::Plain, true).err().expect("other code is refused");
        assert!(format!("{err:#}").contains("the checkpoint is of a different model"), "{err:#}");

        let mut wide = id.clone();
        wide[FINGERPRINT_BITS] = json!(128);
        write_manifest(&wide);
        let err = Session::open::<P>(&args, Mode::Plain, true).err().expect("another width is refused");
        assert!(format!("{err:#}").contains("resume with --fp128"), "{err:#}");

        let _ = fs::remove_dir_all(&dir);
    }
}
