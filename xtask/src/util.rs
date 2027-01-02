//! Shared plumbing: repo root discovery, cache directories, child processes with timeouts,
//! the corpus and regression manifests, TSV files, and the Python formatting the old scripts
//! printed, which result files and logs keep

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{LazyLock, Once, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use color_eyre::eyre::{Context, Result, bail, eyre};
use regex::Regex;
use serde::Deserialize;
use serde_json::Value;

/// Lowercase, zero-padded bytes for oracle keys and pinned digests.
pub(crate) fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(text, "{byte:02x}").expect("writing to a String cannot fail");
    }
    text
}

/// Finds the repository root: `explicit` when given, else the nearest ancestor of the
/// working directory holding `xtask/Cargo.toml` and `host/Cargo.toml`, else the checkout
/// this binary was built from
pub fn repo_root(explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(root) = explicit {
        return absolute(root);
    }

    let cwd = std::env::current_dir()?;
    if let Some(found) = cwd.ancestors().find(|d| is_repo_root(d)) {
        return Ok(found.to_path_buf());
    }

    let built = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .map(Path::to_path_buf);
    match built {
        Some(root) if is_repo_root(&root) => Ok(root),
        _ => bail!("no warpspec checkout above {}; pass --root", cwd.display()),
    }
}

fn is_repo_root(dir: &Path) -> bool {
    dir.join("xtask/Cargo.toml").is_file() && dir.join("crates/host/Cargo.toml").is_file()
}

/// `path` made absolute against the working directory, without resolving symlinks
pub fn absolute(path: &Path) -> Result<PathBuf> {
    Ok(std::path::absolute(path)?)
}

/// The shared git common directory for `root`, resolving linked worktrees
pub fn git_common_dir(root: &Path) -> Result<PathBuf> {
    let out = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(root)
        .output()
        .wrap_err("run git rev-parse --git-common-dir")?;
    if !out.status.success() {
        bail!(
            "git rev-parse --git-common-dir failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
    }
    Ok(PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
}

/// The main checkout root for `root` (parent of its git common directory), when `root` is
/// inside a git worktree
pub fn main_worktree_root(root: &Path) -> Option<PathBuf> {
    git_common_dir(root).ok()?.parent().map(Path::to_path_buf)
}

/// The user's home directory
pub fn home() -> Result<PathBuf> {
    std::env::var_os("HOME")
        .map(PathBuf::from)
        .ok_or_else(|| eyre!("HOME is not set"))
}

/// `~/.cache/tla-gpu`, where every build and target directory lives (on disk, not tmpfs)
pub fn cache_dir() -> Result<PathBuf> {
    Ok(home()?.join(".cache/tla-gpu"))
}

/// The CLI for corpus sweeps, distinct from the built-in fixture generator
pub fn default_gen_bin() -> Result<PathBuf> {
    Ok(cache_dir()?.join("target-gen/release/warpspec"))
}

/// The CommunityModules library every generator run gets as `--lib`
pub fn community_modules(root: &Path) -> PathBuf {
    root.join("third_party/CommunityModules/modules")
}

/// A `cargo` command without the toolchain overrides `cargo xtask` itself runs under, so
/// that the default toolchain or a `+toolchain` decides
pub fn cargo() -> Command {
    let mut cmd = Command::new("cargo");
    scrub_toolchain_env(&mut cmd);
    cmd
}

/// Removes the variables rustup and cargo set for `cargo xtask` that would pin a child cargo
/// to the wrong toolchain
pub fn scrub_toolchain_env(cmd: &mut Command) {
    for var in ["RUSTUP_TOOLCHAIN", "CARGO", "RUSTC"] {
        cmd.env_remove(var);
    }
}

/// The stack size rustc gets for generated models, whose deeply nested successor code
/// overflows the default in debuginfo emission
pub const RUSTC_STACK: u64 = 256 << 20;

/// What a finished child printed and how it exited
#[derive(Debug)]
pub struct Captured {
    /// How the child exited
    pub status: ExitStatus,
    /// Its standard output, decoded lossily
    pub stdout: String,
    /// Its standard error, decoded lossily
    pub stderr: String,
}

impl Captured {
    /// Standard output then standard error, as Python's `p.stdout + p.stderr`
    pub fn both(&self) -> String {
        format!("{}{}", self.stdout, self.stderr)
    }
}

/// A child that finished, or one that ran past its limit and was killed
#[derive(Debug)]
pub enum Waited<T> {
    /// It exited on its own
    Done(T),
    /// It ran past the limit; it and its process group were killed
    TimedOut,
}

/// Starts `cmd`, retrying while its executable is busy: a binary this process just copied
/// stays open for writing in any child another thread forked during the copy, until that
/// child execs, so starting it at once can fail with ETXTBSY
fn spawn(cmd: &mut Command) -> Result<Child> {
    let mut tries = 0;
    loop {
        match cmd.spawn() {
            Err(e) if e.kind() == io::ErrorKind::ExecutableFileBusy && tries < 100 => {
                tries += 1;
                thread::sleep(Duration::from_millis(20));
            }
            r => return r.wrap_err_with(|| format!("starting {cmd:?}")),
        }
    }
}

/// Runs `cmd` with stdout and stderr captured apart, killing it (and, with a limit, every
/// process it started) after `limit`
pub fn capture(cmd: &mut Command, limit: Option<Duration>) -> Result<Waited<Captured>> {
    capture_started(cmd, limit, |_| {})
}

/// As `capture`, telling `started` the child's process ID
pub(crate) fn capture_started(
    cmd: &mut Command,
    limit: Option<Duration>,
    started: impl FnOnce(u32),
) -> Result<Waited<Captured>> {
    let (waited, stdout, stderr) = capture_parts_started(cmd, limit, started)?;
    Ok(match waited {
        Waited::Done(status) => Waited::Done(Captured {
            status,
            stdout,
            stderr,
        }),
        Waited::TimedOut => Waited::TimedOut,
    })
}

/// Retains both output streams even when the process group times out
pub(crate) fn capture_parts(
    cmd: &mut Command,
    limit: Option<Duration>,
) -> Result<(Waited<ExitStatus>, String, String)> {
    capture_parts_started(cmd, limit, |_| {})
}

fn capture_parts_started(
    cmd: &mut Command,
    limit: Option<Duration>,
    started: impl FnOnce(u32),
) -> Result<(Waited<ExitStatus>, String, String)> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if limit.is_some() {
        supervise(cmd);
    }

    let mut child = spawn(cmd)?;
    started(child.id());
    let (done, finished) = mpsc::channel();
    let out = reader(child.stdout.take(), &done);
    let err = reader(child.stderr.take(), &done);
    let waited = wait(
        child,
        limit,
        done,
        finished,
        1 + out.iter().chain(&err).count(),
    )?;
    Ok((waited, join_reader(out)?, join_reader(err)?))
}

/// Runs `cmd` with stderr into the same pipe as stdout (a shell's `2>&1`), so the two
/// interleave as written
pub fn capture_merged(
    cmd: &mut Command,
    limit: Option<Duration>,
) -> Result<Waited<(ExitStatus, String)>> {
    let (rx, tx) = io::pipe()?;
    cmd.stdin(Stdio::null()).stdout(tx.try_clone()?).stderr(tx);
    if limit.is_some() {
        supervise(cmd);
    }

    let child = spawn(cmd)?;
    // the parent's copies of the write end must close, or the reader never sees EOF
    cmd.stdout(Stdio::null()).stderr(Stdio::null());
    let (done, finished) = mpsc::channel();
    let out = reader(Some(rx), &done);
    let waited = wait(child, limit, done, finished, 2)?;
    let text = join_reader(out)?;
    Ok(match waited {
        Waited::Done(status) => Waited::Done((status, text)),
        Waited::TimedOut => Waited::TimedOut,
    })
}

/// Gives `cmd` its own process group, so a timeout also stops what it started, such as rustc, and
/// on Linux ends it with this process. The signal handler cannot do that after a SIGKILL, or for a
/// child it meets before its group is registered
fn supervise(cmd: &mut Command) {
    cmd.process_group(0);
    #[cfg(target_os = "linux")]
    {
        let parent = std::process::id();
        // SAFETY: the closure calls only async-signal-safe functions between fork and exec
        unsafe {
            cmd.pre_exec(move || {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL as libc::c_ulong) != 0 {
                    return Err(io::Error::last_os_error());
                }
                // the parent ended first
                if libc::getppid() as u32 != parent {
                    libc::raise(libc::SIGKILL);
                }
                Ok(())
            });
        }
    }
}

/// Runs `cmd` with no limit and its output captured apart
pub fn capture_now(cmd: &mut Command) -> Result<Captured> {
    match capture(cmd, None)? {
        Waited::Done(c) => Ok(c),
        Waited::TimedOut => unreachable!("no limit was set"),
    }
}

/// Runs `cmd` with the terminal's stdio and fails unless it exits 0
pub fn run_checked(cmd: &mut Command) -> Result<()> {
    let status = cmd.status().wrap_err_with(|| format!("starting {cmd:?}"))?;
    if !status.success() {
        bail!("{cmd:?} failed: {status}");
    }

    Ok(())
}

type ReadHandle = Option<thread::JoinHandle<io::Result<Vec<u8>>>>;

/// Reads `pipe` to its end on a thread, then signals `done`
fn reader<R: Read + Send + 'static>(pipe: Option<R>, done: &mpsc::Sender<()>) -> ReadHandle {
    pipe.map(|mut p| {
        let done = done.clone();
        thread::spawn(move || {
            let mut buf = Vec::new();
            let read = p.read_to_end(&mut buf);
            // the receiver is gone only once the limit has passed; nothing waits on this then
            let _ = done.send(());
            read.map(|_| buf)
        })
    })
}

fn join_reader(handle: ReadHandle) -> Result<String> {
    let Some(h) = handle else {
        return Ok(String::new());
    };
    let bytes = h.join().map_err(|_| eyre!("pipe reader panicked"))??;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

pub(crate) const GROUP_CAPACITY: usize = 256;

/// The process groups of the limited children running now, 0 for a free slot. A child in
/// its own group misses the terminal's Ctrl-C, so the signal handler kills these groups
static GROUPS: [AtomicI32; GROUP_CAPACITY] = [const { AtomicI32::new(0) }; GROUP_CAPACITY];

/// A child's process group, registered for the signal handler until dropped
struct Group(Option<usize>);

impl Group {
    fn register(pgid: libc::pid_t) -> Self {
        static HANDLERS: Once = Once::new();
        HANDLERS.call_once(|| {
            for sig in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
                // SAFETY: on_signal only loads atomics and calls kill(2), signal(2) and
                // raise(3), which are async-signal-safe
                unsafe { libc::signal(sig, on_signal as *const () as libc::sighandler_t) };
            }
        });
        // with every slot taken the group goes unregistered, as before the handler
        Self(GROUPS.iter().position(|g| {
            g.compare_exchange(0, pgid, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok()
        }))
    }
}

impl Drop for Group {
    fn drop(&mut self) {
        if let Some(i) = self.0 {
            GROUPS[i].store(0, Ordering::SeqCst);
        }
    }
}

/// How long a child group gets after SIGTERM before SIGKILL: warpspec's own handler kills
/// the compiler and runner groups it started, which SIGKILL would leave running
const GRACE: Duration = Duration::from_millis(500);

/// Sends `sig` to every registered child group; whether any group was still there
fn signal_groups(sig: libc::c_int) -> bool {
    let mut any = false;
    for g in &GROUPS {
        let pgid = g.load(Ordering::SeqCst);
        // SAFETY: kill(2) on a group process_group(0) made for a child still waited on
        if pgid > 0 && unsafe { libc::kill(-pgid, sig) } == 0 {
            any = true;
        }
    }
    any
}

/// Sleeps for `d` with nanosleep(2), which a signal handler may call
fn pause_for(d: Duration) {
    let ts = libc::timespec {
        tv_sec: d.as_secs() as libc::time_t,
        tv_nsec: d.subsec_nanos() as libc::c_long,
    };
    // SAFETY: nanosleep(2) reads `ts` only
    unsafe { libc::nanosleep(&ts, std::ptr::null_mut()) };
}

/// Stops every registered child group, SIGTERM first so each can stop what it started and
/// SIGKILL for any left after the grace period, then lets the signal end this process as it
/// would have without the handler
extern "C" fn on_signal(sig: libc::c_int) {
    if signal_groups(libc::SIGTERM) {
        let step = Duration::from_millis(10);
        let mut waited = Duration::ZERO;
        while waited < GRACE && signal_groups(0) {
            pause_for(step);
            waited += step;
        }
        signal_groups(libc::SIGKILL);
    }
    // SAFETY: restoring the default action and raising again is async-signal-safe
    unsafe {
        libc::signal(sig, libc::SIG_DFL);
        libc::raise(sig);
    }
}

/// Stops a child's process group, SIGTERM first and SIGKILL for whatever outlives the grace
/// period
fn stop_group(pgid: libc::pid_t) {
    // SAFETY: kill(2) on the child's own process group, which process_group(0) made
    let alive = || unsafe { libc::kill(-pgid, 0) } == 0;
    // SAFETY: as above
    unsafe { libc::kill(-pgid, libc::SIGTERM) };
    let deadline = Instant::now() + GRACE;
    while alive() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    // SAFETY: as above
    unsafe { libc::kill(-pgid, libc::SIGKILL) };
}

/// Waits for `child` and its `events - 1` pipe readers; with a limit, the whole wait has
/// to finish in it, since something the child started can hold its pipes open after it
/// exits, so past the limit the child's process group is killed. While it waits, a
/// SIGINT, SIGTERM or SIGHUP to this process kills that group too
fn wait(
    mut child: Child,
    limit: Option<Duration>,
    done: mpsc::Sender<()>,
    finished: mpsc::Receiver<()>,
    events: usize,
) -> Result<Waited<ExitStatus>> {
    let Some(limit) = limit else {
        return Ok(Waited::Done(child.wait()?));
    };
    let deadline = Instant::now() + limit;
    let pid = child.id() as libc::pid_t;
    let _group = Group::register(pid);
    let waiter = thread::spawn(move || {
        let status = child.wait();
        let _ = done.send(());
        status
    });

    let timed_out = (0..events).any(|_| {
        let left = deadline.saturating_duration_since(Instant::now());
        finished.recv_timeout(left).is_err()
    });
    if timed_out {
        stop_group(pid);
    }

    let status = waiter
        .join()
        .map_err(|_| eyre!("child waiter panicked"))??;
    Ok(if timed_out {
        Waited::TimedOut
    } else {
        Waited::Done(status)
    })
}

static ANSI: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\x1b\[[0-9;]*m").expect("static regex"));

/// `text` without ANSI color codes
pub fn strip_ansi(text: &str) -> String {
    ANSI.replace_all(text, "").into_owned()
}

fn py_space(c: char) -> bool {
    c.is_whitespace() || ('\x1c'..='\x1f').contains(&c)
}

/// Python's `str.strip()`
pub fn py_strip(text: &str) -> &str {
    text.trim_matches(py_space)
}

/// Python's `str.splitlines()`: every line break Python knows, no trailing empty line
pub fn py_splitlines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let brk = matches!(
            c,
            '\n' | '\r'
                | '\x0b'
                | '\x0c'
                | '\x1c'
                | '\x1d'
                | '\x1e'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        );
        if !brk {
            continue;
        }

        lines.push(&text[start..i]);
        let mut end = i + c.len_utf8();
        if c == '\r' && chars.peek().is_some_and(|&(_, n)| n == '\n') {
            chars.next();
            end += 1;
        }

        start = end;
    }

    if start < text.len() {
        lines.push(&text[start..]);
    }

    lines
}

/// The first `n` characters of `text`, as Python's `text[:n]`
pub fn first_chars(text: &str, n: usize) -> &str {
    match text.char_indices().nth(n) {
        Some((i, _)) => &text[..i],
        None => text,
    }
}

/// The last `n` characters of `text`, as Python's `text[-n:]`
pub fn last_chars(text: &str, n: usize) -> &str {
    let count = text.chars().count();
    if count <= n {
        return text;
    }

    let (i, _) = text
        .char_indices()
        .nth(count - n)
        .expect("count - n < count");
    &text[i..]
}

/// Python's `str()` of a JSON value, as the scripts printed manifest fields
pub fn py_str(v: &Value) -> String {
    match v {
        Value::Null => "None".into(),
        Value::Bool(true) => "True".into(),
        Value::Bool(false) => "False".into(),
        Value::String(s) => s.clone(),
        Value::Number(n) => n.to_string(),
        other => other.to_string(),
    }
}

/// The last `n` lines of `text`, as `tail -n`
pub fn tail_lines(text: &str, n: usize) -> String {
    let body = text.strip_suffix('\n').unwrap_or(text);
    if body.is_empty() {
        return String::new();
    }

    let lines: Vec<&str> = body.split('\n').collect();
    let mut out = lines[lines.len().saturating_sub(n)..].join("\n");
    out.push('\n');
    out
}

static SLUG: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"[^a-z0-9]+").expect("static regex"));

/// The model name stem for a cfg path: `specifications/` and `.cfg` dropped, lowercased,
/// and every run of other characters made one `_`
pub fn slug(cfg: &str) -> String {
    let stem = cfg.strip_prefix("specifications/").unwrap_or(cfg);
    let stem = stem.strip_suffix(".cfg").unwrap_or(stem);
    SLUG.replace_all(&stem.to_lowercase(), "_").into_owned()
}

/// TLC's distinct states, states generated and depth for a completed search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Distinct states found
    pub distinct: u64,
    /// States generated
    pub generated: u64,
    /// Depth of the state graph
    pub depth: u64,
}

impl std::fmt::Display for Counts {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}/{}", self.distinct, self.generated, self.depth)
    }
}

/// An evaluation error whose exit depends on the specific TLC run
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(tag = "kind", content = "exit", rename_all = "snake_case")]
pub enum Evaluation {
    /// Failure while generating a successor
    NextEvaluation(EvaluationExit),
    /// Failure while generating initial states
    InitEvaluation(EvaluationExit),
}

/// TLC exits observed for initial state and successor evaluation errors
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(try_from = "u8")]
pub enum EvaluationExit {
    /// TLC reported a state evaluation error
    State = 75,
    /// TLC reported a general error
    General = 255,
}
impl TryFrom<u8> for EvaluationExit {
    type Error = String;
    fn try_from(value: u8) -> Result<Self, String> {
        match value {
            75 => Ok(Self::State),
            255 => Ok(Self::General),
            _ => Err(format!("invalid TLC evaluation exit {value}")),
        }
    }
}

/// One model (spec and cfg) a manifest lists
#[derive(Clone, Debug)]
pub struct ManifestModel {
    /// The cfg path as the manifest writes it, which keys the result files
    pub cfg_path: String,
    /// The spec module, absolute
    pub spec: PathBuf,
    /// The cfg, absolute
    pub cfg: PathBuf,
    /// Whether TLC checked it by exhaustive search (`mode`)
    pub exhaustive: bool,
    /// TLC's `result` text, when recorded
    pub result: Option<String>,
    /// Recorded TLC result when the error class alone cannot determine the exit
    pub evaluation: Option<Evaluation>,
    /// Why warpspec prints no trace for the failure TLC traces, for a regression fixture
    /// whose failing state the trace cannot print by design
    pub untraced: Option<String>,
    /// TLC's counts, when all three are recorded
    pub counts: Option<Counts>,
    /// The recorded distinct-state count, as the sweep TSV prints it
    pub distinct_text: Option<String>,
    /// `soundResult`: the verdict warpspec reports where TLC's is unsound, with the same
    /// counts. Under SYMMETRY TLC checks temporal properties over its graph of orbits, which
    /// can miss a violation or report one no behavior has; warpspec checks them over every
    /// state and reports the verdict the spec has without SYMMETRY
    pub sound: Option<String>,
}

#[derive(Deserialize)]
struct RawManifest {
    #[serde(default)]
    modules: Vec<RawModule>,
}

#[derive(Deserialize)]
struct RawModule {
    path: String,
    #[serde(default)]
    models: Vec<RawModel>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct RawModel {
    evaluation: Option<Evaluation>,
    path: String,
    mode: Option<Value>,
    result: Option<Value>,
    untraced: Option<String>,
    sound_result: Option<Value>,
    distinct_states: Option<Value>,
    total_states: Option<Value>,
    state_depth: Option<Value>,
}

fn count(v: &Value, what: &str, cfg: &str) -> Result<u64> {
    v.as_u64()
        .ok_or_else(|| eyre!("{cfg}: {what} is {v}, not a count"))
}

/// The models one manifest lists, in file order, with paths resolved against `base`
pub fn load_manifest(base: &Path, path: &Path) -> Result<Vec<ManifestModel>> {
    let text = fs::read_to_string(path).wrap_err_with(|| format!("reading {}", path.display()))?;
    let raw: RawManifest =
        serde_json::from_str(&text).wrap_err_with(|| format!("parsing {}", path.display()))?;
    let mut out = Vec::new();
    for module in raw.modules {
        for m in module.models {
            let counts = match (&m.distinct_states, &m.total_states, &m.state_depth) {
                (Some(d), Some(t), Some(s)) => Some(Counts {
                    distinct: count(d, "distinctStates", &m.path)?,
                    generated: count(t, "totalStates", &m.path)?,
                    depth: count(s, "stateDepth", &m.path)?,
                }),
                _ => None,
            };
            out.push(ManifestModel {
                evaluation: m.evaluation,
                spec: base.join(&module.path),
                cfg: base.join(&m.path),
                exhaustive: m.mode.as_ref().and_then(Value::as_str) == Some("exhaustive search"),
                result: m.result.as_ref().map(py_str),
                untraced: m.untraced,
                counts,
                distinct_text: m.distinct_states.as_ref().map(py_str),
                sound: m.sound_result.as_ref().map(py_str),
                cfg_path: m.path,
            });
        }
    }

    Ok(out)
}

/// The tlaplus/Examples manifests under `corpus/examples`, ordered by directory name
pub fn corpus_manifests(root: &Path) -> Result<Vec<PathBuf>> {
    let specs = root.join("corpus/examples/specifications");
    let mut found = Vec::new();
    for entry in fs::read_dir(&specs).wrap_err_with(|| format!("reading {}", specs.display()))? {
        let dir = entry?.path();
        let man = dir.join("manifest.json");
        if man.is_file() {
            found.push(man);
        }
    }

    // by directory name, as Python sorts paths by component
    found.sort_by(|a, b| a.parent().cmp(&b.parent()));
    Ok(found)
}

/// The regression fixtures' manifest, whose paths are relative to the repo
pub fn regress_manifest(root: &Path) -> PathBuf {
    root.join("specs/regress/manifest.json")
}

/// Every corpus model and regression fixture, by cfg path
#[derive(Debug)]
pub struct Catalog {
    /// Each model by its manifest cfg path
    pub models: BTreeMap<String, ManifestModel>,
    /// The regression fixtures' cfg paths, in manifest order
    pub fixtures: Vec<String>,
}

impl Catalog {
    /// Loads the corpus manifests (paths under `corpus/examples`) and the regression
    /// fixtures (paths under the repo); a cfg listed twice is an error
    pub fn load(root: &Path) -> Result<Self> {
        let ex = root.join("corpus/examples");
        let mut models = BTreeMap::new();
        let mut add = |m: ManifestModel| -> Result<()> {
            let key = m.cfg_path.clone();
            if models.insert(key.clone(), m).is_some() {
                bail!("{key} is listed by two manifests");
            }

            Ok(())
        };

        for man in corpus_manifests(root)? {
            for m in load_manifest(&ex, &man)? {
                add(m)?;
            }
        }

        let fixtures = load_manifest(root, &regress_manifest(root))?;
        let names = fixtures.iter().map(|m| m.cfg_path.clone()).collect();
        for m in fixtures {
            add(m)?;
        }

        Ok(Self {
            models,
            fixtures: names,
        })
    }

    /// The model for a cfg path
    pub fn get(&self, cfg: &str) -> Result<&ManifestModel> {
        self.models
            .get(cfg)
            .ok_or_else(|| eyre!("{cfg} is in no manifest"))
    }
}

/// The rows of a TSV file after its header, split on tabs
pub fn read_tsv(path: &Path) -> Result<Vec<Vec<String>>> {
    let text = fs::read_to_string(path).wrap_err_with(|| format!("reading {}", path.display()))?;
    Ok(py_splitlines(&text)
        .into_iter()
        .skip(1)
        .map(|l| l.split('\t').map(str::to_string).collect())
        .collect())
}

/// Writes `lines` (a header first) to `path`, one per line
pub fn write_lines(path: &Path, lines: &[String]) -> Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }

    let mut text = lines.join("\n");
    text.push('\n');
    fs::write(path, text).wrap_err_with(|| format!("writing {}", path.display()))
}

/// Prints `line` and flushes, so rows show up as they finish
pub fn say(line: &str) {
    let mut out = io::stdout().lock();
    // a closed stdout (a pipe to `head`) must not stop a run whose results go to files
    let _ = writeln!(out, "{line}");
    let _ = out.flush();
}

/// Copies `from` to `to`, naming both on failure
pub fn copy(from: &Path, to: &Path) -> Result<()> {
    fs::copy(from, to)
        .wrap_err_with(|| format!("copying {} to {}", from.display(), to.display()))?;
    Ok(())
}

/// The size of `path` in bytes
pub fn file_size(path: &Path) -> Result<u64> {
    Ok(fs::metadata(path)
        .wrap_err_with(|| format!("reading {}", path.display()))?
        .len())
}

/// Whether a check's `error.kind`, with the `error.site` of an integer error, is an evaluation
/// error on computing the initial states or checking one
pub(crate) fn raised_in_init(kind: &str, site: Option<&str>) -> bool {
    match kind {
        "init_evaluation" | "view_evaluation" | "possible_evaluation" => true,
        "int_overflow" | "int_error" => site == Some("init"),
        _ => false,
    }
}
