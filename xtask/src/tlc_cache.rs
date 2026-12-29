//! Content-addressed store of finished TLC oracle runs, shared by every worktree on a machine
//!
//! An oracle run is described once, as an [`OracleInvocation`], which both builds the `java`
//! command and computes the run's key, so the key cannot miss an input the command uses. The
//! key is the SHA-256 of:
//!
//! - this store's schema version and the `java -version` text,
//! - every JVM option and TLC option, in order (except temporary output paths),
//! - each classpath jar and its transitive manifest class path, plus Java overrides,
//!   services, standard resources and modules in classpath and library directories,
//! - the config's file name and the bytes of every file TLC could load by that name (in
//!   the run's directory and in each library directory), and the root module's name,
//! - every file in the directory TLC runs in (the spec's own modules, configs and data),
//! - the environment the JVM gets: every variable when it is pinned
//!   ([`ModelEnv::Exactly`]), else the variables that change JVM options or the locale.
//!
//! Only contents matter for ordinary models, so the same model in another
//! checkout or on another machine hits the same entry; a served run's output still names
//! the paths of the run that produced it. A run is never cached when a module, its config
//! or a file beside it names an operator that runs a command, reads a file or writes one
//! (`IOExec` and its variants, every `*Serialize` and `*Deserialize`, the CSV readers and
//! writers, TLC's built-in trace modules), or `IOEnv` with an inherited environment: a
//! served run would skip the effect, and what it reads is outside the key. The
//! CommunityModules that define those operators (`IOUtils`, `Json`, `CSV`, `CBOR`, `SVG`)
//! do not count when their text is the one this checkout carries. Nor is a run cached when
//! TLC cannot find its config in the places the key reads or JVM environment options can
//! redirect lookup. Only literal `TLCGet("level")` reads are reusable: other arguments
//! can expose JVM properties, the installation or the clock.
//! The TLC options that read or write other files (`-recover`, `-loadTrace`, `-dump`, `-dumpTrace`, `-userFile`) are
//! refused as raw flags. A disposable print file is captured as part of the result. The key is computed again after
//! a live run, and a run whose inputs changed meanwhile is not stored. A key that cannot
//! be computed (an unreadable file, a missing run directory) makes the run live and
//! unstored, with a warning. A model that draws from TLC's random seed or the clock gets
//! the draw its stored run made, which a live run could have made. Trace validation
//! excludes such runs from both reads and writes through its acceptance predicate.
//!
//! Jars and classpath directories are read once per process while their size, inode and
//! times stay the same; one rewritten in place to the same size within a clock tick of the
//! last read is not seen until the next process.
//!
//! Only runs that ended with one of TLC's own verdict exit codes are stored: a timeout, a
//! JVM crash or kill, `ERROR_SYSTEM` (153, out of memory and the like) and TLC's catch-all
//! 255 always run live. An entry that does not parse, has another schema version, names
//! another key or jar, or holds a non-verdict exit code is a miss, never a result.
//!
//! The store lives in `WARPSPEC_TLC_CACHE_DIR` when that is set, else in
//! `$XDG_CACHE_HOME/warpspec/tlc-oracle`, else `~/.cache/warpspec/tlc-oracle`. Setting
//! `WARPSPEC_TLC_NO_CACHE=1` removes the old entry before TLC runs. Without a store it runs live.
//! Entries are written to a temporary file in the entry's directory and renamed into
//! place, so concurrent writers of one key leave one whole entry.
//!
//! Timed runs (`tlc run`, `tlc bench`) never use this store

use std::collections::HashMap;
use std::ffi::{OsStr, OsString};
use std::fmt::{self, Write as _};
use std::fs;
use std::io::{self, Cursor, Read as _, Write as _};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::Instant;

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use url::Url;
use zip::ZipArchive;

/// The entry format; a change to the key or the entry bumps it
pub const SCHEMA_VERSION: u32 = 5;

/// The variable naming the store's directory
pub const DIR_VAR: &str = "WARPSPEC_TLC_CACHE_DIR";

/// The variable that, set to `1`, makes every run go to TLC
pub const NO_CACHE_VAR: &str = "WARPSPEC_TLC_NO_CACHE";

/// The exit codes TLC gives a verdict with (`tlc2.output.EC.ExitStatus`): success, the
/// five violations, the three evaluation failures, and the spec, config and state-space
/// errors. `ERROR_SYSTEM` (153) and `ERROR` (255) are left out, as they cover out of
/// memory and other failures of the machine rather than the model
const VERDICT_EXIT_CODES: [i32; 12] = [0, 10, 11, 12, 13, 14, 75, 76, 77, 150, 151, 152];

/// The variables that add JVM options, so they change any run that inherits them; the
/// locale variables (`LANG`, `LC_*`) are keyed too
const JVM_OPTION_VARS: [&str; 3] = ["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"];

/// Operators and modules that run a command or access files in any
/// environment: `IOExec`, `IOEnvExec` and their `Template` forms, every `*Serialize` and
/// `*Deserialize` (`IOUtils`, `Json`, `CBOR`, `SVG`), the CSV readers and writers, and the
/// trace modules in `tla2tools.jar` that read or write a trace file (`_TLCTracePlain` is
/// named by `_TLCTrace`). A served run would skip the command or the write, and what they
/// read is outside the key
const OUTSIDE_EFFECTS: [&str; 14] = [
    "IOExec",
    "IOEnvExec",
    "Serialize",
    "Deserialize",
    "CSVRead",
    "CSVRecords",
    "CSVWrite",
    "_TLCTrace",
    "_TLCActionTrace",
    "_TLCTESpec",
    "_JsonTrace",
    "_CBORTrace",
    "_DotTrace",
    "_TLAPlusCounterExample",
];

/// TLC options that read or write a file the key does not hold, which an oracle run refuses
const REFUSED_TLC_FLAGS: [&str; 8] = [
    "-teSpecOutDir",
    "-config",
    "-metadir",
    "-recover",
    "-loadTrace",
    "-dump",
    "-dumpTrace",
    "-userFile",
];

/// The CommunityModules that define or wrap [`OUTSIDE_EFFECTS`] and `IOEnv`, with the text
/// this checkout carries. A copy that reads as that text only defines them, and a module
/// calling one names it, so such a copy is hashed but not scanned; any other text by one of
/// these names is scanned like every module
const EFFECT_DEFINITIONS: [(&str, &str); 5] = [
    (
        "IOUtils.tla",
        include_str!("../../crates/modules/CommunityModules/IOUtils.tla"),
    ),
    (
        "Json.tla",
        include_str!("../../crates/modules/CommunityModules/Json.tla"),
    ),
    (
        "CSV.tla",
        include_str!("../../crates/modules/CommunityModules/CSV.tla"),
    ),
    (
        "CBOR.tla",
        include_str!("../../crates/modules/CommunityModules/CBOR.tla"),
    ),
    (
        "SVG.tla",
        include_str!("../../crates/modules/CommunityModules/SVG.tla"),
    ),
];

/// Whether an exit code is one of TLC's verdicts
pub fn is_verdict_exit_code(code: i32) -> bool {
    VERDICT_EXIT_CODES.contains(&code)
}

/// Whether stored runs are served
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reads {
    /// A stored run is served instead of running TLC
    Use,
    /// Every run goes to TLC and its result replaces the stored one
    Refresh,
}

/// Where the store lives and whether it is read, from the environment
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CacheSettings {
    /// Use the configured store, with or without reading its previous answers
    Store { dir: PathBuf, reads: Reads },
    /// Run without any store when a refresh has no cache location
    LiveOnly,
}

impl CacheSettings {
    /// The settings this process's environment gives
    pub fn from_env() -> Result<Self> {
        Self::from_vars(|name| std::env::var_os(name))
    }

    /// The settings the variables `var` returns give
    pub fn from_vars(var: impl Fn(&str) -> Option<OsString>) -> Result<Self> {
        let set = |name: &str| var(name).filter(|v| !v.is_empty());
        let reads = match set(NO_CACHE_VAR) {
            None => Reads::Use,
            Some(v) if v == "0" => Reads::Use,
            Some(v) if v == "1" => Reads::Refresh,
            Some(other) => bail!("{NO_CACHE_VAR} must be 0 or 1, not {other:?}"),
        };
        let dir = match set(DIR_VAR) {
            Some(dir) => std::path::absolute(PathBuf::from(dir))
                .wrap_err_with(|| format!("resolving {DIR_VAR}"))?,
            None => {
                let base = match set("XDG_CACHE_HOME").map(PathBuf::from) {
                    Some(xdg) if xdg.is_absolute() => xdg,
                    _ => match set("HOME") {
                        Some(home) => PathBuf::from(home).join(".cache"),
                        None if reads == Reads::Refresh => return Ok(Self::LiveOnly),
                        None => bail!("HOME is not set; set {DIR_VAR}"),
                    },
                };
                base.join("warpspec/tlc-oracle")
            }
        };
        Ok(Self::Store { dir, reads })
    }
}

/// The environment the JVM runs in
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModelEnv {
    /// This process's environment, of which the key holds the locale (any non-empty
    /// [`JVM_OPTION_VARS`] makes the run uncacheable)
    Inherited,
    /// Exactly these variables, a later one of a name winning; the key holds them all
    Exactly(Vec<(OsString, OsString)>),
}

/// A JVM option that cannot change file lookup or load code outside the keyed classpath
#[derive(Clone, Debug)]
pub struct JvmArg(String);

impl JvmArg {
    /// Accept only the memory, collector and TLC settings used by oracle runs
    pub fn parse(arg: &str) -> Result<Self> {
        let memory = arg
            .strip_prefix("-Xmx")
            .or_else(|| arg.strip_prefix("-Xss"))
            .is_some_and(|size| {
                let digits = size
                    .strip_suffix(['k', 'K', 'm', 'M', 'g', 'G', 't', 'T'])
                    .unwrap_or(size);
                !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
            });
        if memory
            || matches!(
                arg,
                "-XX:+UseParallelGC"
                    | "-XX:+UseSerialGC"
                    | "-Dtlc2.tool.impl.Tool.cdot=true"
                    | "-Dtlc2.tool.impl.ModelConfig.nosymmetry=true"
            )
        {
            Ok(Self(arg.to_owned()))
        } else {
            bail!("an oracle run cannot pass JVM option {arg}")
        }
    }
}

/// One TLC oracle run: everything the `java` command is built from
#[derive(Clone, Debug)]
pub struct OracleInvocation {
    /// Java launcher used for both the version probe and the model
    pub java: PathBuf,
    /// JVM options, such as `-Xmx4g` and `-D` properties
    pub jvm: Vec<JvmArg>,
    /// Directories passed as `-DTLA-Library`, searched in order after the spec's own;
    /// a relative one is relative to [`Self::dir`], as for the JVM
    pub library: Vec<PathBuf>,
    /// Classpath entries in order: `tla2tools.jar` first, then other jars and directories;
    /// a relative one is relative to [`Self::dir`], as for the JVM
    pub classpath: Vec<PathBuf>,
    /// TLC's options in order; exactly one is [`TlcArg::Config`]
    pub tlc: Vec<TlcArg>,
    /// The directory TLC runs in, which holds the root module
    pub dir: PathBuf,
    /// The root module's plain file name in `dir`, as TLC is given it
    pub spec: String,
    pub env: ModelEnv,
}

/// One TLC option of an [`OracleInvocation`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TlcArg {
    TraceDriver([u8; 32]),
    /// An option or its value, as given; the key holds it as written
    Flag(String),
    /// `-config` and the model config, absolute or relative to the run's directory, with
    /// or without `.cfg` as TLC takes it; the key holds the config's file name and bytes
    Config(PathBuf),
    /// `-metadir` and TLC's state directory, whose path the key leaves out
    Metadir(PathBuf),
    /// A disposable directory for trace explorer output, never a requested artifact
    TraceScratch(PathBuf),
    /// A disposable file for the ordered Print and PrintT output kept with the verdict
    PrintScratch(PathBuf),
}

impl TlcArg {
    /// Each of `flags` as a [`TlcArg::Flag`]
    pub fn flags<'a>(flags: impl IntoIterator<Item = &'a str>) -> impl Iterator<Item = Self> {
        flags.into_iter().map(|f| Self::Flag(f.to_owned()))
    }
}

impl OracleInvocation {
    /// The model config TLC reads
    pub fn config(&self) -> Result<&Path> {
        let mut configs = self.tlc.iter().filter_map(|a| match a {
            TlcArg::Config(c) => Some(c.as_path()),
            _ => None,
        });
        match (configs.next(), configs.next()) {
            (Some(config), None) => Ok(config),
            _ => bail!("an oracle run needs exactly one -config"),
        }
    }

    /// TLC's state directory, when the run names one
    pub fn metadir(&self) -> Option<&Path> {
        self.tlc.iter().find_map(|a| match a {
            TlcArg::Metadir(m) => Some(m.as_path()),
            _ => None,
        })
    }

    /// Refuses a run TLC would read differently from its key: no single config, a root
    /// module that is not a plain file name in the run's directory, a TLC option that
    /// reads or writes other files, or a JVM option that sets the classpath or library
    fn check(&self) -> Result<()> {
        self.config()?;
        check_plain_name("root module", &self.spec)?;
        for arg in &self.tlc {
            if let TlcArg::Flag(flag) = arg
                && (REFUSED_TLC_FLAGS
                    .iter()
                    .any(|option| flag.eq_ignore_ascii_case(option))
                    || flag
                        .split(',')
                        .any(|part| part.trim().to_ascii_lowercase().starts_with("file=")))
            {
                bail!("an oracle run cannot pass TLC {flag}");
            }
        }
        Ok(())
    }

    /// `path` as the JVM, running in [`Self::dir`], resolves it
    fn resolve(&self, path: &Path) -> PathBuf {
        self.dir.join(path)
    }

    pub(crate) fn java_command(&self) -> Result<Command> {
        self.check()?;
        let mut cmd = Command::new(&self.java);
        if let ModelEnv::Exactly(vars) = &self.env {
            cmd.env_clear().envs(vars.iter().map(|(k, v)| (k, v)));
        }
        cmd.current_dir(&self.dir)
            .args(self.jvm.iter().map(|arg| &arg.0));
        if !self.library.is_empty() {
            let mut arg = OsString::from("-DTLA-Library=");
            arg.push(
                std::env::join_paths(&self.library)
                    .wrap_err("a library directory holds the path separator")?,
            );
            cmd.arg(arg);
        }
        cmd.arg("-cp").arg(
            std::env::join_paths(&self.classpath)
                .wrap_err("a classpath entry holds the path separator")?,
        );
        Ok(cmd)
    }

    /// The `java` command for this run
    pub fn command(&self) -> Result<Command> {
        let mut cmd = self.java_command()?;
        cmd.arg(
            if self
                .tlc
                .iter()
                .any(|arg| matches!(arg, TlcArg::TraceDriver(_)))
            {
                "TraceValidateDriver"
            } else {
                "tlc2.TLC"
            },
        );
        for arg in &self.tlc {
            match arg {
                TlcArg::TraceDriver(_) => continue,
                TlcArg::Flag(flag) => cmd.arg(flag),
                TlcArg::Config(config) => cmd.arg("-config").arg(config),
                TlcArg::PrintScratch(path) => cmd.arg("-userFile").arg(path),
                TlcArg::TraceScratch(path) => cmd.arg("-teSpecOutDir").arg(path),
                TlcArg::Metadir(metadir) => cmd.arg("-metadir").arg(metadir),
            };
        }
        cmd.arg(&self.spec);
        Ok(cmd)
    }
}

/// A run's address in the store
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheKey {
    hex: String,
    tlc_jar_sha256: String,
}

impl CacheKey {
    /// The key as lowercase hex
    pub fn as_hex(&self) -> &str {
        &self.hex
    }
}

/// Whether a run may be stored
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Keyed {
    Cacheable(CacheKey),
    /// The run reads something the key cannot hold; the reason says what
    Uncacheable(String),
}

/// What a live run of TLC ended with
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiveRun {
    Exited {
        /// The exit code, or `None` when a signal ended the JVM
        exit_code: Option<i32>,
        stdout: String,
        stderr: String,
    },
    /// The run passed its time limit, with the output it had printed when that is known
    TimedOut { stdout: String },
}

/// A run that ended with an exit code, live or stored
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlcOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    /// Output captured by a print scratch file, separate from TLC diagnostics
    pub prints: Option<String>,
    /// How long the live run took
    pub elapsed_ms: u64,
}

impl TlcOutput {
    /// Standard output then standard error, as `util::Captured::both` joins them
    pub fn both(&self) -> String {
        format!("{}{}", self.stdout, self.stderr)
    }
}

/// How a run ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Exited(TlcOutput),
    /// A signal ended the JVM, which no entry stores
    Killed {
        stdout: String,
        stderr: String,
    },
    TimedOut {
        stdout: String,
    },
}

/// Where a run's outcome came from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Store,
    Live,
}

/// A run's outcome and where it came from
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Served {
    pub outcome: Outcome,
    pub source: Source,
}

/// The stored form of a run
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    schema_version: u32,
    key: String,
    tlc_jar_sha256: String,
    exit_code: i32,
    stdout: String,
    stderr: String,
    prints: Option<String>,
    elapsed_ms: u64,
}

/// A file's identity, so a digest computed earlier in this process is reused only for the
/// same file unchanged; the change time moves on every write, unlike the modification time
/// a copy can set back
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Stamp {
    dev: u64,
    ino: u64,
    len: u64,
    mtime: i64,
    mtime_nsec: i64,
    ctime: i64,
    ctime_nsec: i64,
}

impl Stamp {
    fn of(meta: &fs::Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            len: meta.len(),
            mtime: meta.mtime(),
            mtime_nsec: meta.mtime_nsec(),
            ctime: meta.ctime(),
            ctime_nsec: meta.ctime_nsec(),
        }
    }
}

#[derive(Debug, Default)]
struct Memo {
    /// Jar digests, by path and identity
    jars: HashMap<PathBuf, (Stamp, Jar)>,
    /// Classpath directory digests, by path and whether the environment is inherited,
    /// reused only while the same files are there unchanged
    class_dirs: HashMap<(PathBuf, bool), ClassDir>,
}

#[derive(Clone, Debug)]
pub(crate) struct Jar {
    pub(crate) manifest: JarManifest,
    pub(crate) digest: [u8; 32],
}

impl Jar {
    pub(crate) fn sha256(&self) -> String {
        hex(&self.digest)
    }
}

/// Main-section attributes that identify the TLC build and its local class path
#[derive(Clone, Debug, Default)]
pub(crate) struct JarManifest {
    pub(crate) build: Option<String>,
    pub(crate) revision: Option<String>,
    pub(crate) dependencies: Vec<PathBuf>,
}

impl JarManifest {
    pub(crate) fn read(jar: &Path) -> Result<Self> {
        let bytes = fs::read(jar).wrap_err_with(|| format!("read {}", jar.display()))?;
        Self::parse(jar, &bytes)
    }

    fn parse(jar: &Path, bytes: &[u8]) -> Result<Self> {
        let mut archive = ZipArchive::new(Cursor::new(bytes))
            .wrap_err_with(|| format!("{} is not a valid ZIP archive", jar.display()))?;
        let Some(name) = archive
            .file_names()
            .find(|name| name.eq_ignore_ascii_case("META-INF/MANIFEST.MF"))
            .map(str::to_owned)
        else {
            return Ok(Self::default());
        };
        let mut manifest = Vec::new();
        archive.by_name(&name)?.read_to_end(&mut manifest)?;
        // a continuation can split even a multi-byte UTF-8 character
        let mut headers: Vec<Vec<u8>> = Vec::new();
        let mut remaining = manifest.as_slice();
        while !remaining.is_empty() {
            let end = remaining
                .iter()
                .position(|b| matches!(b, b'\r' | b'\n'))
                .unwrap_or(remaining.len());
            let (line, rest) = remaining.split_at(end);
            remaining = rest
                .strip_prefix(b"\r\n")
                .unwrap_or_else(|| rest.get(1..).unwrap_or_default());
            if line.is_empty() {
                break;
            }
            if let Some(rest) = line.strip_prefix(b" ") {
                headers
                    .last_mut()
                    .ok_or_else(|| eyre!("orphan manifest continuation"))?
                    .extend(rest);
            } else {
                headers.push(line.to_vec());
            }
        }
        let mut result = Self::default();
        let base = Url::from_file_path(std::path::absolute(jar)?)
            .map_err(|_| eyre!("invalid jar path"))?;
        for header in headers {
            let header = std::str::from_utf8(&header)?;
            let Some((name, value)) = header.split_once(": ") else {
                continue;
            };
            if name.eq_ignore_ascii_case("X-Git-Revision") {
                result.revision = Some(value.trim().to_owned());
            } else if name.eq_ignore_ascii_case("X-Git-BuildNumber") {
                result.build = Some(value.trim().to_owned());
            } else if name.eq_ignore_ascii_case("Class-Path") {
                for reference in value.split_ascii_whitespace() {
                    let url = base.join(reference)?;
                    result.dependencies.push(
                        url.to_file_path()
                            .map_err(|_| eyre!("non-local jar dependency {url}"))?,
                    );
                }
            }
        }
        Ok(result)
    }
}

/// What a classpath directory adds to a key
#[derive(Clone, Debug)]
struct ClassDir {
    /// The files hashed, by path below the directory, with their identities when hashed
    files: Vec<(PathBuf, Stamp)>,
    digest: [u8; 32],
    scope: Scope,
}

#[derive(Debug)]
struct Shared {
    entries: Option<PathBuf>,
    java: JavaIdentity,
    memo: Mutex<Memo>,
}

/// `java -version`'s output by the pinned environment it ran under (`None` for the
/// inherited one)
type JvmProbes = HashMap<(PathBuf, Option<Vec<(OsString, OsString)>>), Result<String, String>>;

/// How the JVM a run starts is named in its key
#[derive(Debug, Default)]
struct JavaIdentity {
    /// A fixed name instead of a probe, which only tests set, as they start no JVM
    fixed: Option<String>,
    /// `java -version` run once per environment, as `PATH` or `JAVA_HOME` there picks
    /// the JVM
    probed: Mutex<JvmProbes>,
}

/// The store, cheap to clone and safe to share between threads
#[derive(Clone, Debug)]
pub struct TlcCache {
    shared: Arc<Shared>,
    reads: Reads,
}

impl TlcCache {
    /// The store the environment names
    pub fn from_env() -> Result<Self> {
        Ok(Self::new(CacheSettings::from_env()?))
    }

    /// Build the configured store, probing each Java launcher once per environment
    pub fn new(settings: CacheSettings) -> Self {
        Self::build(settings, JavaIdentity::default())
    }

    fn build(settings: CacheSettings, java: JavaIdentity) -> Self {
        let (entries, reads) = match settings {
            CacheSettings::Store { dir, reads } => {
                (Some(dir.join(format!("v{SCHEMA_VERSION}"))), reads)
            }
            CacheSettings::LiveOnly => (None, Reads::Refresh),
        };
        Self {
            shared: Arc::new(Shared {
                entries,
                java,
                memo: Mutex::default(),
            }),
            reads,
        }
    }

    /// This store with reads set to `reads`
    pub fn with_reads(&self, reads: Reads) -> Self {
        Self {
            shared: Arc::clone(&self.shared),
            reads,
        }
    }

    /// Whether stored runs are served
    pub fn reads(&self) -> Reads {
        self.reads
    }

    /// The entry file for `key`
    fn entry_path(&self, key: &CacheKey) -> PathBuf {
        self.shared
            .entries
            .as_ref()
            .expect("only a configured store has cache keys")
            .join(&key.hex[..2])
            .join(format!("{}.json", key.hex))
    }

    /// Serves `invocation` from the store, else runs it with `live` (given its command) and
    /// stores the outcome when it ended with a TLC verdict that `accept` takes
    pub fn run(
        &self,
        invocation: &OracleInvocation,
        live: impl FnOnce(Command) -> Result<LiveRun>,
        accept: impl Fn(&TlcOutput) -> bool,
    ) -> Result<Served> {
        invocation.check()?;
        let keyed = self.key_or_warn(invocation);
        let key = match &keyed {
            Keyed::Cacheable(key) => Some(key),
            Keyed::Uncacheable(_) => None,
        };
        if self.reads == Reads::Refresh
            && let Some(key) = key
        {
            let path = self.entry_path(key);
            if let Err(e) = fs::remove_file(&path)
                && e.kind() != io::ErrorKind::NotFound
            {
                return Err(e).wrap_err_with(|| format!("invalidating {}", path.display()));
            }
        }
        if self.reads == Reads::Use
            && let Some(key) = key
            && let Some(output) = self.load(key)
            // an entry another caller stored under a looser rule is no answer for this one
            && accept(&output)
        {
            return Ok(Served {
                outcome: Outcome::Exited(output),
                source: Source::Store,
            });
        }

        let started = Instant::now();
        let outcome = match live(invocation.command()?)? {
            LiveRun::Exited {
                exit_code: Some(exit_code),
                stdout,
                stderr,
            } => Outcome::Exited(TlcOutput {
                exit_code,
                stdout,
                stderr,
                prints: invocation
                    .tlc
                    .iter()
                    .rev()
                    .find_map(|arg| match arg {
                        TlcArg::PrintScratch(path) => {
                            Some(fs::read_to_string(invocation.resolve(path)))
                        }
                        _ => None,
                    })
                    .transpose()?,
                elapsed_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
            }),
            LiveRun::Exited {
                exit_code: None,
                stdout,
                stderr,
            } => Outcome::Killed { stdout, stderr },
            LiveRun::TimedOut { stdout } => Outcome::TimedOut { stdout },
        };
        if let (Some(key), Outcome::Exited(output)) = (key, &outcome)
            && is_verdict_exit_code(output.exit_code)
            && accept(output)
        {
            // an input edited while TLC ran would file this result under the old content
            if self.key_or_warn(invocation) != keyed {
                eprintln!(
                    "warning: not storing a TLC run in the oracle cache: its inputs changed while it ran"
                );
            } else if let Err(e) = self.store(key, output) {
                eprintln!("warning: could not store a TLC run in the oracle cache: {e:?}");
            }
        }
        Ok(Served {
            outcome,
            source: Source::Live,
        })
    }

    /// [`Self::key`], with a key that cannot be computed making the run uncacheable
    fn key_or_warn(&self, invocation: &OracleInvocation) -> Keyed {
        self.key(invocation).unwrap_or_else(|e| {
            eprintln!("warning: running TLC without the oracle cache: {e:#}");
            Keyed::Uncacheable(format!("{e:#}"))
        })
    }

    /// The key of `invocation`, or why it has none
    fn key(&self, invocation: &OracleInvocation) -> Result<Keyed> {
        invocation.check()?;
        if self.shared.entries.is_none() {
            return Ok(Keyed::Uncacheable("no cache directory".into()));
        }
        for name in JVM_OPTION_VARS {
            let set = match &invocation.env {
                ModelEnv::Inherited => std::env::var_os(name).is_some_and(|v| !v.is_empty()),
                ModelEnv::Exactly(vars) => vars
                    .iter()
                    .rfind(|(k, _)| k == name)
                    .is_some_and(|(_, v)| !v.is_empty()),
            };
            if set {
                return Ok(Keyed::Uncacheable(format!("{name} can change Java lookup")));
            }
        }
        let mut key = KeyHasher::default();
        let mut scope = Scope::Portable;
        let inherited = invocation.env == ModelEnv::Inherited;

        key.field("schema", SCHEMA_VERSION.to_string().as_bytes());
        key.field("launcher", invocation.java.as_os_str().as_encoded_bytes());
        key.field(
            "java",
            self.java_identity(&invocation.java, &invocation.env)?
                .as_bytes(),
        );
        for arg in &invocation.jvm {
            key.field("jvm", arg.0.as_bytes());
        }

        // URLClassPath canonicalizes explicit entries before resolving their manifests
        let mut pending = Vec::new();
        for path in invocation.classpath.iter().rev() {
            let path = invocation.resolve(path);
            pending.push(match fs::canonicalize(&path) {
                Ok(real) => real,
                Err(e) if e.kind() == io::ErrorKind::NotFound => path,
                Err(e) => return Err(e.into()),
            });
        }
        let tlc_jar = pending
            .last()
            .ok_or_else(|| eyre!("an oracle run's classpath is empty"))?;
        let tlc_jar_sha256 = self.jar(tlc_jar)?.sha256();
        // java searches a jar's manifest dependencies before the next classpath entry
        let mut visited = HashMap::new();
        while let Some(entry) = pending.pop() {
            match fs::metadata(&entry) {
                Ok(meta) if meta.is_dir() => {
                    let dir = self.class_dir(&entry, inherited)?;
                    key.field("classdir", &dir.digest);
                    scope.include(dir.scope);
                }
                Ok(_) => {
                    let index = visited.len();
                    if let Some(previous) = visited.get(&entry) {
                        key.field("repeat", format!("{previous}").as_bytes());
                        continue;
                    }
                    visited.insert(entry.clone(), index);
                    let jar = self.jar(&entry)?;
                    key.field("jar", &jar.digest);
                    pending.extend(jar.manifest.dependencies.into_iter().rev());
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => key.field("missing", b""),
                Err(e) => return Err(e).wrap_err_with(|| format!("reading {}", entry.display())),
            }
        }

        let library: Vec<PathBuf> = invocation
            .library
            .iter()
            .map(|d| invocation.resolve(d))
            .collect();
        for dir in &library {
            key.field("library", b"");
            if !dir.try_exists()? {
                // TLC skips a missing library directory, so only its absence is part of the run
                key.field("missing", b"");
                continue;
            }
            let contents = self.class_dir(dir, inherited)?;
            key.field("library-contents", &contents.digest);
            scope.include(contents.scope);
        }

        for arg in &invocation.tlc {
            match arg {
                TlcArg::TraceDriver(digest) => key.field("trace-driver", digest),
                TlcArg::Flag(flag) => key.field("tlc", flag.as_bytes()),
                TlcArg::PrintScratch(_) => key.field("capture-prints", b""),
                TlcArg::TraceScratch(_) => key.field("trace-scratch", b""),
                TlcArg::Metadir(_) => key.field("metadir", b""),
                TlcArg::Config(config) => {
                    // handleParameters strips one .cfg before MonolithSpecExtractor.getConfig
                    let raw = config
                        .to_str()
                        .ok_or_else(|| eyre!("non-UTF-8 config path"))?;
                    let stem = raw.strip_suffix(".cfg").unwrap_or(raw);
                    let name = if stem.ends_with(".tla") {
                        // the extractor matches the embedded section by the supplied path
                        key.field("embedded-config", stem.as_bytes());
                        PathBuf::from(stem)
                    } else {
                        let name = PathBuf::from(format!("{stem}.cfg"));
                        key.field(
                            "config",
                            name.file_name().unwrap_or_default().as_encoded_bytes(),
                        );
                        name
                    };
                    // TLC looks a relative config up beside the spec, then in the library,
                    // so every file it could load by that name is keyed
                    let candidates = std::iter::once(invocation.resolve(&name)).chain(
                        library
                            .iter()
                            .filter(|_| name.is_relative())
                            .map(|d| d.join(&name)),
                    );
                    let mut found = false;
                    for path in candidates {
                        match fs::read(&path) {
                            Ok(bytes) => {
                                // a config can bind a constant to `IOEnv` or a reader
                                scope.scan(&path, &bytes, inherited);
                                key.field("config-bytes", &bytes);
                                found = true;
                            }
                            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                                key.field("config-missing", b"")
                            }
                            Err(e) => {
                                return Err(e)
                                    .wrap_err_with(|| format!("reading {}", path.display()));
                            }
                        }
                    }
                    if !found {
                        // TLC could still find it on the classpath, which the key does not
                        // search for configs
                        scope.include(Scope::Live(format!(
                            "config {} is in neither the run's directory nor its library",
                            name.display()
                        )));
                    }
                }
            }
        }
        key.field("spec", invocation.spec.as_bytes());

        key.field("dir", b"");
        for (name, bytes) in top_level(&invocation.dir)? {
            // every file here, not only modules, as a config or data file can name a reader
            scope.scan(&invocation.dir.join(&name), &bytes, inherited);
            key.file(&name, &bytes);
        }

        match &invocation.env {
            ModelEnv::Exactly(vars) => {
                key.field("env", b"exactly");
                for (k, v) in vars {
                    key.field("var", k.as_encoded_bytes());
                    key.field("value", v.as_encoded_bytes());
                }
            }
            ModelEnv::Inherited => {
                key.field("env", b"inherited");
                let mut locale: Vec<(OsString, OsString)> = std::env::vars_os()
                    .filter(|(k, _)| k == "LANG" || k.as_encoded_bytes().starts_with(b"LC_"))
                    .collect();
                locale.sort();
                for (k, v) in locale {
                    key.field("locale", k.as_encoded_bytes());
                    key.field("value", v.as_encoded_bytes());
                }
            }
        }

        match scope {
            Scope::Live(why) => return Ok(Keyed::Uncacheable(why)),
            Scope::Portable => {}
        }
        Ok(Keyed::Cacheable(CacheKey {
            hex: hex(&key.0.finalize()),
            tlc_jar_sha256,
        }))
    }

    pub(crate) fn java_identity(&self, java: &Path, env: &ModelEnv) -> Result<String> {
        if let Some(name) = &self.shared.java.fixed {
            return Ok(name.clone());
        }
        let pinned = match env {
            ModelEnv::Inherited => None,
            ModelEnv::Exactly(vars) => Some(vars.clone()),
        };
        let mut probed = self
            .shared
            .java
            .probed
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        probed
            .entry((java.to_owned(), pinned))
            .or_insert_with_key(|(java, pinned)| {
                let mut cmd = Command::new(java);
                if let Some(vars) = pinned {
                    cmd.env_clear().envs(vars.iter().map(|(k, v)| (k, v)));
                }
                let out = cmd
                    .arg("-version")
                    .output()
                    .map_err(|e| format!("running java -version: {e}"))?;
                if !out.status.success() {
                    return Err(format!(
                        "java -version failed: {}",
                        String::from_utf8_lossy(&out.stderr).trim()
                    ));
                }
                Ok(format!(
                    "{}{}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                ))
            })
            .clone()
            .map_err(|e| eyre!("{e}"))
    }

    pub(crate) fn jar(&self, jar: &Path) -> Result<Jar> {
        let stamp =
            Stamp::of(&fs::metadata(jar).wrap_err_with(|| format!("reading {}", jar.display()))?);
        if let Some((seen, contents)) = self.memo().jars.get(jar)
            && *seen == stamp
        {
            return Ok(contents.clone());
        }
        let bytes = fs::read(jar)?;
        let manifest = JarManifest::parse(jar, &bytes)
            .wrap_err_with(|| format!("reading the manifest of {}", jar.display()))?;
        let contents = Jar {
            digest: Sha256::digest(&bytes).into(),
            manifest,
        };
        self.memo()
            .jars
            .insert(jar.to_path_buf(), (stamp, contents.clone()));
        Ok(contents)
    }

    /// Select the suite's Java search root once so a tree without overrides or
    /// module resources does not need another walk for each model
    pub(crate) fn suite_classpath<'a>(&self, root: &'a Path) -> Option<&'a Path> {
        // on an unreadable tree keep the original search path and let keying fail live
        match self.class_dir(root, false) {
            Ok(dir) if dir.files.is_empty() => None,
            _ => Some(root),
        }
    }

    fn class_dir(&self, dir: &Path, inherited: bool) -> Result<ClassDir> {
        // what java loads from a directory: classes, service and module resources, and
        // modules at its root
        let loaded = |rel: &Path| {
            rel.extension().is_some_and(|x| x == "class")
                || rel.starts_with("META-INF")
                || rel.starts_with("tla2sany")
                || (rel.parent() == Some(Path::new(""))
                    && rel.extension().is_some_and(|x| x == "tla"))
        };
        // java follows symlinks, so a directory two links reach is loaded under both
        // paths; only a directory inside itself is cut, which ends a loop
        fn walk(
            d: &Path,
            root: &Path,
            loaded: &dyn Fn(&Path) -> bool,
            ancestors: &mut Vec<PathBuf>,
            files: &mut Vec<(PathBuf, Stamp)>,
        ) -> Result<()> {
            // a parallel TLC run can remove its state directory after the parent listed it
            let (real, entries) =
                match fs::canonicalize(d).and_then(|real| Ok((real, fs::read_dir(d)?))) {
                    Ok(pair) => pair,
                    Err(e) if d != root && e.kind() == io::ErrorKind::NotFound => return Ok(()),
                    Err(e) => return Err(e).wrap_err_with(|| format!("reading {}", d.display())),
                };
            if ancestors.contains(&real) {
                return Ok(());
            }
            ancestors.push(real);
            for e in entries {
                let p = e?.path();
                let meta = match fs::metadata(&p) {
                    Ok(meta) => meta,
                    // a dangling link is nothing java can load
                    Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                    Err(e) => return Err(e).wrap_err_with(|| format!("reading {}", p.display())),
                };
                if meta.is_dir() {
                    walk(&p, root, loaded, ancestors, files)?;
                } else if let Ok(rel) = p.strip_prefix(root)
                    && loaded(rel)
                {
                    files.push((rel.to_path_buf(), Stamp::of(&meta)));
                }
            }
            ancestors.pop();
            Ok(())
        }
        let mut files = Vec::new();
        walk(dir, dir, &loaded, &mut Vec::new(), &mut files)?;
        files.sort_by(|a, b| a.0.cmp(&b.0));

        // verify the file identities before reusing a directory digest
        let memo_key = (dir.to_path_buf(), inherited);
        if let Some(seen) = self.memo().class_dirs.get(&memo_key)
            && seen.files == files
        {
            return Ok(seen.clone());
        }
        let mut key = KeyHasher::default();
        let mut scope = Scope::Portable;
        for (rel, _) in &files {
            let path = dir.join(rel);
            let bytes = fs::read(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
            if rel.extension().is_some_and(|x| x == "tla") {
                scope.scan(&path, &bytes, inherited);
            }
            key.file(rel.as_os_str(), &bytes);
        }
        let seen = ClassDir {
            files,
            digest: key.0.finalize().into(),
            scope,
        };
        self.memo().class_dirs.insert(memo_key, seen.clone());
        Ok(seen)
    }

    fn memo(&self) -> std::sync::MutexGuard<'_, Memo> {
        // the memo only caches digests, so one a panicking thread left is still sound
        self.shared
            .memo
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// The stored run for `key`, or `None` when there is none or it is unusable
    fn load(&self, key: &CacheKey) -> Option<TlcOutput> {
        let path = self.entry_path(key);
        let bytes = match fs::read(&path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return None,
            Err(e) => {
                eprintln!(
                    "warning: ignoring TLC oracle cache entry {}: {e}",
                    path.display()
                );
                return None;
            }
        };
        match parse_entry(&bytes, key) {
            Ok(output) => Some(output),
            Err(why) => {
                eprintln!(
                    "warning: ignoring TLC oracle cache entry {}: {why}",
                    path.display()
                );
                None
            }
        }
    }

    /// Writes `output` as `key`'s entry, replacing any entry there in one rename
    fn store(&self, key: &CacheKey, output: &TlcOutput) -> Result<()> {
        let path = self.entry_path(key);
        let dir = path.parent().expect("an entry path has a parent");
        fs::create_dir_all(dir).wrap_err_with(|| format!("creating {}", dir.display()))?;
        let entry = Entry {
            schema_version: SCHEMA_VERSION,
            key: key.hex.clone(),
            tlc_jar_sha256: key.tlc_jar_sha256.clone(),
            exit_code: output.exit_code,
            stdout: output.stdout.clone(),
            stderr: output.stderr.clone(),
            prints: output.prints.clone(),
            elapsed_ms: output.elapsed_ms,
        };
        let mut tmp = tempfile::NamedTempFile::new_in(dir)
            .wrap_err_with(|| format!("creating a temporary file in {}", dir.display()))?;
        let mut writer = io::BufWriter::new(&mut tmp);
        serde_json::to_writer(&mut writer, &entry)?;
        writer.flush()?;
        drop(writer);
        tmp.as_file_mut().sync_all()?;
        tmp.persist(&path)
            .map_err(|e| e.error)
            .wrap_err_with(|| format!("renaming into {}", path.display()))?;
        Ok(())
    }
}

/// Parses an entry's bytes into the run it stores, refusing anything that is not a whole
/// entry of this schema for `key`
fn parse_entry(bytes: &[u8], key: &CacheKey) -> Result<TlcOutput, String> {
    let entry: Entry = serde_json::from_slice(bytes).map_err(|e| format!("unreadable: {e}"))?;
    if entry.schema_version != SCHEMA_VERSION {
        return Err(format!("schema version {}", entry.schema_version));
    }
    if entry.key != key.hex {
        return Err(format!("it names key {}", entry.key));
    }
    if entry.tlc_jar_sha256 != key.tlc_jar_sha256 {
        return Err(format!("it names jar {}", entry.tlc_jar_sha256));
    }
    if !is_verdict_exit_code(entry.exit_code) {
        return Err(format!("exit code {} is no TLC verdict", entry.exit_code));
    }
    Ok(TlcOutput {
        exit_code: entry.exit_code,
        stdout: entry.stdout,
        stderr: entry.stderr,
        prints: entry.prints,
        elapsed_ms: entry.elapsed_ms,
    })
}

/// A key's fields, each framed by its tag and length so no two field lists hash alike
#[derive(Default)]
struct KeyHasher(Sha256);

impl KeyHasher {
    fn field(&mut self, tag: &str, bytes: &[u8]) {
        for part in [tag.as_bytes(), bytes] {
            self.0.update((part.len() as u64).to_le_bytes());
            self.0.update(part);
        }
    }

    fn file(&mut self, name: &OsStr, bytes: &[u8]) {
        self.field("name", name.as_encoded_bytes());
        self.field("sha256", &Sha256::digest(bytes));
    }
}

/// The regular files directly in `dir`, sorted by name, with
/// their bytes
fn top_level(dir: &Path) -> Result<Vec<(OsString, Vec<u8>)>> {
    let entries = fs::read_dir(dir).wrap_err_with(|| format!("reading {}", dir.display()))?;
    let mut files = Vec::new();
    for e in entries {
        let e = e?;
        let name = e.file_name();
        // `metadata` follows a symlink, as TLC opening the file does
        if fs::metadata(e.path()).is_ok_and(|m| m.is_file()) {
            files.push(name);
        }
    }
    files.sort();
    files
        .into_iter()
        .map(|name| {
            let path = dir.join(&name);
            let bytes = fs::read(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
            Ok((name, bytes))
        })
        .collect()
}

/// The operator a text names whose effect the key cannot hold: one of [`OUTSIDE_EFFECTS`]
/// always, non-level TLCGet calls, and `IOEnv` with an inherited environment
fn outside_reader(text: &[u8], inherited: bool) -> Option<&'static str> {
    // only the exact level read used by trace wrappers is known not to observe JVM
    // properties. A computed argument, alias or second call must still force a live run
    if text
        .windows(b"TLCGet".len())
        .enumerate()
        .any(|(i, name)| name == b"TLCGet" && !text[i..].starts_with(br#"TLCGet("level")"#))
    {
        return Some("TLCGet");
    }
    let has = |needle: &[u8]| text.windows(needle.len()).any(|w| w == needle);
    OUTSIDE_EFFECTS
        .into_iter()
        .find(|op| has(op.as_bytes()))
        .or_else(|| (inherited && has(b"IOEnv")).then_some("IOEnv"))
}

/// Where a model's result can be reused
#[derive(Clone, Debug)]
enum Scope {
    Portable,
    Live(String),
}

impl Scope {
    fn include(&mut self, other: Self) {
        if matches!(self, Self::Portable) {
            *self = other;
        }
    }

    fn scan(&mut self, module: &Path, text: &[u8], inherited: bool) {
        if matches!(self, Self::Live(_)) || is_effect_definition(module, text) {
            return;
        }
        if let Some(op) = outside_reader(text, inherited) {
            *self = Self::Live(format!("{} calls {op}", module.display()));
        }
    }
}

/// Whether `module` is one of [`EFFECT_DEFINITIONS`] with the text this checkout carries
fn is_effect_definition(module: &Path, text: &[u8]) -> bool {
    let Some(name) = module.file_name() else {
        return false;
    };
    let Ok(text) = std::str::from_utf8(text) else {
        return false;
    };
    EFFECT_DEFINITIONS
        .iter()
        .any(|(n, builtin)| name == *n && warpspec_syntax::same_module_text(text, builtin))
}

/// Refuses a name that is not a plain file name
fn check_plain_name(what: &str, name: &str) -> Result<()> {
    let plain = !name.is_empty()
        && name != "."
        && name != ".."
        && !name.contains('/')
        && !name.contains('\0');
    if !plain {
        bail!("{what} {name:?} is not a plain file name");
    }
    Ok(())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

impl fmt::Display for CacheKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.hex)
    }
}

/// The command line `cmd` runs, for a log header
pub fn command_line(cmd: &Command) -> String {
    std::iter::once(cmd.get_program())
        .chain(cmd.get_args())
        .map(|a| a.to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::*;

    fn jar_bytes(manifest: &str) -> Vec<u8> {
        use zip::{ZipWriter, write::SimpleFileOptions};
        let mut jar = ZipWriter::new(Cursor::new(Vec::new()));
        jar.start_file("META-INF/MANIFEST.MF", SimpleFileOptions::default())
            .unwrap();
        jar.write_all(manifest.as_bytes()).unwrap();
        jar.finish().unwrap().into_inner()
    }

    #[test]
    fn one_manifest_supplies_revision_and_class_path() {
        use zip::{ZipWriter, write::SimpleFileOptions};
        for newline in ["\r\n", "\n", "\r"] {
            let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
            zip.start_file("meta-inf/Manifest.Mf", SimpleFileOptions::default())
                .unwrap();
            write!(
                zip,
                "x-GIT-revision: abc{newline} def{newline}cLaSs-PaTh: caf"
            )
            .unwrap();
            zip.write_all(&[0xc3]).unwrap();
            zip.write_all(newline.as_bytes()).unwrap();
            zip.write_all(
                b" \xa9.jar\n\nName: other\nX-Git-Revision: wrong\nClass-Path: wrong.jar\n",
            )
            .unwrap();
            let bytes = zip.finish().unwrap().into_inner();
            let manifest = JarManifest::parse(Path::new("/tools/tlc.jar"), &bytes).unwrap();
            assert_eq!(manifest.revision.as_deref(), Some("abcdef"));
            assert_eq!(manifest.dependencies, [PathBuf::from("/tools/café.jar")]);
        }
    }

    /// A model in a directory of its own, with a jar and a library directory
    struct Fixture {
        tmp: tempfile::TempDir,
    }

    impl Fixture {
        fn new() -> Self {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path();
            for d in ["spec", "lib", "tools", "store"] {
                fs::create_dir_all(root.join(d)).unwrap();
            }
            fs::write(
                root.join("tools/tla2tools.jar"),
                jar_bytes("Manifest-Version: 1.0\r\n\r\n"),
            )
            .unwrap();
            fs::write(
                root.join("tools/deps.jar"),
                jar_bytes("Manifest-Version: 1.0\n\n"),
            )
            .unwrap();
            fs::write(
                root.join("spec/Spec.tla"),
                "---- MODULE Spec ----\nEXTENDS Helper\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            )
            .unwrap();
            fs::write(
                root.join("spec/Helper.tla"),
                "---- MODULE Helper ----\n====\n",
            )
            .unwrap();
            fs::write(root.join("spec/Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
            fs::write(root.join("lib/Lib.tla"), "---- MODULE Lib ----\n====\n").unwrap();
            Self { tmp }
        }

        fn path(&self, rel: &str) -> PathBuf {
            self.tmp.path().join(rel)
        }

        fn invocation(&self) -> OracleInvocation {
            OracleInvocation {
                java: "java".into(),
                jvm: vec![
                    JvmArg::parse("-Xmx1g").unwrap(),
                    JvmArg::parse("-Dtlc2.tool.impl.Tool.cdot=true").unwrap(),
                ],
                library: vec![self.path("lib")],
                classpath: vec![
                    self.path("tools/tla2tools.jar"),
                    self.path("tools/deps.jar"),
                ],
                tlc: vec![
                    TlcArg::Flag("-workers".into()),
                    TlcArg::Flag("1".into()),
                    TlcArg::Flag("-deadlock".into()),
                    TlcArg::Metadir(self.path("meta")),
                    TlcArg::Config("Spec.cfg".into()),
                ],
                dir: self.path("spec"),
                spec: "Spec.tla".into(),
                env: ModelEnv::Exactly(vec![("PATH".into(), "/usr/bin".into())]),
            }
        }

        fn cache(&self, reads: Reads) -> TlcCache {
            with_java(self.path("store"), reads, "openjdk 21")
        }
    }

    /// A store that names its JVM `java` and starts none
    fn with_java(dir: PathBuf, reads: Reads, java: &str) -> TlcCache {
        TlcCache::build(
            CacheSettings::Store { dir, reads },
            JavaIdentity {
                fixed: Some(java.to_owned()),
                probed: Mutex::default(),
            },
        )
    }

    fn key(cache: &TlcCache, invocation: &OracleInvocation) -> CacheKey {
        match cache.key(invocation).unwrap() {
            Keyed::Cacheable(key) => key,
            Keyed::Uncacheable(why) => panic!("uncacheable: {why}"),
        }
    }

    fn exited(code: i32, stdout: &str) -> LiveRun {
        LiveRun::Exited {
            exit_code: Some(code),
            stdout: stdout.into(),
            stderr: "a warning\n".into(),
        }
    }

    /// Runs `invocation`, counting live runs, with `live` as the live outcome
    fn run_counted(
        cache: &TlcCache,
        invocation: &OracleInvocation,
        calls: &AtomicUsize,
        live: LiveRun,
    ) -> Served {
        cache
            .run(
                invocation,
                |_| {
                    calls.fetch_add(1, Ordering::SeqCst);
                    Ok(live)
                },
                |_| true,
            )
            .unwrap()
    }

    fn exited_output(served: &Served) -> &TlcOutput {
        match &served.outcome {
            Outcome::Exited(output) => output,
            other => panic!("not exited: {other:?}"),
        }
    }

    #[test]
    fn a_stored_run_is_served_without_running_tlc_again() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let calls = AtomicUsize::new(0);

        let first = cache
            .run(
                &inv,
                |cmd| {
                    calls.fetch_add(1, Ordering::SeqCst);
                    assert_eq!(cmd.get_current_dir(), Some(fx.path("spec").as_path()));
                    Ok(exited(12, "Error: Invariant Inv is violated.\n"))
                },
                |_| true,
            )
            .unwrap();
        assert_eq!(first.source, Source::Live);
        assert_eq!(calls.load(Ordering::SeqCst), 1);

        let second = run_counted(&cache, &inv, &calls, exited(0, "wrong"));
        assert_eq!(second.source, Source::Store);
        assert_eq!(calls.load(Ordering::SeqCst), 1, "a hit must not run TLC");
        let (a, b) = (exited_output(&first), exited_output(&second));
        assert_eq!(b.exit_code, 12);
        assert_eq!(b.stdout, "Error: Invariant Inv is violated.\n");
        assert_eq!(b.stderr, "a warning\n");
        assert_eq!(a, b);
    }

    #[test]
    fn every_input_of_the_run_changes_the_key() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let base = key(&cache, &fx.invocation());
        assert_eq!(base.as_hex().len(), 64);
        assert_eq!(
            key(&cache, &fx.invocation()),
            base,
            "the key is deterministic"
        );

        let mut seen = vec![base.clone()];
        let mut differs = |what: &str, k: CacheKey| {
            assert!(!seen.contains(&k), "{what} did not change the key");
            seen.push(k);
        };

        // each edit is undone after, so only that one input differs from the base
        let edit = |rel: &str, text: &[u8], f: &mut dyn FnMut()| {
            let path = fx.path(rel);
            let old = fs::read(&path).ok();
            fs::write(&path, text).unwrap();
            f();
            match old {
                Some(old) => fs::write(&path, old).unwrap(),
                None => fs::remove_file(&path).unwrap(),
            }
        };
        edit(
            "spec/Spec.tla",
            b"---- MODULE Spec ----\n====\n",
            &mut || differs("the root module", key(&cache, &fx.invocation())),
        );
        edit(
            "spec/Spec.cfg",
            b"INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            &mut || differs("the config", key(&cache, &fx.invocation())),
        );
        edit(
            "spec/Helper.tla",
            b"---- MODULE Helper ----\nX == 1\n====\n",
            &mut || differs("a sibling module", key(&cache, &fx.invocation())),
        );
        edit("spec/New.tla", b"---- MODULE New ----\n====\n", &mut || {
            differs("a new sibling module", key(&cache, &fx.invocation()))
        });
        edit("spec/data.json", b"[1]", &mut || {
            differs("a data file beside the spec", key(&cache, &fx.invocation()))
        });
        edit(
            "lib/Lib.tla",
            b"---- MODULE Lib ----\nY == 2\n====\n",
            &mut || differs("a library module", key(&cache, &fx.invocation())),
        );
        edit(
            "tools/tla2tools.jar",
            &jar_bytes("Main-Class: Main\n"),
            &mut || differs("tla2tools.jar", key(&cache, &fx.invocation())),
        );
        edit(
            "tools/deps.jar",
            &jar_bytes("Main-Class: Other\n"),
            &mut || differs("the CommunityModules jar", key(&cache, &fx.invocation())),
        );

        let mut inv = fx.invocation();
        inv.tlc.push(TlcArg::Flag("-continue".into()));
        differs("a TLC flag", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.tlc[1] = TlcArg::Flag("2".into());
        differs("the worker count", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.jvm
            .push(JvmArg::parse("-Dtlc2.tool.impl.ModelConfig.nosymmetry=true").unwrap());
        differs("a -D property", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.env = ModelEnv::Exactly(vec![("PATH".into(), "/bin".into())]);
        differs("the pinned environment", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.library.clear();
        differs("the library path", key(&cache, &inv));
        let other_jvm = with_java(fx.path("store"), Reads::Use, "openjdk 17");
        differs("the JVM", key(&other_jvm, &fx.invocation()));

        // what TLC does not read leaves the key alone
        let mut inv = fx.invocation();
        inv.tlc[3] = TlcArg::Metadir(fx.path("elsewhere"));
        assert_eq!(key(&cache, &inv), base, "the -metadir path is not an input");
        let mut inv = fx.invocation();
        inv.tlc.swap(2, 4);
        differs("the order of TLC's options", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.tlc.push(TlcArg::Config("Other.cfg".into()));
        assert!(cache.key(&inv).is_err(), "two configs");
        inv.tlc.retain(|a| !matches!(a, TlcArg::Config(_)));
        assert!(cache.key(&inv).is_err(), "no config");
        // paths the JVM resolves against the run's directory are read there too
        let mut inv = fx.invocation();
        inv.classpath = vec!["../tools/tla2tools.jar".into(), "../tools/deps.jar".into()];
        inv.library = vec!["../lib".into()];
        assert_eq!(
            key(&cache, &inv),
            base,
            "relative paths name the same files"
        );
        fs::write(
            fx.path("lib/Lib.tla"),
            b"---- MODULE Lib ----\nZ == 3\n====\n",
        )
        .unwrap();
        assert_ne!(
            key(&cache, &inv),
            base,
            "a relative library directory is read"
        );
    }

    #[test]
    fn the_config_is_found_where_tlc_looks_for_it() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let base = key(&cache, &fx.invocation());

        // TLC adds `.cfg` to a config named without it
        let mut inv = fx.invocation();
        inv.tlc[4] = TlcArg::Config("Spec".into());
        assert_eq!(key(&cache, &inv), base);
        inv.tlc[4] = TlcArg::Config(fx.path("spec/Spec.cfg"));
        let absolute = key(&cache, &inv);
        inv.tlc[4] = TlcArg::Config(fx.path("spec/Spec"));
        assert_eq!(
            key(&cache, &inv),
            absolute,
            "an absolute config without .cfg"
        );
        fs::write(
            fx.path("spec/Spec.cfg"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        assert_ne!(
            key(&cache, &inv),
            absolute,
            "the config it adds .cfg to is read"
        );

        // a config TLC finds in a library directory is keyed by its bytes
        fs::write(fx.path("lib/Shared.cfg"), "INIT Init\nNEXT Next\n").unwrap();
        let mut inv = fx.invocation();
        inv.tlc[4] = TlcArg::Config("Shared.cfg".into());
        let shared = key(&cache, &inv);
        fs::write(
            fx.path("lib/Shared.cfg"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        assert_ne!(key(&cache, &inv), shared, "an edited library config");

        // one TLC would have to find elsewhere is not cached
        inv.tlc[4] = TlcArg::Config("Nowhere.cfg".into());
        assert!(matches!(
            cache.key(&inv).unwrap(),
            Keyed::Uncacheable(why) if why.contains("Nowhere.cfg")
        ));
    }

    #[test]
    fn a_missing_run_directory_or_a_file_option_runs_tlc_without_the_store() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let mut inv = fx.invocation();
        inv.dir = fx.path("gone");
        assert!(cache.key(&inv).is_err(), "a missing run directory");
        let calls = AtomicUsize::new(0);
        run_counted(&cache, &inv, &calls, exited(0, "live"));
        run_counted(&cache, &inv, &calls, exited(0, "live"));
        assert_eq!(calls.load(Ordering::SeqCst), 2);

        for flag in REFUSED_TLC_FLAGS.into_iter().chain([
            "-LOADtrace",
            "-DumpTRACE",
            "file=out",
            "num=5,file=out",
        ]) {
            let mut inv = fx.invocation();
            inv.tlc.push(TlcArg::Flag(flag.into()));
            inv.tlc.push(TlcArg::Flag("out".into()));
            assert!(inv.command().is_err(), "{flag} was taken");
            assert!(cache.run(&inv, |_| unreachable!(), |_| true).is_err());
        }
        for jvm in [
            "-DTLA-Library=/elsewhere",
            "-cp",
            "--class-path=/x",
            "-Duser.dir=/tmp",
            "@args",
            "-XX:VMOptionsFile=vm",
            "-javaagent:a",
            "-Xbootclasspath/a:b",
            "--module-path",
            "--module-path=x",
            "-Xbootclasspath:b",
            "-agentpath:x",
            "-agentlib:x",
            "--patch-module",
            "--patch-module=foo",
            "-Djava.class.path=/x",
            "-Xmx1g @args",
        ] {
            assert!(JvmArg::parse(jvm).is_err(), "{jvm} was taken");
        }
    }

    #[test]
    fn classpath_directory_classes_and_modules_change_the_key() {
        let fx = Fixture::new();
        let mut inv = fx.invocation();
        let suite = fx.path("suite");
        fs::create_dir_all(suite.join("tlc2/overrides")).unwrap();
        inv.classpath.push(suite.clone());
        // each read uses a fresh store, as a classpath directory is read once per process
        let fresh = || key(&fx.cache(Reads::Use), &inv);
        let base = fresh();
        fs::write(suite.join("tlc2/overrides/Op.class"), b"class v1").unwrap();
        let with_class = fresh();
        assert_ne!(with_class, base, "a Java override");
        fs::write(suite.join("tlc2/overrides/Op.class"), b"class v2").unwrap();
        let edited_class = fresh();
        assert_ne!(edited_class, with_class, "an edited Java override");
        fs::write(suite.join("Shared.tla"), b"---- MODULE Shared ----\n====\n").unwrap();
        let with_module = fresh();
        assert_ne!(with_module, edited_class, "a module at the classpath root");
        fs::create_dir_all(suite.join("META-INF/services")).unwrap();
        fs::write(
            suite.join("META-INF/services/tlc2.overrides.ITLCOverrides"),
            b"Op",
        )
        .unwrap();
        let with_service = fresh();
        assert_ne!(with_service, with_module, "a service registration");
        fs::create_dir_all(suite.join("tla2sany/StandardModules")).unwrap();
        fs::write(suite.join("tla2sany/StandardModules/Std.tla"), b"std").unwrap();
        let with_resource = fresh();
        assert_ne!(with_resource, with_service, "a standard module resource");
        fs::create_dir_all(suite.join("nested")).unwrap();
        fs::write(
            suite.join("nested/Other.tla"),
            b"---- MODULE Other ----\n====\n",
        )
        .unwrap();
        assert_eq!(
            fresh(),
            with_resource,
            "TLC loads no nested module from the classpath"
        );
        std::os::unix::fs::symlink(&suite, suite.join("nested/loop")).unwrap();
        assert_eq!(fresh(), with_resource, "a symlink loop ends");
        std::os::unix::fs::symlink(suite.join("gone"), suite.join("Dangling.class")).unwrap();
        assert_eq!(fresh(), with_resource, "a dangling link loads nothing");

        // java loads a directory two links reach under both paths
        let shared = fx.path("shared");
        fs::create_dir_all(&shared).unwrap();
        fs::write(shared.join("A.class"), b"a").unwrap();
        std::os::unix::fs::symlink(&shared, suite.join("one")).unwrap();
        let one_link = fresh();
        assert_ne!(one_link, with_resource);
        std::os::unix::fs::symlink(&shared, suite.join("two")).unwrap();
        let two_links = fresh();
        assert_ne!(
            two_links, one_link,
            "the second link's classes were skipped"
        );
        assert_eq!(fresh(), two_links, "the walk is deterministic");
        let walked = fx.cache(Reads::Use).class_dir(&suite, false).unwrap();
        assert!(
            walked
                .files
                .iter()
                .any(|(rel, _)| rel == Path::new("one/A.class"))
                && walked
                    .files
                    .iter()
                    .any(|(rel, _)| rel == Path::new("two/A.class"))
        );

        // whether the root modules read the environment depends on the run's environment
        fs::write(suite.join("Shared.tla"), b"H == IOEnv.HOME\n").unwrap();
        let cache = fx.cache(Reads::Use);
        assert!(matches!(cache.key(&inv).unwrap(), Keyed::Cacheable(_)));
        let mut inherited = inv.clone();
        inherited.env = ModelEnv::Inherited;
        assert!(matches!(
            cache.key(&inherited).unwrap(),
            Keyed::Uncacheable(_)
        ));
    }

    #[test]
    fn a_library_override_and_its_resources_are_inputs() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        for name in [
            "Lib.class",
            "nested/Helper.class",
            "META-INF/services/Overrides",
            "tla2sany/StandardModules/Std.tla",
        ] {
            let path = fx.path("lib").join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, "old").unwrap();
            let before = key(&cache, &fx.invocation());
            fs::write(&path, "replacement").unwrap();
            assert_ne!(key(&cache, &fx.invocation()), before, "{name}");
        }
    }

    #[test]
    fn manifest_dependencies_are_transitive_and_rechecked_on_memo_hits() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let nested = fx.path("tools/sub dir");
        fs::create_dir(&nested).unwrap();
        fs::write(
            &inv.classpath[0],
            jar_bytes("Manifest-Version: 1.0\r\ncLaSs-PaTh: sub%20dir/dep\r\n endency.jar\r\n\r\n"),
        )
        .unwrap();
        let classes = fx.path("classes");
        fs::create_dir(&classes).unwrap();
        let url = Url::from_directory_path(&classes).unwrap();
        fs::write(
            nested.join("dependency.jar"),
            jar_bytes(&format!("Class-Path: ../tla2tools.jar other.jar {url}\n\n")),
        )
        .unwrap();
        let missing = key(&cache, &inv);
        let other = nested.join("other.jar");
        fs::write(&other, jar_bytes("Manifest-Version: 1.0\n")).unwrap();
        let found = key(&cache, &inv);
        assert_ne!(missing, found);
        fs::write(
            &other,
            jar_bytes("Manifest-Version: 1.0\nMain-Class: Test\n"),
        )
        .unwrap();
        let edited = key(&cache, &inv);
        assert_ne!(found, edited);
        fs::write(classes.join("Helper.class"), "changed").unwrap();
        assert_ne!(edited, key(&cache, &inv));
        let mut linked = inv.clone();
        linked.classpath[0] = fx.path("alias.jar");
        std::os::unix::fs::symlink(&inv.classpath[0], &linked.classpath[0]).unwrap();
        assert_eq!(key(&cache, &linked), key(&cache, &inv));
    }

    #[test]
    fn embedded_config_uses_the_module_not_a_cfg_sidecar() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let mut inv = fx.invocation();
        fs::create_dir(fx.path("spec/sub")).unwrap();
        let path = fx.path("spec/sub/Case.tla");
        fs::write(fx.path("spec/sub/Case.tla.cfg"), "unchanged").unwrap();
        fs::write(&path, "---- CONFIG sub/Case ----\nINIT Init\n====\n").unwrap();
        inv.tlc[4] = TlcArg::Config("sub/Case.tla".into());
        let before = key(&cache, &inv);
        fs::write(&path, "---- CONFIG sub/Case ----\nINIT Other\n====\n").unwrap();
        let after = key(&cache, &inv);
        assert_ne!(before, after);
        inv.tlc[4] = TlcArg::Config("sub/Case.tla.cfg".into());
        assert_eq!(after, key(&cache, &inv));
    }

    #[test]
    fn inherited_jvm_options_disable_reuse() {
        // isolate the environment from other tests in this process
        if let Some(name) = std::env::var_os("WARPSPEC_TEST_JVM_OPTION") {
            let fx = Fixture::new();
            let mut inv = fx.invocation();
            inv.env = ModelEnv::Inherited;
            assert!(
                matches!(fx.cache(Reads::Use).key(&inv).unwrap(), Keyed::Uncacheable(why) if why.contains(name.to_str().unwrap()))
            );
            return;
        }
        for name in JVM_OPTION_VARS {
            let mut cmd = Command::new(std::env::current_exe().unwrap());
            for other in JVM_OPTION_VARS {
                cmd.env_remove(other);
            }
            let output = cmd
                .env("WARPSPEC_TEST_JVM_OPTION", name)
                .env(name, "-DTLA-Library=/shared")
                .args([
                    "--exact",
                    "tlc_cache::tests::inherited_jvm_options_disable_reuse",
                ])
                .output()
                .unwrap();
            assert!(
                output.status.success()
                    && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
                "{output:?}"
            );
        }
    }

    #[test]
    fn jvm_environment_options_disable_reuse() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        for name in JVM_OPTION_VARS {
            let mut inv = fx.invocation();
            inv.env = ModelEnv::Exactly(vec![(name.into(), "-DTLA-Library=/shared".into())]);
            assert!(
                matches!(cache.key(&inv).unwrap(), Keyed::Uncacheable(why) if why.contains(name))
            );
            inv.env = ModelEnv::Exactly(vec![(name.into(), "".into())]);
            assert!(matches!(cache.key(&inv).unwrap(), Keyed::Cacheable(_)));
            // last entry wins, matching process environment semantics
            inv.env = ModelEnv::Exactly(vec![
                (name.into(), "-DTLA-Library=/shared".into()),
                (name.into(), "".into()),
            ]);
            assert!(matches!(cache.key(&inv).unwrap(), Keyed::Cacheable(_)));
            inv.env = ModelEnv::Exactly(vec![
                (name.into(), "".into()),
                (name.into(), "-DTLA-Library=/shared".into()),
            ]);
            assert!(
                matches!(cache.key(&inv).unwrap(), Keyed::Uncacheable(why) if why.contains(name))
            );
        }
    }

    #[test]
    fn only_models_independent_of_the_installation_share_results() {
        let a = Fixture::new();
        let b = Fixture::new();
        let cache = a.cache(Reads::Use);
        let calls = AtomicUsize::new(0);
        run_counted(&cache, &a.invocation(), &calls, exited(0, "first"));
        let hit = run_counted(&cache, &b.invocation(), &calls, exited(12, "second"));
        assert_eq!(exited_output(&hit).stdout, "first");
        for fx in [&a, &b] {
            fs::write(
                fx.path("spec/Helper.tla"),
                r#"Path == TLCGet("config").install"#,
            )
            .unwrap();
            run_counted(&cache, &fx.invocation(), &calls, exited(0, "live"));
        }
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        for text in [
            r#"Path == TLCGet("config").install"#,
            r#"Path == TLCGet("-Duser.dir")"#,
            r#"Read(k) == TLCGet(k)"#,
            r#"Both == <<TLCGet("level"), TLCGet("duration")>>"#,
        ] {
            fs::write(a.path("spec/Helper.tla"), text).unwrap();
            assert!(
                matches!(cache.key(&a.invocation()).unwrap(), Keyed::Uncacheable(why) if why.contains("TLCGet")),
                "{text}"
            );
        }
        fs::write(
            a.path("spec/Helper.tla"),
            r#"Level == _TV_TLC!TLCGet("level")"#,
        )
        .unwrap();
        run_counted(&cache, &a.invocation(), &calls, exited(0, "level"));
        let hit = run_counted(&cache, &a.invocation(), &calls, exited(12, "wrong"));
        assert_eq!(exited_output(&hit).stdout, "level");
        assert_eq!(calls.load(Ordering::SeqCst), 4);
    }

    #[test]
    fn suite_classpath_excludes_only_roots_without_java_inputs() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let suite = fx.path("suite");
        fs::create_dir_all(suite.join("model")).unwrap();
        fs::write(suite.join("model/Spec.tla"), "model").unwrap();
        assert_eq!(cache.suite_classpath(&suite), None);
        fs::write(suite.join("model/Op.class"), "override").unwrap();
        assert_eq!(cache.suite_classpath(&suite), Some(suite.as_path()));
        fs::remove_file(suite.join("model/Op.class")).unwrap();
        fs::write(suite.join("Shared.tla"), "shared").unwrap();
        assert_eq!(cache.suite_classpath(&suite), Some(suite.as_path()));
    }

    #[test]
    fn the_same_model_in_another_directory_has_the_same_key() {
        let a = Fixture::new();
        let b = Fixture::new();
        assert_eq!(
            key(&a.cache(Reads::Use), &a.invocation()),
            key(&b.cache(Reads::Use), &b.invocation())
        );
    }

    #[test]
    fn a_module_reading_the_outside_world_is_never_stored() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        fs::write(
            fx.path("spec/Helper.tla"),
            "---- MODULE Helper ----\nEXTENDS IOUtils\nH == IOEnv.HOME\n====\n",
        )
        .unwrap();
        // pinned, the environment is in the key, so IOEnv is fine
        assert!(matches!(
            cache.key(&fx.invocation()).unwrap(),
            Keyed::Cacheable(_)
        ));

        let mut inv = fx.invocation();
        inv.env = ModelEnv::Inherited;
        assert!(
            matches!(cache.key(&inv).unwrap(), Keyed::Uncacheable(why) if why.contains("IOEnv"))
        );
        let calls = AtomicUsize::new(0);
        run_counted(&cache, &inv, &calls, exited(0, "done"));
        run_counted(&cache, &inv, &calls, exited(0, "done"));
        assert_eq!(calls.load(Ordering::SeqCst), 2);

        fs::write(
            fx.path("lib/Lib.tla"),
            "---- MODULE Lib ----\nEXTENDS IOUtils\nR == IOExec(<<\"date\">>)\n====\n",
        )
        .unwrap();
        fs::write(
            fx.path("spec/Helper.tla"),
            "---- MODULE Helper ----\n====\n",
        )
        .unwrap();
        assert!(matches!(
            cache.key(&fx.invocation()).unwrap(),
            Keyed::Uncacheable(why) if why.contains("IOExec")
        ));
    }

    #[test]
    fn commands_reads_and_writes_are_never_stored_but_their_definitions_are_fine() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        // the CommunityModules that define them sit in a library directory, one with its
        // comments changed, which layout-blind comparison still takes as the same module
        for (name, text) in EFFECT_DEFINITIONS {
            let text = format!("\\* a local note\n{}", text.replace("(*", "(* edited "));
            fs::write(fx.path("lib").join(name), text).unwrap();
        }
        let mut inv = fx.invocation();
        assert!(matches!(cache.key(&inv).unwrap(), Keyed::Cacheable(_)));
        inv.env = ModelEnv::Inherited;
        assert!(matches!(cache.key(&inv).unwrap(), Keyed::Cacheable(_)));

        for (call, op) in [
            ("IOExec(<<\"date\">>)", "IOExec"),
            (
                "IOEnvExec([A |-> \"1\"], <<\"cat\", \"/data/x\">>)",
                "IOEnvExec",
            ),
            ("IOExecTemplate(<<\"%1$s\">>, <<\"x\">>)", "IOExec"),
            ("JsonDeserialize(\"/data/x.json\")", "Deserialize"),
            ("ndJsonDeserialize(\"traces/t1.ndjson\")", "Deserialize"),
            ("CBORDeserialize(\"x.cbor\")", "Deserialize"),
            (
                "Deserialize(\"x.bin\", [format |-> \"TXT\"])",
                "Deserialize",
            ),
            ("CSVRead(<<\"a\">>, \",\", \"x.csv\")", "CSVRead"),
            ("CSVRecords(\"x.csv\")", "CSVRecords"),
            ("JsonSerialize(\"out/t.json\", 1)", "Serialize"),
            ("ndJsonSerialize(\"out/t.ndjson\", 1)", "Serialize"),
            ("IOSerialize(1, \"/tmp/x\", FALSE)", "Serialize"),
            ("CBORSerialize(\"x.cbor\", 1)", "Serialize"),
            ("SVGSerialize(doc, \"frame\", 1)", "Serialize"),
            ("CSVWrite(\"%1$s\", <<1>>, \"x.csv\")", "CSVWrite"),
            (
                "CSVWriteRecord([a |-> 1], \",\", TRUE, \"x.csv\")",
                "CSVWrite",
            ),
            ("INSTANCE _TLCTrace", "_TLCTrace"),
            ("INSTANCE _TLCTracePlain", "_TLCTrace"),
            ("INSTANCE _JsonTrace", "_JsonTrace"),
            ("INSTANCE _TLAPlusCounterExample", "_TLAPlusCounterExample"),
        ] {
            let module = format!("---- MODULE Helper ----\nH == {call}\n====\n");
            fs::write(fx.path("spec/Helper.tla"), module).unwrap();
            // pinned or inherited, a command or a file is outside the key
            assert!(
                matches!(cache.key(&fx.invocation()).unwrap(), Keyed::Uncacheable(why) if why.contains(op)),
                "{call} was cacheable"
            );
        }
        fs::write(
            fx.path("spec/Helper.tla"),
            "---- MODULE Helper ----\n====\n",
        )
        .unwrap();
        assert!(matches!(
            cache.key(&fx.invocation()).unwrap(),
            Keyed::Cacheable(_)
        ));

        // a module that only has the name of a definition is scanned like any other
        fs::write(
            fx.path("lib/IOUtils.tla"),
            "---- MODULE IOUtils ----\nR == IOExec(<<\"date\">>)\n====\n",
        )
        .unwrap();
        assert!(matches!(
            cache.key(&fx.invocation()).unwrap(),
            Keyed::Uncacheable(why) if why.contains("IOUtils.tla")
        ));
    }

    #[test]
    fn a_config_or_data_file_using_the_environment_is_never_stored() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        fs::write(
            fx.path("spec/Spec.cfg"),
            "INIT Init\nNEXT Next\nCONSTANT Home <- IOEnv\n",
        )
        .unwrap();
        let mut inv = fx.invocation();
        assert!(
            matches!(cache.key(&inv).unwrap(), Keyed::Cacheable(_)),
            "pinned"
        );
        inv.env = ModelEnv::Inherited;
        assert!(
            matches!(cache.key(&inv).unwrap(), Keyed::Uncacheable(why) if why.contains("Spec.cfg"))
        );

        // a config outside the run's directory is scanned too
        fs::write(fx.path("spec/Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
        fs::write(
            fx.path("Outer.cfg"),
            "INIT Init\nNEXT Next\nCONSTANT Home <- IOEnv\n",
        )
        .unwrap();
        inv.tlc[4] = TlcArg::Config(fx.path("Outer.cfg"));
        assert!(
            matches!(cache.key(&inv).unwrap(), Keyed::Uncacheable(why) if why.contains("Outer.cfg"))
        );
    }

    #[test]
    fn a_classpath_directory_edited_later_in_the_process_changes_the_key() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let suite = fx.path("suite");
        fs::create_dir_all(&suite).unwrap();
        fs::write(suite.join("Shared.tla"), b"v1").unwrap();
        let mut inv = fx.invocation();
        inv.classpath.push(suite.clone());
        let first = key(&cache, &inv);
        assert_eq!(key(&cache, &inv), first);
        fs::write(suite.join("Shared.tla"), b"version two").unwrap();
        let edited = key(&cache, &inv);
        assert_ne!(edited, first, "the same store saw no edit");
        fs::write(suite.join("Op.class"), b"class").unwrap();
        assert_ne!(key(&cache, &inv), edited, "the same store saw no new class");

        // nor is a run stored under the content it started with
        let calls = AtomicUsize::new(0);
        let before = key(&cache, &inv);
        cache
            .run(
                &inv,
                |_| {
                    calls.fetch_add(1, Ordering::SeqCst);
                    fs::write(suite.join("Op.class"), b"other class").unwrap();
                    Ok(exited(0, "done"))
                },
                |_| true,
            )
            .unwrap();
        assert!(!cache.entry_path(&before).exists());
    }

    #[test]
    fn a_stored_run_this_caller_would_refuse_is_not_served() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let calls = AtomicUsize::new(0);
        run_counted(&cache, &inv, &calls, exited(0, "no counts"));
        let served = cache
            .run(
                &inv,
                |_| {
                    calls.fetch_add(1, Ordering::SeqCst);
                    Ok(exited(0, "7 distinct states found"))
                },
                |out| out.stdout.contains("distinct"),
            )
            .unwrap();
        assert_eq!(served.source, Source::Live);
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        assert_eq!(exited_output(&served).stdout, "7 distinct states found");
    }

    #[test]
    fn trace_names_do_not_exclude_user_modules() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        fs::write(
            fx.path("spec/Spec.tla"),
            "---- MODULE Spec ----\nEXTENDS Spec_TTrace_123\n====\n",
        )
        .unwrap();
        let module = fx.path("spec/Spec_TTrace_123.tla");
        fs::write(
            &module,
            "---- MODULE Spec_TTrace_123 ----\nSafe == TRUE\n====\n",
        )
        .unwrap();
        let before = key(&cache, &fx.invocation());
        fs::write(
            &module,
            "---- MODULE Spec_TTrace_123 ----\nSafe == FALSE\n====\n",
        )
        .unwrap();
        let base = key(&cache, &fx.invocation());
        assert_ne!(base, before);
        for kept in [
            "Helper_TTrace_Lib.tla",
            "Spec_TTrace_Lib.tla",
            "Other_TTrace_17.tla",
        ] {
            fs::write(fx.path("spec").join(kept), b"---- MODULE x ----\n====\n").unwrap();
            let with = key(&cache, &fx.invocation());
            assert_ne!(with, base, "{kept} is a module a spec can read");
            fs::remove_file(fx.path("spec").join(kept)).unwrap();
        }

        // a root module named like a trace spec is still in the key
        let mut inv = fx.invocation();
        inv.spec = "Spec_TTrace_1700000000.tla".into();
        let trace_root = key(&cache, &inv);
        fs::write(fx.path("spec/Spec_TTrace_1700000000.tla"), b"edited").unwrap();
        assert_ne!(key(&cache, &inv), trace_root);

        let mut inv = fx.invocation();
        inv.spec = "sub/Spec.tla".into();
        assert!(
            cache.key(&inv).is_err(),
            "a root module path would leave its bytes out"
        );
    }

    #[test]
    fn a_run_whose_inputs_change_while_it_runs_is_not_stored() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let before = key(&cache, &inv);
        cache
            .run(
                &inv,
                |_| {
                    fs::write(fx.path("spec/Helper.tla"), b"edited mid-run").unwrap();
                    Ok(exited(0, "done"))
                },
                |_| true,
            )
            .unwrap();
        assert!(!cache.entry_path(&before).exists());
        assert!(!cache.entry_path(&key(&cache, &inv)).exists());
    }

    #[test]
    fn an_unreadable_input_runs_tlc_without_the_store() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let mut inv = fx.invocation();
        inv.classpath = vec![fx.path("tools/missing.jar")];
        assert!(cache.key(&inv).is_err());
        let calls = AtomicUsize::new(0);
        let served = run_counted(&cache, &inv, &calls, exited(0, "live"));
        assert_eq!(served.source, Source::Live);
        assert_eq!(exited_output(&served).stdout, "live");
        run_counted(&cache, &inv, &calls, exited(0, "live"));
        assert_eq!(calls.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn fuzz_reuses_only_the_same_search_mode_and_inputs() {
        use crate::fuzz::oracle::{Outcome as Verdict, Tlc, TlcMode};
        use std::os::unix::fs::PermissionsExt;
        use std::time::Duration;
        let fx = Fixture::new();
        let java = fx.path("java");
        fs::write(
            &java,
            r#"#!/bin/sh
if [ "$1" = "-version" ]; then echo "test java"; exit 0; fi
echo "$*" >> ../calls
echo 'TLC2 Version 2.19'
echo '4 states generated, 3 distinct states found, 0 states left on queue.'
echo 'Finished in 00s'
"#,
        )
        .unwrap();
        fs::set_permissions(&java, fs::Permissions::from_mode(0o755)).unwrap();
        let tlc = Tlc {
            community: fx.path("tools/deps.jar"),
            java,
            jar: fx.path("tools/tla2tools.jar"),
            timeout: Duration::from_secs(10),
            cache: TlcCache::new(CacheSettings::Store {
                dir: fx.path("store"),
                reads: Reads::Use,
            }),
        };
        let check = |mode| {
            let run = tlc.check(&fx.path("spec"), "Spec", mode).unwrap();
            assert_eq!(run.outcome, Verdict::Pass);
            assert_eq!(run.stats.unwrap().generated, 4);
        };
        check(TlcMode::Bfs);
        check(TlcMode::Bfs);
        check(TlcMode::Continue);
        check(TlcMode::Dfid(3));
        fs::write(fx.path("spec/Spec.cfg"), "INIT Other\nNEXT Next\n").unwrap();
        check(TlcMode::Bfs);
        let calls = fs::read_to_string(fx.path("calls")).unwrap();
        let live_only = JVM_OPTION_VARS
            .iter()
            .any(|key| std::env::var_os(key).is_some_and(|v| !v.is_empty()));
        assert_eq!(
            calls.lines().count(),
            if live_only { 5 } else { 4 },
            "{calls}"
        );
        assert!(calls.contains("-continue -deadlock") && calls.contains("-dfid 3"));
    }

    #[test]
    fn captured_prints_survive_a_cache_hit_in_another_scratch_directory() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let mut inv = fx.invocation();
        let plain = key(&cache, &inv);
        let capture = fx.path("prints");
        inv.tlc.push(TlcArg::PrintScratch(capture.clone()));
        assert_ne!(key(&cache, &inv), plain);
        let run = cache
            .run(
                &inv,
                |_| {
                    fs::write(&capture, "first\nsecond\n")?;
                    Ok(exited(0, "ok"))
                },
                |_| true,
            )
            .unwrap();
        assert_eq!(run.source, Source::Live);
        fs::remove_file(capture).unwrap();
        inv.tlc.pop();
        inv.tlc.push(TlcArg::PrintScratch(fx.path("other")));
        let hit = cache.run(&inv, |_| unreachable!(), |_| true).unwrap();
        assert_eq!(hit.source, Source::Store);
        assert_eq!(
            exited_output(&hit).prints.as_deref(),
            Some("first\nsecond\n")
        );
    }

    #[test]
    fn no_cache_runs_tlc_and_refreshes_the_entry() {
        let fx = Fixture::new();
        let get = |vars: &'static [(&'static str, &'static str)]| {
            move |name: &str| {
                vars.iter()
                    .find(|(k, _)| *k == name)
                    .map(|(_, v)| OsString::from(v))
            }
        };
        let settings =
            CacheSettings::from_vars(get(&[("HOME", "/home/u"), (NO_CACHE_VAR, "1")])).unwrap();
        assert_eq!(
            settings,
            CacheSettings::Store {
                dir: PathBuf::from("/home/u/.cache/warpspec/tlc-oracle"),
                reads: Reads::Refresh
            }
        );
        let settings =
            CacheSettings::from_vars(get(&[("HOME", "/home/u"), ("XDG_CACHE_HOME", "/xdg")]))
                .unwrap();
        assert_eq!(
            settings,
            CacheSettings::Store {
                dir: PathBuf::from("/xdg/warpspec/tlc-oracle"),
                reads: Reads::Use
            }
        );
        let settings =
            CacheSettings::from_vars(get(&[(DIR_VAR, "/shared/tlc"), (NO_CACHE_VAR, "0")]))
                .unwrap();
        assert_eq!(
            settings,
            CacheSettings::Store {
                dir: "/shared/tlc".into(),
                reads: Reads::Use
            }
        );
        assert!(CacheSettings::from_vars(get(&[("HOME", "/h"), (NO_CACHE_VAR, "yes")])).is_err());
        assert_eq!(
            CacheSettings::from_vars(get(&[(NO_CACHE_VAR, "1")])).unwrap(),
            CacheSettings::LiveOnly
        );
        let non_utf8 = |name: &str| match name {
            "HOME" => Some(OsString::from("/h")),
            NO_CACHE_VAR => Some(std::os::unix::ffi::OsStringExt::from_vec(vec![0xff])),
            _ => None,
        };
        assert!(CacheSettings::from_vars(non_utf8).is_err());

        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let calls = AtomicUsize::new(0);
        run_counted(&cache, &inv, &calls, exited(0, "first"));
        let refresh = cache.with_reads(Reads::Refresh);
        let fresh = run_counted(&refresh, &inv, &calls, exited(0, "second"));
        assert_eq!(fresh.source, Source::Live);
        assert_eq!(calls.load(Ordering::SeqCst), 2, "a refresh must run TLC");
        let served = run_counted(&cache, &inv, &calls, exited(0, "third"));
        assert_eq!(served.source, Source::Store);
        assert_eq!(
            exited_output(&served).stdout,
            "second",
            "the refresh replaced the entry"
        );
        run_counted(
            &refresh,
            &inv,
            &calls,
            LiveRun::TimedOut {
                stdout: String::new(),
            },
        );
        assert_eq!(
            run_counted(&cache, &inv, &calls, exited(0, "retry")).source,
            Source::Live
        );
    }

    #[test]
    fn corrupt_or_foreign_entries_are_misses_not_results() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let k = key(&cache, &inv);
        let path = cache.entry_path(&k);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        let entry = |schema: u32, key: &str, jar: &str, exit: i32| {
            serde_json::json!({
                "schema_version": schema, "key": key, "tlc_jar_sha256": jar,
                "exit_code": exit, "stdout": "Model checking completed. No error has been found.\n",
                "stderr": "", "elapsed_ms": 5
            })
            .to_string()
        };
        let good = entry(SCHEMA_VERSION, &k.hex, &k.tlc_jar_sha256, 0);
        let cases = [
            ("garbage".to_owned(), "garbage"),
            (good[..good.len() / 2].to_owned(), "a truncated entry"),
            (String::new(), "an empty entry"),
            (
                entry(SCHEMA_VERSION + 1, &k.hex, &k.tlc_jar_sha256, 0),
                "another schema",
            ),
            (
                entry(SCHEMA_VERSION, &"0".repeat(64), &k.tlc_jar_sha256, 0),
                "another key",
            ),
            (
                entry(SCHEMA_VERSION, &k.hex, &"0".repeat(64), 0),
                "another jar",
            ),
            (
                entry(SCHEMA_VERSION, &k.hex, &k.tlc_jar_sha256, 153),
                "a system error",
            ),
            (
                good.replace("\"elapsed_ms\":5", "\"elapsed_ms\":5,\"extra\":1"),
                "an unknown field",
            ),
        ];
        for (text, what) in cases {
            fs::write(&path, &text).unwrap();
            let calls = AtomicUsize::new(0);
            let served = run_counted(&cache, &inv, &calls, exited(12, "live"));
            assert_eq!(calls.load(Ordering::SeqCst), 1, "{what} was served");
            assert_eq!(served.source, Source::Live, "{what}");
            assert_eq!(exited_output(&served).exit_code, 12, "{what}");
            // the live run replaced the bad entry
            let stored = parse_entry(&fs::read(&path).unwrap(), &k).unwrap();
            assert_eq!(stored.stdout, "live", "{what}");
        }
        fs::write(&path, &good).unwrap();
        let calls = AtomicUsize::new(0);
        let served = run_counted(&cache, &inv, &calls, exited(12, "live"));
        assert_eq!(served.source, Source::Store);
        assert_eq!(exited_output(&served).exit_code, 0);
    }

    #[test]
    fn timeouts_kills_and_non_verdict_exits_are_not_stored() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let inv = fx.invocation();
        let path = cache.entry_path(&key(&cache, &inv));
        let calls = AtomicUsize::new(0);
        for live in [
            LiveRun::TimedOut {
                stdout: "partial".into(),
            },
            LiveRun::Exited {
                exit_code: None,
                stdout: String::new(),
                stderr: String::new(),
            },
            exited(153, "java.lang.OutOfMemoryError"),
            exited(255, "unexpected exception"),
            exited(1, "could not start the JVM"),
        ] {
            let served = run_counted(&cache, &inv, &calls, live);
            assert_eq!(served.source, Source::Live);
            assert!(!path.exists(), "{:?} was stored", served.outcome);
        }
        // a verdict the caller refuses is not stored either
        cache
            .run(
                &inv,
                |_| Ok(exited(0, "no counts")),
                |out| out.stdout.contains("distinct"),
            )
            .unwrap();
        assert!(!path.exists());
        assert_eq!(calls.load(Ordering::SeqCst), 5);
    }

    #[test]
    fn concurrent_writers_of_one_key_leave_one_whole_entry() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Refresh);
        let inv = fx.invocation();
        let k = key(&cache, &inv);
        let outputs: Vec<String> = (0..16)
            .map(|i| format!("{i}:{}\n", "x".repeat(64 * 1024)))
            .collect();
        let reader = cache.with_reads(Reads::Use);
        std::thread::scope(|s| {
            // readers racing the writers only ever see a whole entry or none; a miss runs
            // a live run that exits with no verdict, so it is never stored
            for _ in 0..4 {
                let (reader, inv, outputs, k) = (&reader, &inv, &outputs, &k);
                s.spawn(move || {
                    for _ in 0..32 {
                        let served = reader
                            .run(inv, |_| Ok(exited(153, "miss")), |_| true)
                            .unwrap();
                        let stdout = &exited_output(&served).stdout;
                        match served.source {
                            Source::Store => assert!(outputs.contains(stdout)),
                            Source::Live => assert_eq!(stdout, "miss"),
                        }
                        match fs::read(reader.entry_path(k)) {
                            Ok(bytes) => {
                                let entry = parse_entry(&bytes, k).expect("a partial entry");
                                assert!(outputs.contains(&entry.stdout));
                            }
                            Err(e) => assert_eq!(e.kind(), io::ErrorKind::NotFound),
                        }
                    }
                });
            }
            for out in &outputs {
                let (cache, inv) = (cache.clone(), inv.clone());
                s.spawn(move || {
                    for _ in 0..4 {
                        cache.run(&inv, |_| Ok(exited(12, out)), |_| true).unwrap();
                    }
                });
            }
        });
        let stored = parse_entry(&fs::read(cache.entry_path(&k)).unwrap(), &k).unwrap();
        assert!(outputs.contains(&stored.stdout));
        let leftovers: Vec<_> = fs::read_dir(cache.entry_path(&k).parent().unwrap())
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(
            leftovers,
            vec![OsString::from(format!("{k}.json"))],
            "temporary files remain"
        );
    }

    #[test]
    fn the_command_carries_every_keyed_input() {
        let fx = Fixture::new();
        let inv = fx.invocation();
        let cmd = inv.command().unwrap();
        let line = command_line(&cmd);
        assert!(line.starts_with("java -Xmx1g -Dtlc2.tool.impl.Tool.cdot=true -DTLA-Library="));
        assert!(line.contains(" tlc2.TLC -workers 1 -deadlock -metadir "));
        assert!(line.ends_with(" -config Spec.cfg Spec.tla"));
        let envs: Vec<_> = cmd.get_envs().collect();
        assert!(envs.contains(&(OsStr::new("PATH"), Some(OsStr::new("/usr/bin")))));
    }

    #[test]
    fn hex_is_lowercase_and_padded() {
        assert_eq!(hex(&[0u8, 15, 16, 255]), "000f10ff");
    }
}
