//! Content-addressed store of finished TLC oracle runs, shared by every worktree on a machine
//!
//! An oracle run is described once, as an [`OracleInvocation`], which both builds the `java`
//! command and computes the run's key, so the key cannot miss an input the command uses. The
//! key is the SHA-256 of:
//!
//! - this store's schema version and the `java -version` text,
//! - every JVM option and TLC option, in order (only the `-metadir` path is left out),
//! - the bytes of every classpath jar, and for a classpath directory its `.class` files,
//!   its `META-INF` and `tla2sany` resources, and its top-level `.tla` modules,
//! - for each `-DTLA-Library` directory, in order, its top-level `.tla` modules,
//! - the config's file name and bytes, and the root module's name,
//! - every file in the directory TLC runs in (the spec's own modules, configs and data),
//!   except the run's declared outputs and the `<Spec>_TTrace_<n>.tla`/`.bin` files TLC
//!   writes there after a violation,
//! - the environment the JVM gets: every variable when it is pinned
//!   ([`ModelEnv::Exactly`]), else the variables that change JVM options or the locale.
//!
//! Paths themselves are not hashed, only what is in them, so the same model in another
//! checkout or on another machine hits the same entry; a served run's output still names
//! the paths of the run that produced it. A run is never cached when a module, its config
//! or a file beside it names an operator that runs a command, reads a file or writes one
//! (`IOExec` and its variants, every `*Serialize` and `*Deserialize`, the CSV readers and
//! writers), or `IOEnv` with an inherited environment: a served run would skip the effect,
//! and what it reads is outside the key. The CommunityModules that define those operators
//! (`IOUtils`, `Json`, `CSV`, `CBOR`, `SVG`) do not count when their text is the one this
//! checkout carries. The key is computed again after a live run, and a run whose inputs
//! changed meanwhile is not stored. A key that cannot be computed (an unreadable file)
//! makes the run live and unstored, with a warning. A model that draws from TLC's random
//! seed or the clock gets the draw its stored run made, which a live run could have made.
//!
//! Only runs that ended with one of TLC's own verdict exit codes are stored: a timeout, a
//! JVM crash or kill, `ERROR_SYSTEM` (153, out of memory and the like) and TLC's catch-all
//! 255 always run live. An entry that does not parse, has another schema version, names
//! another key or jar, or holds a non-verdict exit code is a miss, never a result.
//!
//! The store lives in `WARPSPEC_TLC_CACHE_DIR` when that is set, else in
//! `$XDG_CACHE_HOME/warpspec/tlc-oracle`, else `~/.cache/warpspec/tlc-oracle`. Setting
//! `WARPSPEC_TLC_NO_CACHE=1` skips reads: every run goes to TLC and overwrites its entry.
//! Entries are written to a temporary file in the entry's directory and renamed into
//! place, so concurrent writers of one key leave one whole entry.
//!
//! Timed runs (`tlc run`, `tlc bench`, `tlc profile`) never use this store

use std::collections::{BTreeMap, HashMap};
use std::ffi::{OsStr, OsString};
use std::fmt::{self, Write as _};
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::Instant;

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

/// The entry format; a change to the key or the entry bumps it
pub const SCHEMA_VERSION: u32 = 1;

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

/// Operators that run a command, read a file or write one, whatever the environment:
/// `IOExec`, `IOEnvExec` and their `Template` forms, every `*Serialize` and `*Deserialize`
/// (`IOUtils`, `Json`, `CBOR`, `SVG`), and the CSV readers and writers. A served run would
/// skip the command or the write, and what they read is outside the key
const OUTSIDE_EFFECTS: [&str; 7] = [
    "IOExec",
    "IOEnvExec",
    "Serialize",
    "Deserialize",
    "CSVRead",
    "CSVRecords",
    "CSVWrite",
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
pub struct CacheSettings {
    /// The store's directory; entries go in a subdirectory named for the schema version
    pub dir: PathBuf,
    pub reads: Reads,
}

impl CacheSettings {
    /// The settings this process's environment gives
    pub fn from_env() -> Result<Self> {
        Self::from_vars(|name| std::env::var_os(name))
    }

    /// The settings the variables `var` returns give
    pub fn from_vars(var: impl Fn(&str) -> Option<OsString>) -> Result<Self> {
        let set = |name: &str| var(name).filter(|v| !v.is_empty());
        let dir = match set(DIR_VAR) {
            Some(dir) => std::path::absolute(PathBuf::from(dir))
                .wrap_err_with(|| format!("resolving {DIR_VAR}"))?,
            None => {
                let base = match set("XDG_CACHE_HOME").map(PathBuf::from) {
                    Some(xdg) if xdg.is_absolute() => xdg,
                    _ => PathBuf::from(
                        set("HOME").ok_or_else(|| eyre!("HOME is not set; set {DIR_VAR}"))?,
                    )
                    .join(".cache"),
                };
                base.join("warpspec/tlc-oracle")
            }
        };
        let reads = match set(NO_CACHE_VAR).as_deref().and_then(OsStr::to_str) {
            None | Some("0") => Reads::Use,
            Some("1") => Reads::Refresh,
            Some(other) => bail!("{NO_CACHE_VAR} must be 0 or 1, not {other:?}"),
        };
        Ok(Self { dir, reads })
    }
}

/// The environment the JVM runs in
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModelEnv {
    /// This process's environment, of which the key holds only [`JVM_OPTION_VARS`] and the
    /// locale
    Inherited,
    /// Exactly these variables, a later one of a name winning; the key holds them all
    Exactly(Vec<(OsString, OsString)>),
}

/// One TLC oracle run: everything the `java` command is built from
#[derive(Clone, Debug)]
pub struct OracleInvocation {
    /// JVM options, such as `-Xmx4g` and `-D` properties
    pub jvm: Vec<String>,
    /// Directories passed as `-DTLA-Library`, searched in order after the spec's own
    pub library: Vec<PathBuf>,
    /// Classpath entries in order: `tla2tools.jar` first, then other jars and directories
    pub classpath: Vec<PathBuf>,
    /// TLC's options in order; exactly one is [`TlcArg::Config`]
    pub tlc: Vec<TlcArg>,
    /// The directory TLC runs in, which holds the root module
    pub dir: PathBuf,
    /// The root module's plain file name in `dir`, as TLC is given it
    pub spec: String,
    pub env: ModelEnv,
    /// Plain file names in `dir` that TLC writes and a served run restores; the key leaves
    /// them out
    pub outputs: Vec<String>,
}

/// One TLC option of an [`OracleInvocation`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TlcArg {
    /// An option or its value, as given; the key holds it as written
    Flag(String),
    /// `-config` and the model config, absolute or relative to the run's directory; the key
    /// holds the config's file name and bytes
    Config(PathBuf),
    /// `-metadir` and TLC's state directory, whose path the key leaves out
    Metadir(PathBuf),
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

    /// Refuses a run TLC would read differently from its key: no single config, or a root
    /// module or output that is not a plain file name in the run's directory
    fn check(&self) -> Result<()> {
        self.config()?;
        check_plain_name("root module", &self.spec)?;
        for name in &self.outputs {
            check_plain_name("TLC output", name)?;
        }
        Ok(())
    }

    /// The `java` command for this run
    pub fn command(&self) -> Result<Command> {
        self.check()?;
        let mut cmd = Command::new("java");
        if let ModelEnv::Exactly(vars) = &self.env {
            cmd.env_clear().envs(vars.iter().map(|(k, v)| (k, v)));
        }
        cmd.current_dir(&self.dir).args(&self.jvm);
        if !self.library.is_empty() {
            let mut arg = OsString::from("-DTLA-Library=");
            arg.push(
                std::env::join_paths(&self.library)
                    .wrap_err("a library directory holds the path separator")?,
            );
            cmd.arg(arg);
        }
        cmd.arg("-cp")
            .arg(
                std::env::join_paths(&self.classpath)
                    .wrap_err("a classpath entry holds the path separator")?,
            )
            .arg("tlc2.TLC");
        for arg in &self.tlc {
            match arg {
                TlcArg::Flag(flag) => cmd.arg(flag),
                TlcArg::Config(config) => cmd.arg("-config").arg(config),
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
    /// How long the live run took
    pub elapsed_ms: u64,
    /// The [`OracleInvocation::outputs`] TLC wrote, by name
    pub created_files: BTreeMap<String, Vec<u8>>,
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
    elapsed_ms: u64,
    /// File name to its bytes as lowercase hex
    created_files: BTreeMap<String, String>,
}

/// A file's identity, so a digest computed earlier in this process is reused only for the
/// same file unchanged
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Stamp {
    dev: u64,
    ino: u64,
    len: u64,
    mtime: i64,
    mtime_nsec: i64,
}

impl Stamp {
    fn of(meta: &fs::Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            len: meta.len(),
            mtime: meta.mtime(),
            mtime_nsec: meta.mtime_nsec(),
        }
    }
}

#[derive(Debug, Default)]
struct Memo {
    /// Jar digests, by path and identity
    jars: HashMap<PathBuf, (Stamp, [u8; 32])>,
    /// Classpath directory digests, by path and whether the environment is inherited,
    /// reused only while the same files are there unchanged
    class_dirs: HashMap<(PathBuf, bool), ClassDir>,
}

/// What a classpath directory adds to a key
#[derive(Clone, Debug)]
struct ClassDir {
    /// The files hashed, by path below the directory, with their identities when hashed
    files: Vec<(PathBuf, Stamp)>,
    digest: [u8; 32],
    /// Whether one of its top-level modules reads the outside world, and which
    reads_outside: Option<String>,
}

#[derive(Debug)]
struct Shared {
    entries: PathBuf,
    java: JavaIdentity,
    memo: Mutex<Memo>,
}

/// `java -version`'s output by the pinned environment it ran under (`None` for the
/// inherited one)
type JvmProbes = HashMap<Option<Vec<(OsString, OsString)>>, Result<String, String>>;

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

    /// The store at `settings.dir`; the JVM's identity comes from `java -version`, once per
    /// environment
    pub fn new(settings: CacheSettings) -> Self {
        Self::build(settings, JavaIdentity::default())
    }

    fn build(settings: CacheSettings, java: JavaIdentity) -> Self {
        Self {
            shared: Arc::new(Shared {
                entries: settings.dir.join(format!("v{SCHEMA_VERSION}")),
                java,
                memo: Mutex::default(),
            }),
            reads: settings.reads,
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
        if self.reads == Reads::Use
            && let Some(key) = key
            && let Some(output) = self.load(key)
            // an entry another caller stored under a looser rule is no answer for this one
            && accept(&output)
        {
            // leave the directory as the live run left it, with no output it did not write
            for name in &invocation.outputs {
                let path = invocation.dir.join(name);
                match output.created_files.get(name) {
                    Some(bytes) => fs::write(&path, bytes)
                        .wrap_err_with(|| format!("restoring {}", path.display()))?,
                    None => match fs::remove_file(&path) {
                        Err(e) if e.kind() != io::ErrorKind::NotFound => {
                            return Err(e).wrap_err_with(|| format!("removing {}", path.display()));
                        }
                        _ => {}
                    },
                }
            }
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
            } => {
                let mut created_files = BTreeMap::new();
                for name in &invocation.outputs {
                    match fs::read(invocation.dir.join(name)) {
                        Ok(bytes) => {
                            created_files.insert(name.clone(), bytes);
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                        Err(e) => return Err(e).wrap_err_with(|| format!("reading {name}")),
                    }
                }
                Outcome::Exited(TlcOutput {
                    exit_code,
                    stdout,
                    stderr,
                    elapsed_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
                    created_files,
                })
            }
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
        let mut key = KeyHasher::default();
        let mut reads_outside: Option<String> = None;
        let inherited = invocation.env == ModelEnv::Inherited;

        key.field("schema", SCHEMA_VERSION.to_string().as_bytes());
        key.field("java", self.java_identity(&invocation.env)?.as_bytes());
        for arg in &invocation.jvm {
            key.field("jvm", arg.as_bytes());
        }

        let Some(tlc_jar) = invocation.classpath.first() else {
            bail!("an oracle run's classpath is empty");
        };
        let tlc_jar_sha256 = hex(&self.jar_digest(tlc_jar)?);
        for entry in &invocation.classpath {
            match fs::metadata(entry) {
                Ok(meta) if meta.is_dir() => {
                    let dir = self.class_dir(entry, inherited)?;
                    key.field("classdir", &dir.digest);
                    reads_outside = reads_outside.or(dir.reads_outside);
                }
                Ok(_) => key.field("jar", &self.jar_digest(entry)?),
                // java skips a missing entry, so only its absence is part of the run
                Err(e) if e.kind() == io::ErrorKind::NotFound => key.field("missing", b""),
                Err(e) => return Err(e).wrap_err_with(|| format!("reading {}", entry.display())),
            }
        }

        for dir in &invocation.library {
            key.field("library", b"");
            for (name, bytes) in top_level(dir, |n| has_ext(n, "tla"))? {
                note_outside(&mut reads_outside, &dir.join(&name), &bytes, inherited);
                key.file(&name, &bytes);
            }
        }

        for arg in &invocation.tlc {
            match arg {
                TlcArg::Flag(flag) => key.field("tlc", flag.as_bytes()),
                TlcArg::Metadir(_) => key.field("metadir", b""),
                TlcArg::Config(config) => {
                    key.field(
                        "config",
                        config.file_name().unwrap_or_default().as_encoded_bytes(),
                    );
                    let path = invocation.dir.join(config);
                    match fs::read(&path) {
                        Ok(bytes) => {
                            // a config can bind a constant to `IOEnv` or a reader
                            note_outside(&mut reads_outside, &path, &bytes, inherited);
                            key.field("config-bytes", &bytes);
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => {
                            key.field("config-missing", b"")
                        }
                        Err(e) => {
                            return Err(e).wrap_err_with(|| format!("reading {}", path.display()));
                        }
                    }
                }
            }
        }
        key.field("spec", invocation.spec.as_bytes());

        key.field("dir", b"");
        let stem = invocation
            .spec
            .strip_suffix(".tla")
            .unwrap_or(&invocation.spec);
        let keep = |name: &OsStr| {
            !is_tlc_trace_file(name, stem) && !invocation.outputs.iter().any(|o| name == o.as_str())
        };
        for (name, bytes) in top_level(&invocation.dir, keep)? {
            // every file here, not only modules, as a config or data file can name a reader
            note_outside(
                &mut reads_outside,
                &invocation.dir.join(&name),
                &bytes,
                inherited,
            );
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
                for name in JVM_OPTION_VARS {
                    key.field("var", name.as_bytes());
                    match std::env::var_os(name) {
                        Some(v) => key.field("value", v.as_encoded_bytes()),
                        None => key.field("unset", b""),
                    }
                }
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

        Ok(match reads_outside {
            Some(why) => Keyed::Uncacheable(why),
            None => Keyed::Cacheable(CacheKey {
                hex: hex(&key.0.finalize()),
                tlc_jar_sha256,
            }),
        })
    }

    fn java_identity(&self, env: &ModelEnv) -> Result<String> {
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
            .entry(pinned)
            .or_insert_with_key(|pinned| {
                let mut cmd = Command::new("java");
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

    fn jar_digest(&self, jar: &Path) -> Result<[u8; 32]> {
        let stamp =
            Stamp::of(&fs::metadata(jar).wrap_err_with(|| format!("reading {}", jar.display()))?);
        if let Some((seen, digest)) = self.memo().jars.get(jar)
            && *seen == stamp
        {
            return Ok(*digest);
        }
        let digest: [u8; 32] =
            Sha256::digest(fs::read(jar).wrap_err_with(|| format!("reading {}", jar.display()))?)
                .into();
        self.memo().jars.insert(jar.to_path_buf(), (stamp, digest));
        Ok(digest)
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
        let mut files = Vec::new();
        let mut visited = std::collections::HashSet::new();
        let mut dirs = vec![dir.to_path_buf()];
        while let Some(d) = dirs.pop() {
            // java follows symlinks; a directory reached twice is walked once, so a loop ends
            if !visited.insert(
                fs::canonicalize(&d).wrap_err_with(|| format!("resolving {}", d.display()))?,
            ) {
                continue;
            }
            for e in fs::read_dir(&d).wrap_err_with(|| format!("reading {}", d.display()))? {
                let p = e?.path();
                if p.is_dir() {
                    dirs.push(p);
                } else if let Ok(rel) = p.strip_prefix(dir)
                    && loaded(rel)
                {
                    let meta =
                        fs::metadata(&p).wrap_err_with(|| format!("reading {}", p.display()))?;
                    files.push((rel.to_path_buf(), Stamp::of(&meta)));
                }
            }
        }
        files.sort_by(|a, b| a.0.cmp(&b.0));

        // the walk is cheap; reading every class again for each model is not
        let memo_key = (dir.to_path_buf(), inherited);
        if let Some(seen) = self.memo().class_dirs.get(&memo_key)
            && seen.files == files
        {
            return Ok(seen.clone());
        }
        let mut key = KeyHasher::default();
        let mut reads_outside = None;
        for (rel, _) in &files {
            let path = dir.join(rel);
            let bytes = fs::read(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
            if rel.extension().is_some_and(|x| x == "tla") {
                note_outside(&mut reads_outside, &path, &bytes, inherited);
            }
            key.file(rel.as_os_str(), &bytes);
        }
        let seen = ClassDir {
            files,
            digest: key.0.finalize().into(),
            reads_outside,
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
            elapsed_ms: output.elapsed_ms,
            created_files: output
                .created_files
                .iter()
                .map(|(name, bytes)| (name.clone(), hex(bytes)))
                .collect(),
        };
        let mut tmp = tempfile::NamedTempFile::new_in(dir)
            .wrap_err_with(|| format!("creating a temporary file in {}", dir.display()))?;
        serde_json::to_writer(&mut tmp, &entry)?;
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
    let mut created_files = BTreeMap::new();
    for (name, text) in entry.created_files {
        check_plain_name("TLC output", &name).map_err(|e| e.to_string())?;
        let bytes = unhex(&text).ok_or_else(|| format!("created file {name} is not hex"))?;
        created_files.insert(name, bytes);
    }
    Ok(TlcOutput {
        exit_code: entry.exit_code,
        stdout: entry.stdout,
        stderr: entry.stderr,
        elapsed_ms: entry.elapsed_ms,
        created_files,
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

/// The regular files directly in `dir` whose names `keep` takes, sorted by name, with
/// their bytes; a missing directory has none
fn top_level(dir: &Path, keep: impl Fn(&OsStr) -> bool) -> Result<Vec<(OsString, Vec<u8>)>> {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e).wrap_err_with(|| format!("reading {}", dir.display())),
    };
    let mut files = Vec::new();
    for e in entries {
        let e = e?;
        let name = e.file_name();
        // `metadata` follows a symlink, as TLC opening the file does
        if keep(&name) && fs::metadata(e.path()).is_ok_and(|m| m.is_file()) {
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

fn has_ext(name: &OsStr, ext: &str) -> bool {
    Path::new(name).extension().is_some_and(|x| x == ext)
}

/// The trace spec TLC writes beside root module `stem` after a violation,
/// `<stem>_TTrace_<seconds>.tla` and its `.bin`, which no run reads
fn is_tlc_trace_file(name: &OsStr, stem: &str) -> bool {
    let name = name.to_string_lossy();
    let Some(rest) = name
        .strip_prefix(stem)
        .and_then(|r| r.strip_prefix("_TTrace_"))
    else {
        return false;
    };
    let Some(digits) = rest
        .strip_suffix(".tla")
        .or_else(|| rest.strip_suffix(".bin"))
    else {
        return false;
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// The operator a text names whose effect the key cannot hold: one of [`OUTSIDE_EFFECTS`]
/// always, and `IOEnv` when the JVM inherits this process's environment
fn outside_reader(text: &[u8], inherited: bool) -> Option<&'static str> {
    let has = |needle: &[u8]| text.windows(needle.len()).any(|w| w == needle);
    OUTSIDE_EFFECTS
        .into_iter()
        .find(|op| has(op.as_bytes()))
        .or_else(|| (inherited && has(b"IOEnv")).then_some("IOEnv"))
}

/// Records in `why` the first file whose text uses what the key cannot hold
fn note_outside(why: &mut Option<String>, module: &Path, text: &[u8], inherited: bool) {
    if why.is_none()
        && !is_effect_definition(module, text)
        && let Some(op) = outside_reader(text, inherited)
    {
        *why = Some(format!("{} calls {op}", module.display()));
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

fn unhex(text: &str) -> Option<Vec<u8>> {
    if !text.len().is_multiple_of(2) {
        return None;
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(text.get(i..i + 2)?, 16).ok())
        .collect()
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
            fs::write(root.join("tools/tla2tools.jar"), b"tla2tools bytes").unwrap();
            fs::write(root.join("tools/deps.jar"), b"deps bytes").unwrap();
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
                jvm: vec!["-Xmx1g".into(), "-Dtlc2.tool.impl.Tool.cdot=true".into()],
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
                outputs: Vec::new(),
            }
        }

        fn cache(&self, reads: Reads) -> TlcCache {
            with_java(self.path("store"), reads, "openjdk 21")
        }
    }

    /// A store that names its JVM `java` and starts none
    fn with_java(dir: PathBuf, reads: Reads, java: &str) -> TlcCache {
        TlcCache::build(
            CacheSettings { dir, reads },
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
        let mut inv = fx.invocation();
        inv.outputs = vec!["dump.out".into()];
        let calls = AtomicUsize::new(0);

        let first = cache
            .run(
                &inv,
                |cmd| {
                    calls.fetch_add(1, Ordering::SeqCst);
                    assert_eq!(cmd.get_current_dir(), Some(fx.path("spec").as_path()));
                    fs::write(fx.path("spec/dump.out"), [0u8, 1, 2, 255]).unwrap();
                    Ok(exited(12, "Error: Invariant Inv is violated.\n"))
                },
                |_| true,
            )
            .unwrap();
        assert_eq!(first.source, Source::Live);
        assert_eq!(calls.load(Ordering::SeqCst), 1);

        fs::remove_file(fx.path("spec/dump.out")).unwrap();
        let second = run_counted(&cache, &inv, &calls, exited(0, "wrong"));
        assert_eq!(second.source, Source::Store);
        assert_eq!(calls.load(Ordering::SeqCst), 1, "a hit must not run TLC");
        let (a, b) = (exited_output(&first), exited_output(&second));
        assert_eq!(b.exit_code, 12);
        assert_eq!(b.stdout, "Error: Invariant Inv is violated.\n");
        assert_eq!(b.stderr, "a warning\n");
        assert_eq!(a, b);
        assert_eq!(b.created_files["dump.out"], vec![0u8, 1, 2, 255]);
        assert_eq!(
            fs::read(fx.path("spec/dump.out")).unwrap(),
            vec![0u8, 1, 2, 255]
        );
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
        edit("tools/tla2tools.jar", b"other tla2tools bytes", &mut || {
            differs("tla2tools.jar", key(&cache, &fx.invocation()))
        });
        edit("tools/deps.jar", b"other deps", &mut || {
            differs("the CommunityModules jar", key(&cache, &fx.invocation()))
        });

        let mut inv = fx.invocation();
        inv.tlc.push(TlcArg::Flag("-continue".into()));
        differs("a TLC flag", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.tlc[1] = TlcArg::Flag("2".into());
        differs("the worker count", key(&cache, &inv));
        let mut inv = fx.invocation();
        inv.jvm
            .push("-Dtlc2.tool.impl.ModelConfig.nosymmetry=true".into());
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
        fs::write(fx.path("spec/Spec_TTrace_1700000000.tla"), b"trace").unwrap();
        fs::create_dir_all(fx.path("spec/states")).unwrap();
        assert_eq!(
            key(&cache, &fx.invocation()),
            base,
            "TLC's own trace files are not inputs"
        );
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
    fn a_served_run_leaves_only_the_outputs_it_wrote() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let mut inv = fx.invocation();
        inv.outputs = vec!["dump.out".into()];
        let calls = AtomicUsize::new(0);
        run_counted(&cache, &inv, &calls, exited(0, "wrote nothing"));
        fs::write(fx.path("spec/dump.out"), b"stale").unwrap();
        let served = run_counted(&cache, &inv, &calls, exited(0, "live"));
        assert_eq!(served.source, Source::Store);
        assert!(
            !fx.path("spec/dump.out").exists(),
            "a stale output survived a hit"
        );
    }

    #[test]
    fn only_tlcs_own_trace_files_and_declared_outputs_leave_the_key() {
        let fx = Fixture::new();
        let cache = fx.cache(Reads::Use);
        let base = key(&cache, &fx.invocation());
        for ignored in ["Spec_TTrace_1700000000.tla", "Spec_TTrace_1700000000.bin"] {
            fs::write(fx.path("spec").join(ignored), b"trace").unwrap();
            assert_eq!(key(&cache, &fx.invocation()), base, "{ignored}");
        }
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
        inv.outputs = vec!["dump.out".into()];
        let before = key(&cache, &inv);
        fs::write(fx.path("spec/dump.out"), b"written by TLC").unwrap();
        assert_eq!(
            key(&cache, &inv),
            before,
            "a declared output is not an input"
        );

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
        assert_eq!(settings.reads, Reads::Refresh);
        assert_eq!(
            settings.dir,
            PathBuf::from("/home/u/.cache/warpspec/tlc-oracle")
        );
        let settings =
            CacheSettings::from_vars(get(&[("HOME", "/home/u"), ("XDG_CACHE_HOME", "/xdg")]))
                .unwrap();
        assert_eq!(settings.reads, Reads::Use);
        assert_eq!(settings.dir, PathBuf::from("/xdg/warpspec/tlc-oracle"));
        let settings =
            CacheSettings::from_vars(get(&[(DIR_VAR, "/shared/tlc"), (NO_CACHE_VAR, "0")]))
                .unwrap();
        assert_eq!(
            settings,
            CacheSettings {
                dir: "/shared/tlc".into(),
                reads: Reads::Use
            }
        );
        assert!(CacheSettings::from_vars(get(&[("HOME", "/h"), (NO_CACHE_VAR, "yes")])).is_err());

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
                "stderr": "", "elapsed_ms": 5, "created_files": {}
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
                good.replace(
                    "\"created_files\":{}",
                    "\"created_files\":{\"../x\":\"00\"}",
                ),
                "an escaping file name",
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
            // readers racing the writers only ever see a whole entry or none
            for _ in 0..4 {
                let (reader, inv, outputs) = (&reader, &inv, &outputs);
                s.spawn(move || {
                    for _ in 0..32 {
                        let served = reader
                            .run(inv, |_| Ok(exited(12, &outputs[0])), |_| false)
                            .unwrap();
                        assert!(outputs.contains(&exited_output(&served).stdout));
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
    fn hex_round_trips() {
        let bytes = [0u8, 15, 16, 255];
        assert_eq!(hex(&bytes), "000f10ff");
        assert_eq!(unhex("000f10ff").unwrap(), bytes);
        assert!(unhex("0").is_none());
        assert!(unhex("zz").is_none());
    }
}
