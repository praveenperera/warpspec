//! `warpspec upgrade`: replaces this warpspec with a GitHub release's binary
//!
//! The archive is the one `.github/workflows/release.yml` uploads for this binary's target, and
//! nothing is extracted or replaced until its SHA-256 matches the release's `SHA256SUMS.txt`.
//! The new binary is written beside the old one and renamed over it, so a failed upgrade leaves
//! the old command working. An install a package manager owns (Homebrew, Nix, cargo, npm) is
//! left to it
//!
//! `WARPSPEC_UPGRADE_API` and `WARPSPEC_UPGRADE_DOWNLOAD` point the release lookup and the
//! downloads at a mirror; with either set, plain HTTP is allowed, which the tests use to serve
//! a release from a local server

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use clap::Args;

use crate::download;

/// The repository whose releases hold the binaries
const REPO: &str = "praveenperera/warpspec";

/// Overrides the GitHub API base for the repository, `{base}/releases/latest`
const API_ENV: &str = "WARPSPEC_UPGRADE_API";

/// Overrides the download base, `{base}/{tag}/{asset}`
const DOWNLOAD_ENV: &str = "WARPSPEC_UPGRADE_DOWNLOAD";

/// The release's combined checksum file, one `sha256sum` line per archive
const SUMS: &str = "SHA256SUMS.txt";

const BIN: &str = "warpspec";

#[derive(Args)]
pub struct UpgradeArgs {
    /// Check for a newer release without downloading or replacing anything
    #[arg(long)]
    check: bool,
    /// Install a specific release tag, e.g. v0.3.0
    #[arg(long = "version", value_name = "TAG")]
    tag: Option<String>,
    /// Skip confirmation prompts before replacing warpspec
    #[arg(long, short = 'y')]
    yes: bool,
    /// Replace a binary in cargo's bin directory anyway, leaving cargo's install record stale
    #[arg(long)]
    force: bool,
    /// Print the line earlier upgraders and installers require of a new release
    #[arg(long, hide = true)]
    print_generator: bool,
}

/// What `upgrade --print-generator` prints. The `upgrade` command and the install scripts of
/// v0.3.0 to v0.4.0 run it on a downloaded release and refuse to install one that prints
/// anything else
const GENERATOR_MARKER: &str = "generator: builtin";

/// The oldest release this command installs, its prereleases included
const OLDEST_INSTALLABLE: (u64, u64, u64) = (0, 3, 0);

/// The name of the lock file in the install directory that serializes upgrades
const LOCK_FILE: &str = crate::install::UPGRADE_LOCK;

/// A release target this binary can be replaced from, as release.yml names its archives
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    LinuxX64,
    LinuxArm64,
    MacArm64,
    MacX64,
    WindowsX64,
}

impl Target {
    /// The target this binary was built for, when a release ships one
    fn current() -> Option<Self> {
        if cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        )) {
            Some(Self::LinuxX64)
        } else if cfg!(all(
            target_os = "linux",
            target_arch = "aarch64",
            target_env = "gnu"
        )) {
            Some(Self::LinuxArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Self::MacArm64)
        } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
            Some(Self::MacX64)
        } else if cfg!(all(
            target_os = "windows",
            target_arch = "x86_64",
            target_env = "msvc"
        )) {
            Some(Self::WindowsX64)
        } else {
            None
        }
    }

    fn triple(self) -> &'static str {
        match self {
            Self::LinuxX64 => "x86_64-unknown-linux-gnu",
            Self::LinuxArm64 => "aarch64-unknown-linux-gnu",
            Self::MacArm64 => "aarch64-apple-darwin",
            Self::MacX64 => "x86_64-apple-darwin",
            Self::WindowsX64 => "x86_64-pc-windows-msvc",
        }
    }

    /// Windows ships a .zip, the rest a .tar.gz
    fn archive_ext(self) -> &'static str {
        match self {
            Self::WindowsX64 => "zip",
            _ => "tar.gz",
        }
    }

    fn exe_suffix(self) -> &'static str {
        match self {
            Self::WindowsX64 => ".exe",
            _ => "",
        }
    }
}

/// One dot-separated part of a prerelease, ordered as semver orders them: numbers below names
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum PreIdent {
    Num(u64),
    Name(String),
}

/// A release version, `MAJOR.MINOR.PATCH` with an optional `-PRERELEASE`
#[derive(Clone, Debug, PartialEq, Eq)]
struct Version {
    core: (u64, u64, u64),
    pre: Vec<PreIdent>,
    text: String,
}

/// The first release published to crates.io; `cargo install` builds older ones from their tag
const FIRST_ON_CRATES_IO: (u64, u64, u64) = (0, 3, 1);

impl Version {
    /// Whether crates.io has this release: every release from [`FIRST_ON_CRATES_IO`] on, which
    /// a prerelease of that version comes before
    fn on_crates_io(&self) -> bool {
        self.core > FIRST_ON_CRATES_IO || (self.core == FIRST_ON_CRATES_IO && self.pre.is_empty())
    }

    /// The release a `--version TAG` names, refusing one too old to install
    fn requested(tag: &str) -> Result<Self, String> {
        let version = Self::parse(tag)?;
        if version.core < OLDEST_INSTALLABLE {
            let (major, minor, patch) = OLDEST_INSTALLABLE;
            return Err(format!(
                "warpspec {} is too old to install; the oldest supported release is v{major}.{minor}.{patch}",
                version.tag()
            ));
        }
        Ok(version)
    }

    /// Parses `v?MAJOR.MINOR.PATCH(-PRERELEASE)?` strictly: numbers without leading zeros and
    /// prerelease identifiers of `[0-9A-Za-z-]`. Build metadata is refused, as dropping it
    /// would fetch another release than the tag named
    fn parse(text: &str) -> Result<Self, String> {
        let bad = || format!("{text:?} is not a version such as 0.3.0, v0.3.0 or v0.3.0-rc.1");
        let bare = text.strip_prefix('v').unwrap_or(text);
        let (core, pre) = bare
            .split_once('-')
            .map_or((bare, None), |(c, p)| (c, Some(p)));
        let number = |n: &str| {
            let digits = !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
            let leading_zero = n.len() > 1 && n.starts_with('0');
            (digits && !leading_zero)
                .then(|| n.parse::<u64>().ok())
                .flatten()
        };
        let nums: Vec<u64> = core
            .split('.')
            .map(|n| number(n).ok_or_else(bad))
            .collect::<Result<_, _>>()?;
        let [major, minor, patch] = nums[..] else {
            return Err(bad());
        };
        let pre = match pre {
            None => Vec::new(),
            Some(p) => p
                .split('.')
                .map(|id| {
                    let allowed = |b: u8| b.is_ascii_alphanumeric() || b == b'-';
                    if id.is_empty() || !id.bytes().all(allowed) {
                        Err(bad())
                    } else if id.bytes().all(|b| b.is_ascii_digit()) {
                        number(id).map(PreIdent::Num).ok_or_else(bad)
                    } else {
                        Ok(PreIdent::Name(id.to_owned()))
                    }
                })
                .collect::<Result<_, _>>()?,
        };
        Ok(Self {
            core: (major, minor, patch),
            pre,
            text: bare.to_owned(),
        })
    }

    /// The release tag naming this version
    fn tag(&self) -> String {
        format!("v{}", self.text)
    }
}

impl Ord for Version {
    fn cmp(&self, other: &Self) -> Ordering {
        self.core.cmp(&other.core).then_with(|| {
            // a prerelease comes before its release
            match (self.pre.is_empty(), other.pre.is_empty()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Greater,
                (false, true) => Ordering::Less,
                (false, false) => self.pre.cmp(&other.pre),
            }
        })
    }
}

impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

/// A SHA-256 digest, parsed from 64 hex digits
#[derive(Clone, Copy, PartialEq, Eq)]
struct Digest([u8; 32]);

impl Digest {
    fn parse_hex(hex: &str) -> Option<Self> {
        if hex.len() != 64 || !hex.is_ascii() {
            return None;
        }
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
        }
        Some(Self(out))
    }
}

impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|b| write!(f, "{b:02x}"))
    }
}

/// A checksum file's digests by file name
struct Checksums(BTreeMap<String, Digest>);

impl Checksums {
    /// `sha256sum` output: `<hex>  <name>`, or `<hex> *<name>` in binary mode; lines that are
    /// neither are skipped, and a name listed twice with different digests is refused
    fn parse(text: &str) -> Result<Self, String> {
        let mut sums = BTreeMap::new();
        for line in text.lines() {
            let Some((hex, name)) = line.trim_end().split_once(char::is_whitespace) else {
                continue;
            };
            let name = name.trim_start();
            let name = name.strip_prefix('*').unwrap_or(name);
            let Some(digest) = Digest::parse_hex(hex) else {
                continue;
            };
            if sums
                .insert(name.to_owned(), digest)
                .is_some_and(|d| d != digest)
            {
                return Err(format!("the checksums list {name} twice, differently"));
            }
        }
        Ok(Self(sums))
    }

    fn get(&self, name: &str) -> Option<Digest> {
        self.0.get(name).copied()
    }
}

/// Who owns the installed binary, and so who replaces it
#[derive(Clone, Debug, PartialEq, Eq)]
enum Owner {
    /// install.sh, install.ps1, a release archive or a hand copy: this command replaces it
    Standalone,
    Homebrew,
    /// A Nix store path, which is read-only and changes only through Nix
    Nix,
    /// `cargo install` into `root`, as cargo was told it, whose bin/ holds the binary
    Cargo {
        root: PathBuf,
    },
    Npm(NpmScope),
}

/// Which npm install a binary under node_modules belongs to
#[derive(Clone, Debug, PartialEq, Eq)]
enum NpmScope {
    /// `npm install -g`, under `prefix` (`prefix`/lib/node_modules, or `prefix`/node_modules on
    /// Windows), which need not be npm's current global prefix
    Global { prefix: PathBuf },
    /// A dependency in `project`/node_modules
    Local {
        project: PathBuf,
        manifest: Manifest,
    },
    /// A hoisted dependency in an npm workspace root's node_modules
    Workspace {
        root: PathBuf,
        target: WorkspaceTarget,
    },
    /// npx's cache, which `npx warpspec@latest` refreshes
    Npx,
}

/// Which workspace member(s) declare warpspec when it is hoisted to the workspace root
#[derive(Clone, Debug, PartialEq, Eq)]
enum WorkspaceTarget {
    /// Exactly one workspace member declares warpspec in its package.json
    Member(String),
    /// Multiple members (or root plus members) declare warpspec, or none could be matched
    Ambiguous {
        includes_root: bool,
        members: Vec<String>,
    },
    /// Some workspace patterns use glob syntax this matcher does not read (extglobs, escapes,
    /// POSIX classes, braces it does not expand), so the members they name, and so who declares warpspec, are unknown
    Unresolved {
        includes_root: bool,
        /// The members the patterns it could read name that declare warpspec
        members: Vec<String>,
        patterns: Vec<String>,
    },
}

/// Whether a local npm install's directory has a package.json that records it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Manifest {
    PackageJson,
    /// Installed with `--no-save` into a directory without one, which a plain `npm install`
    /// would give a package.json
    Absent,
}

/// Whether `upgrade` may replace an install its owner manages
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replace {
    Yes,
    /// Only with `--force`, which leaves the owner's records stale
    Forced,
    Never,
}

/// The release an upgrade asks for
#[derive(Clone, Copy)]
enum Wanted<'a> {
    Latest,
    Tag(&'a Version),
}

impl Owner {
    /// The command that installs `wanted` where this install is
    fn upgrade_command(&self, wanted: Wanted<'_>) -> String {
        self.upgrade_command_for(wanted, cfg!(windows))
    }

    fn upgrade_command_for(&self, wanted: Wanted<'_>, windows: bool) -> String {
        let quote = |path: &Path| quote_arg(&path.to_string_lossy(), windows);
        let npm_spec = match wanted {
            Wanted::Latest => "warpspec@latest".to_owned(),
            Wanted::Tag(v) => format!("warpspec@{v}"),
        };
        match self {
            Self::Standalone => match wanted {
                Wanted::Latest => "warpspec upgrade".to_owned(),
                Wanted::Tag(v) => format!("warpspec upgrade --version {}", v.tag()),
            },
            Self::Homebrew => "brew upgrade warpspec".to_owned(),
            Self::Nix => "the Nix profile or configuration that installed it".to_owned(),
            // --root names this install, as CARGO_INSTALL_ROOT or install.root could send a
            // bare `cargo install` elsewhere
            // from crates.io, where every release from FIRST_ON_CRATES_IO on is published (a
            // version without an operator installs exactly that version), else from the tag
            Self::Cargo { root } => {
                let source = match wanted {
                    Wanted::Latest => String::new(),
                    Wanted::Tag(v) if v.on_crates_io() => format!(" --version {v}"),
                    Wanted::Tag(v) => format!(" --git https://github.com/{REPO} --tag {}", v.tag()),
                };
                format!(
                    "cargo install --locked --force --root {}{source} warpspec",
                    quote(root)
                )
            }
            // --prefix names this install's prefix, which `npm install -g` alone may not
            Self::Npm(NpmScope::Global { prefix }) => {
                format!("npm install -g --prefix {} {npm_spec}", quote(prefix))
            }
            // --prefix targets the project without `cd ... &&`, which Windows PowerShell 5.1
            // rejects and cmd.exe refuses for UNC paths
            Self::Npm(NpmScope::Local { project, manifest }) => {
                let flags = match manifest {
                    Manifest::PackageJson => "",
                    Manifest::Absent => " --no-save --package-lock=false",
                };
                format!("npm --prefix {} install{flags} {npm_spec}", quote(project))
            }
            Self::Npm(NpmScope::Workspace { root, target }) => match target {
                WorkspaceTarget::Member(member) => format!(
                    "npm --prefix {} install --workspace={} {npm_spec}",
                    quote(root),
                    quote(Path::new(member))
                ),
                WorkspaceTarget::Ambiguous {
                    includes_root,
                    members,
                } => {
                    let base = format!(
                        "npm --prefix {} install --workspace=<member> {npm_spec}",
                        quote(root)
                    );
                    if members.is_empty() {
                        base
                    } else if *includes_root {
                        format!(
                            "{base} (workspace root and members: {})",
                            members.join(", ")
                        )
                    } else {
                        format!("{base} (members: {})", members.join(", "))
                    }
                }
                WorkspaceTarget::Unresolved {
                    includes_root,
                    members,
                    patterns,
                } => {
                    let mut known = Vec::new();
                    if *includes_root {
                        known.push("the workspace root".to_owned());
                    }
                    known.extend(members.iter().cloned());
                    let found = if known.is_empty() {
                        String::new()
                    } else {
                        format!("; it is declared by {} and maybe others", known.join(", "))
                    };
                    format!(
                        "npm --prefix {} install --workspace=<member> {npm_spec} (warpspec could not read the workspace patterns {}, so it cannot tell which members declare warpspec{found})",
                        quote(root),
                        patterns.join(", ")
                    )
                }
            },
            Self::Npm(NpmScope::Npx) => format!("npx {npm_spec}"),
        }
    }

    fn replace(&self) -> Replace {
        match self {
            Self::Standalone => Replace::Yes,
            Self::Cargo { .. } => Replace::Forced,
            Self::Homebrew | Self::Nix | Self::Npm(_) => Replace::Never,
        }
    }

    fn name(&self) -> &'static str {
        match self {
            Self::Standalone => "a standalone install",
            Self::Homebrew => "Homebrew",
            Self::Nix => "Nix",
            Self::Cargo { .. } => "cargo",
            Self::Npm(_) => "npm",
        }
    }
}

/// `text` as one shell argument: bare when it holds only characters no shell treats specially,
/// else quoted (single quotes on Unix, double quotes on Windows, whose paths cannot hold `"`)
fn quote_arg(text: &str, windows: bool) -> String {
    let text = if windows {
        plain_windows_path(text)
    } else {
        text.to_owned()
    };
    let safe = !text.is_empty()
        && text.chars().all(|c| {
            c.is_ascii_alphanumeric() || "/._-+:,@%".contains(c) || (windows && c == '\\')
        });
    if safe {
        text
    } else if windows {
        format!("\"{text}\"")
    } else {
        format!("'{}'", text.replace('\'', r"'\''"))
    }
}

/// A canonical Windows path without the verbatim prefix, which cmd and PowerShell need not
/// see: `\\?\UNC\server\share` is the network path `\\server\share`, and `\\?\C:\x` is `C:\x`
fn plain_windows_path(text: &str) -> String {
    if let Some(unc) = text.strip_prefix(r"\\?\UNC\") {
        format!(r"\\{unc}")
    } else {
        text.strip_prefix(r"\\?\").unwrap_or(text).to_owned()
    }
}

/// The installed warpspec: its real path, symlinks resolved, and who owns it
struct Install {
    exe: PathBuf,
    dir: PathBuf,
    owner: Owner,
}

impl Install {
    fn locate() -> Result<Self, String> {
        let invoked = std::env::current_exe().map_err(|e| format!("find this executable: {e}"))?;
        // Homebrew links bin/warpspec into its Cellar; replacing the link would break brew's
        // own bookkeeping, so the owner is judged by where the file really is
        let exe = std::fs::canonicalize(&invoked)
            .map_err(|e| format!("resolve {}: {e}", invoked.display()))?;
        let dir = exe
            .parent()
            .ok_or_else(|| format!("{} has no directory", exe.display()))?
            .to_path_buf();
        let env = Env::current();
        let place = Place {
            dir: dir.clone(),
            invoked: invoked_dirs(&invoked, &exe),
        };
        let owner = owner_of(&place, &env);
        Ok(Self { exe, dir, owner })
    }
}

/// The directories this binary was started from before symlinks were resolved: the one
/// `current_exe` names (already resolved on Linux) and argv[0]'s, whether it names a path or
/// a bare command found on PATH. A cargo root reached through a linked bin/ keeps its records
/// beside the link
fn invoked_dirs(current: &Path, canonical_exe: &Path) -> Vec<PathBuf> {
    let argv0 = std::env::args_os().next().and_then(|raw| {
        resolve_argv0(
            Path::new(&raw),
            canonical_exe,
            std::env::var_os("PATH").as_deref(),
            std::env::var_os("PATHEXT").as_deref(),
        )
    });
    [Some(current.to_path_buf()), argv0]
        .into_iter()
        .flatten()
        .filter_map(|p| p.parent().map(Path::to_path_buf))
        .collect()
}

/// Resolves `argv0` without following symlinks on its parent directory, returning the path only
/// when it resolves to `canonical_exe`
fn resolve_argv0(
    argv0: &Path,
    canonical_exe: &Path,
    path_env: Option<&std::ffi::OsStr>,
    pathext_env: Option<&std::ffi::OsStr>,
) -> Option<PathBuf> {
    let matches_exe =
        |cand: &Path| std::fs::canonicalize(cand).ok().as_deref() == Some(canonical_exe);
    if argv0.components().count() > 1 {
        let abs = std::path::absolute(argv0).ok()?;
        return matches_exe(&abs).then_some(abs);
    }
    if !matches!(
        argv0.components().next(),
        Some(std::path::Component::Normal(_))
    ) {
        return None;
    }
    let path_env = path_env?;
    for dir in std::env::split_paths(path_env) {
        for cand in path_candidates(&dir, argv0, pathext_env) {
            if is_executable_file(&cand) && matches_exe(&cand) {
                return std::path::absolute(&cand).ok();
            }
        }
    }
    None
}

/// Candidate paths for a bare command name in one PATH directory
fn path_candidates(dir: &Path, name: &Path, pathext_env: Option<&std::ffi::OsStr>) -> Vec<PathBuf> {
    #[cfg(not(windows))]
    {
        let _ = pathext_env;
        vec![dir.join(name)]
    }
    #[cfg(windows)]
    {
        let mut out = vec![dir.join(name)];
        let default = std::ffi::OsStr::new(".COM;.EXE;.BAT;.CMD");
        let raw = pathext_env.filter(|v| !v.is_empty()).unwrap_or(default);
        let raw_text = raw.to_string_lossy();
        for ext in raw_text.split(';').filter(|e| !e.is_empty()) {
            let mut file = name.as_os_str().to_os_string();
            file.push(ext);
            out.push(dir.join(file));
        }
        out
    }
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = std::fs::metadata(path) else {
        return false;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.is_file() && meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        meta.is_file()
    }
}

/// Where the installed binary is: its canonical directory, and the directories it was invoked
/// from, which may reach it through links
struct Place {
    dir: PathBuf,
    invoked: Vec<PathBuf>,
}

/// The environment the owner is judged in: cargo's configured roots and the Nix store
struct Env {
    cargo_roots: Vec<CargoRoot>,
    nix_store: PathBuf,
}

impl Env {
    fn current() -> Self {
        let var = |name| {
            std::env::var_os(name)
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
        };
        Self {
            cargo_roots: cargo_roots(var("CARGO_HOME"), var("CARGO_INSTALL_ROOT")),
            // compared with the binary's resolved directory, so resolved too where it exists
            nix_store: var("NIX_STORE_DIR")
                .map(|d| std::fs::canonicalize(&d).unwrap_or(d))
                .unwrap_or_else(|| PathBuf::from("/nix/store")),
        }
    }
}

/// A cargo install root as cargo is told it, with its bin/ resolved for matching
#[derive(Clone, Debug)]
struct CargoRoot {
    root: PathBuf,
    bin: PathBuf,
}

impl CargoRoot {
    fn new(root: PathBuf) -> Option<Self> {
        let bin = std::fs::canonicalize(root.join("bin")).ok()?;
        Some(Self { root, bin })
    }
}

/// cargo's configured install roots: `$CARGO_INSTALL_ROOT`, `install.root` in cargo's own
/// config.toml, and `$CARGO_HOME` (else `~/.cargo`), in cargo's order of precedence
fn cargo_roots(cargo_home: Option<PathBuf>, install_root: Option<PathBuf>) -> Vec<CargoRoot> {
    let home = cargo_home.or_else(|| home_dir().map(|h| h.join(".cargo")));
    let configured = home.as_deref().and_then(config_install_root);
    [install_root, configured, home]
        .into_iter()
        .flatten()
        .filter_map(CargoRoot::new)
        .collect()
}

/// `install.root` from `cargo_home`/config.toml (or the older `config`); a relative path is
/// relative to the directory holding `cargo_home`, as cargo reads it
fn config_install_root(cargo_home: &Path) -> Option<PathBuf> {
    #[derive(serde::Deserialize)]
    struct Config {
        install: Option<InstallConfig>,
    }
    #[derive(serde::Deserialize)]
    struct InstallConfig {
        root: Option<PathBuf>,
    }
    let text = ["config.toml", "config"]
        .iter()
        .find_map(|name| std::fs::read_to_string(cargo_home.join(name)).ok())?;
    let root = toml::from_str::<Config>(&text).ok()?.install?.root?;
    if root.is_absolute() {
        Some(root)
    } else {
        Some(cargo_home.parent().unwrap_or(cargo_home).join(root))
    }
}

/// The binary names cargo's install records in `root` list, from `.crates.toml` and
/// `.crates2.json` as `cargo install` writes them; a missing or unreadable record lists none
fn cargo_recorded_bins(root: &Path) -> BTreeSet<String> {
    #[derive(serde::Deserialize)]
    struct CratesToml {
        #[serde(default)]
        v1: BTreeMap<String, Vec<String>>,
    }
    #[derive(serde::Deserialize)]
    struct Crates2 {
        #[serde(default)]
        installs: BTreeMap<String, Crates2Install>,
    }
    #[derive(serde::Deserialize)]
    struct Crates2Install {
        #[serde(default)]
        bins: Vec<String>,
    }
    let read = |name| std::fs::read_to_string(root.join(name)).ok();
    let v1 = read(".crates.toml")
        .and_then(|t| toml::from_str::<CratesToml>(&t).ok())
        .into_iter()
        .flat_map(|c| c.v1.into_values().flatten());
    let v2 = read(".crates2.json")
        .and_then(|t| serde_json::from_str::<Crates2>(&t).ok())
        .into_iter()
        .flat_map(|c| c.installs.into_values().flat_map(|i| i.bins));
    v1.chain(v2).collect()
}

/// The cargo root whose records list warpspec, when `dir` is that root's bin/
fn cargo_root_recording(dir: &Path) -> Option<PathBuf> {
    if dir.file_name().is_none_or(|n| n != "bin") {
        return None;
    }
    let root = dir.parent()?;
    let bins = cargo_recorded_bins(root);
    // cargo records Windows binaries with their suffix
    [BIN.to_owned(), format!("{BIN}.exe")]
        .iter()
        .any(|name| bins.contains(name))
        .then(|| root.to_path_buf())
}

fn home_dir() -> Option<PathBuf> {
    let var = if cfg!(windows) { "USERPROFILE" } else { "HOME" };
    std::env::var_os(var)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

/// Who owns a binary at `place`
fn owner_of(place: &Place, env: &Env) -> Owner {
    let dir = &place.dir;
    let names: Vec<_> = dir.components().map(|c| c.as_os_str()).collect();
    if names.iter().any(|n| *n == "Cellar") {
        Owner::Homebrew
    } else if dir.starts_with(&env.nix_store) {
        Owner::Nix
    } else if let Some(at) = names.iter().position(|n| *n == "node_modules") {
        Owner::Npm(npm_scope(dir.components().take(at).collect(), &names))
    } else if let Some(root) = place
        .invoked
        .iter()
        .chain([dir])
        .find_map(|d| cargo_root_recording(d))
    {
        // the root whose records list this install wins over a configured root whose bin/
        // only links to the same directory: upgrading through that one would leave these
        // records stale
        Owner::Cargo { root }
    } else if let Some(c) = env.cargo_roots.iter().find(|c| c.bin == *dir) {
        // the root as configured, which a linked bin/ resolves away from
        Owner::Cargo {
            root: c.root.clone(),
        }
    } else {
        Owner::Standalone
    }
}

/// Which npm install owns a binary under `parent`/node_modules
fn npm_scope(parent: PathBuf, names: &[&std::ffi::OsStr]) -> NpmScope {
    if names.iter().any(|n| *n == "_npx") {
        return NpmScope::Npx;
    }
    let manifest_path = parent.join("package.json");
    if manifest_path.is_file() {
        if let Some(target) = npm_workspace_target(&parent, &manifest_path) {
            return NpmScope::Workspace {
                root: parent,
                target,
            };
        }
        return NpmScope::Local {
            project: parent,
            manifest: Manifest::PackageJson,
        };
    }
    // a global install keeps packages in prefix/lib/node_modules on Unix and links its
    // commands into prefix/bin; on Windows the packages are in prefix/node_modules and the
    // command shims beside them
    let global_prefix = if cfg!(windows) {
        parent
            .join(format!("{BIN}.cmd"))
            .is_file()
            .then(|| parent.clone())
    } else {
        (parent.file_name().is_some_and(|n| n == "lib"))
            .then(|| parent.parent().map(Path::to_path_buf))
            .flatten()
            .filter(|prefix| links_global_command(prefix, &parent))
    };
    match global_prefix {
        Some(prefix) => NpmScope::Global { prefix },
        None => NpmScope::Local {
            project: parent,
            manifest: Manifest::Absent,
        },
    }
}

/// Whether `prefix`/bin/warpspec is the command of the warpspec package in `lib`/node_modules,
/// as `npm install -g` links it. A project directory that happens to be named lib has no such
/// command beside it, and a global upgrade command there would install a separate copy
fn links_global_command(prefix: &Path, lib: &Path) -> bool {
    let (Ok(command), Ok(package)) = (
        std::fs::canonicalize(prefix.join("bin").join(BIN)),
        std::fs::canonicalize(lib.join("node_modules").join(BIN)),
    ) else {
        return false;
    };
    command.starts_with(package)
}

/// Identifies the workspace member(s) depending on warpspec when `manifest_path` defines npm
/// workspaces; returns None when the project is not a workspace root or only the root itself
/// depends on warpspec, which is never assumed while a pattern could not be read
fn npm_workspace_target(root: &Path, manifest_path: &Path) -> Option<WorkspaceTarget> {
    let text = std::fs::read_to_string(manifest_path).ok()?;
    let pkg: serde_json::Value = serde_json::from_str(&text).ok()?;
    let patterns = workspace_patterns(&pkg)?;
    if patterns.is_empty() {
        return None;
    }
    let root_depends = package_depends_on_warpspec(&pkg);
    let WorkspaceMembers {
        members,
        unresolved,
    } = find_warpspec_workspace_members(root, &patterns);
    if !unresolved.is_empty() {
        return Some(WorkspaceTarget::Unresolved {
            includes_root: root_depends,
            members,
            patterns: unresolved,
        });
    }
    match (root_depends, members.as_slice()) {
        (true, []) => None,
        (false, [only]) => Some(WorkspaceTarget::Member(only.clone())),
        (includes_root, _) => Some(WorkspaceTarget::Ambiguous {
            includes_root,
            members,
        }),
    }
}

fn workspace_patterns(pkg: &serde_json::Value) -> Option<Vec<String>> {
    let list = match pkg.get("workspaces")? {
        serde_json::Value::Array(arr) => arr,
        serde_json::Value::Object(map) => map.get("packages")?.as_array()?,
        _ => return None,
    };
    Some(
        list.iter()
            .filter_map(|v| v.as_str().map(str::to_owned))
            .collect(),
    )
}

fn package_depends_on_warpspec(pkg: &serde_json::Value) -> bool {
    ["dependencies", "devDependencies", "optionalDependencies"]
        .iter()
        .any(|section| {
            pkg.get(*section)
                .and_then(serde_json::Value::as_object)
                .is_some_and(|deps| deps.contains_key(BIN))
        })
}

/// The workspace members that declare warpspec, from the patterns this matcher reads, and the
/// patterns it cannot
struct WorkspaceMembers {
    members: Vec<String>,
    unresolved: Vec<String>,
}

/// One npm workspace rule, kept in declaration order so later positive patterns can re-include
/// a directory an earlier negative pattern excluded
enum WorkspaceRule {
    Include(Vec<String>),
    Exclude(Vec<String>),
}

fn find_warpspec_workspace_members(root: &Path, patterns: &[String]) -> WorkspaceMembers {
    // npm matches workspaces with brace expansion, so `packages/{a,b}` names two patterns,
    // and applies inclusions and `!` exclusions in declaration order
    let mut rules = Vec::new();
    let mut unresolved = Vec::new();
    for raw in patterns {
        let (negated, body) = match raw.strip_prefix('!') {
            Some(rest) => (true, rest),
            None => (false, raw.as_str()),
        };
        let expanded = expand_braces(body);
        if !expanded.iter().all(|p| glob_supported(p)) {
            unresolved.push(raw.clone());
            continue;
        }
        for pat in expanded {
            let segs: Vec<String> = normalize_pattern(&pat)
                .into_iter()
                .map(str::to_owned)
                .collect();
            if segs.is_empty() {
                continue;
            }
            if negated {
                rules.push(WorkspaceRule::Exclude(segs));
            } else {
                rules.push(WorkspaceRule::Include(segs));
            }
        }
    }

    let mut dirs = BTreeSet::new();
    for rule in &rules {
        match rule {
            WorkspaceRule::Include(pat) => {
                let refs: Vec<&str> = pat.iter().map(String::as_str).collect();
                collect_matching_dirs(root, root, &refs, &mut dirs);
            }
            WorkspaceRule::Exclude(pat) => {
                let refs: Vec<&str> = pat.iter().map(String::as_str).collect();
                dirs.retain(|dir| {
                    let Ok(rel) = dir.strip_prefix(root) else {
                        return false;
                    };
                    let rel_segs: Vec<String> = rel
                        .components()
                        .filter_map(|c| match c {
                            std::path::Component::Normal(s) => {
                                Some(s.to_string_lossy().into_owned())
                            }
                            _ => None,
                        })
                        .collect();
                    let rel_refs: Vec<&str> = rel_segs.iter().map(String::as_str).collect();
                    !segments_match(&refs, &rel_refs)
                });
            }
        }
    }

    let mut selectors = BTreeSet::new();
    for dir in dirs {
        let Ok(rel) = dir.strip_prefix(root) else {
            continue;
        };
        let rel_segs: Vec<String> = rel
            .components()
            .filter_map(|c| match c {
                std::path::Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
                _ => None,
            })
            .collect();
        let rel_refs: Vec<&str> = rel_segs.iter().map(String::as_str).collect();
        let Ok(text) = std::fs::read_to_string(dir.join("package.json")) else {
            continue;
        };
        let Ok(pkg) = serde_json::from_str::<serde_json::Value>(&text) else {
            continue;
        };
        if package_depends_on_warpspec(&pkg) {
            let selector = pkg
                .get("name")
                .and_then(serde_json::Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .unwrap_or_else(|| rel_refs.join("/"));
            selectors.insert(selector);
        }
    }
    WorkspaceMembers {
        members: selectors.into_iter().collect(),
        unresolved,
    }
}

/// Whether the brace-expanded `pattern` uses only glob syntax this matcher reads as npm's
/// glob does: `*`, `?`, `**`, and bracket classes such as `[ab]`, `[a-z]` and `[!a]`. An
/// extglob (`@(a|b)`, `!(a)`, `+(a)`, `*(a)`, `?(a)`), an escape, a POSIX class (`[[:alpha:]]`),
/// an unclosed bracket or a brace [`expand_braces`] left in place (a sequence it does not
/// expand, such as `{01..10}`) is not read
fn glob_supported(pattern: &str) -> bool {
    let chars: Vec<char> = pattern.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '\\' | '(' | ')' | '|' | '{' | '}' => return false,
            '[' => match class_end(&chars, i) {
                Some(end) if !chars[i..end].contains(&'/') => {
                    let body: String = chars[i + 1..end].iter().collect();
                    if body.contains("[:") || body.contains("[.") || body.contains("[=") {
                        return false;
                    }
                    i = end;
                }
                _ => return false,
            },
            _ => {}
        }
        i += 1;
    }
    true
}

/// The index of the `]` closing the bracket class that opens at `open`; a `]` first in the
/// class, after any `!` or `^`, is a member of it
fn class_end(chars: &[char], open: usize) -> Option<usize> {
    let mut i = open + 1;
    if matches!(chars.get(i), Some('!' | '^')) {
        i += 1;
    }
    if chars.get(i) == Some(&']') {
        i += 1;
    }
    (i..chars.len()).find(|&j| chars[j] == ']')
}

/// The most items one brace sequence expands to; a larger one is left unexpanded, so its
/// pattern is unresolved rather than listed
const MAX_BRACE_SEQUENCE: u64 = 1024;

/// The items of a brace sequence's `body` as npm's brace expansion lists them: an integer
/// range `1..3` (`1`, `2`, `3`) or a range of letters of one case `a..c`, either with an
/// optional step (`1..9..2`), counting down when the end is below the start. None for any
/// other body, including a zero-padded range such as `01..10` and a letter range across
/// cases, whose items this matcher does not list as npm does
fn brace_sequence(body: &str) -> Option<Vec<String>> {
    let parts: Vec<&str> = body.split("..").collect();
    let (from, to, step) = match parts.as_slice() {
        [from, to] => (*from, *to, None),
        [from, to, step] => (*from, *to, Some(*step)),
        _ => return None,
    };
    let step = match step {
        None => 1,
        // npm never finishes a sequence with a zero step
        Some(s) => match parse_brace_int(s)?.unsigned_abs() {
            0 => return None,
            n => n,
        },
    };
    if let (Some(a), Some(b)) = (parse_brace_int(from), parse_brace_int(to)) {
        // a padded endpoint pads every item, which this matcher leaves to npm
        let padded = |s: &str| {
            s.trim_start_matches('-').len() > 1 && s.trim_start_matches('-').starts_with('0')
        };
        if padded(from) || padded(to) || a.abs_diff(b) / step >= MAX_BRACE_SEQUENCE {
            return None;
        }
        return Some(stepped(a, b, step).map(|n| n.to_string()).collect());
    }
    let letter = |s: &str| {
        let mut chars = s.chars();
        match (chars.next(), chars.next()) {
            (Some(c), None) if c.is_ascii_alphabetic() => Some(c),
            _ => None,
        }
    };
    let (a, b) = (letter(from)?, letter(to)?);
    if a.is_ascii_lowercase() != b.is_ascii_lowercase() {
        return None;
    }
    Some(
        stepped(i64::from(a as u8), i64::from(b as u8), step)
            .map(|n| char::from(n as u8).to_string())
            .collect(),
    )
}

/// A brace sequence endpoint or step: an optional `-` and ASCII digits
fn parse_brace_int(s: &str) -> Option<i64> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

/// `from` to `to` inclusive by `step`, counting down when `to` is below `from`
fn stepped(from: i64, to: i64, step: u64) -> impl Iterator<Item = i64> {
    let count = from.abs_diff(to) / step;
    let down = to < from;
    // each item lies between `from` and `to`, so it fits back in an i64
    (0..=count).map(move |k| {
        let off = i128::from(k) * i128::from(step);
        let n = if down {
            i128::from(from) - off
        } else {
            i128::from(from) + off
        };
        i64::try_from(n).expect("an item between the endpoints")
    })
}

/// Maximum cumulative patterns [`expand_braces`] produces before leaving a pattern literal
const MAX_BRACE_EXPANSIONS: usize = MAX_BRACE_SEQUENCE as usize;
/// Maximum brace-expansion recursion depth before leaving a pattern literal
const MAX_BRACE_DEPTH: usize = 32;

/// The patterns `pattern` stands for after brace expansion, as npm's glob expands them: each
/// `{a,b}` with a top-level comma becomes one pattern per alternative, nested braces included,
/// and each sequence [`brace_sequence`] reads becomes one pattern per item. Other braces,
/// braces without a match, and patterns whose expansion exceeds [`MAX_BRACE_EXPANSIONS`] or
/// [`MAX_BRACE_DEPTH`] stay literal, which [`glob_supported`] then refuses
fn expand_braces(pattern: &str) -> Vec<String> {
    let mut out = Vec::new();
    if expand_braces_into(pattern, 0, &mut out) {
        out
    } else {
        vec![pattern.to_owned()]
    }
}

fn expand_braces_into(pattern: &str, recursion_depth: usize, out: &mut Vec<String>) -> bool {
    if recursion_depth >= MAX_BRACE_DEPTH {
        return false;
    }
    for (open, _) in pattern.match_indices('{') {
        let mut depth = 0usize;
        let mut commas = Vec::new();
        let mut close = None;
        for (i, c) in pattern[open..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(open + i);
                        break;
                    }
                }
                ',' if depth == 1 => commas.push(open + i),
                _ => {}
            }
        }
        let Some(close) = close else {
            break;
        };
        let (pre, post) = (&pattern[..open], &pattern[close + 1..]);
        if commas.is_empty() {
            let Some(items) = brace_sequence(&pattern[open + 1..close]) else {
                continue;
            };
            for item in &items {
                if !expand_braces_into(&format!("{pre}{item}{post}"), recursion_depth + 1, out) {
                    return false;
                }
            }
            return true;
        }
        let starts = std::iter::once(open + 1).chain(commas.iter().map(|c| c + 1));
        let ends = commas.iter().copied().chain(std::iter::once(close));
        for (s, e) in starts.zip(ends) {
            if !expand_braces_into(
                &format!("{pre}{}{post}", &pattern[s..e]),
                recursion_depth + 1,
                out,
            ) {
                return false;
            }
        }
        return true;
    }
    if out.len() >= MAX_BRACE_EXPANSIONS {
        return false;
    }
    out.push(pattern.to_owned());
    true
}

fn normalize_pattern(raw: &str) -> Vec<&str> {
    let mut trimmed = raw.trim();
    while let Some(rest) = trimmed.strip_prefix("./") {
        trimmed = rest;
    }
    trimmed
        .trim_end_matches('/')
        .split('/')
        .filter(|s| !s.is_empty() && *s != ".")
        .collect()
}

fn collect_matching_dirs(
    root: &Path,
    current: &Path,
    segments: &[&str],
    out: &mut BTreeSet<PathBuf>,
) {
    let Some((&head, tail)) = segments.split_first() else {
        if current != root && current.join("package.json").is_file() {
            out.insert(current.to_path_buf());
        }
        return;
    };
    if head == "**" {
        collect_matching_dirs(root, current, tail, out);
        let Ok(entries) = std::fs::read_dir(current) else {
            return;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if !ft.is_dir() {
                continue;
            }
            // npm's glob never walks `**` into a dot directory
            let name = entry.file_name();
            if name == "node_modules" || name.to_string_lossy().starts_with('.') {
                continue;
            }
            collect_matching_dirs(root, &entry.path(), segments, out);
        }
        return;
    }
    if !head.contains(['*', '?', '[']) {
        if head == ".." || head == "node_modules" || head == ".git" {
            return;
        }
        let next = current.join(head);
        if next.is_dir() {
            collect_matching_dirs(root, &next, tail, out);
        }
        return;
    }
    let Ok(entries) = std::fs::read_dir(current) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        if !ft.is_dir() {
            continue;
        }
        let name = entry.file_name();
        if name == "node_modules" || name == ".git" {
            continue;
        }
        if wildcard_match(head, &name.to_string_lossy()) {
            collect_matching_dirs(root, &entry.path(), tail, out);
        }
    }
}

fn segments_match(pattern: &[&str], path: &[&str]) -> bool {
    match (pattern.split_first(), path.split_first()) {
        (None, None) => true,
        (Some((&"**", pat_tail)), _) => {
            segments_match(pat_tail, path)
                || (!path.is_empty() && segments_match(pattern, &path[1..]))
        }
        (Some((&pat_head, pat_tail)), Some((&path_head, path_tail))) => {
            wildcard_match(pat_head, path_head) && segments_match(pat_tail, path_tail)
        }
        _ => false,
    }
}

/// Whether the path segment `text` matches the glob segment `pattern` (`*`, `?` and bracket
/// classes), as npm's glob matches it: a wildcard never matches a leading dot, which only a
/// pattern that starts with one does
fn wildcard_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    if t.first() == Some(&'.') && p.first() != Some(&'.') {
        return false;
    }
    // the length of the single-character element at `pi` and whether it matches `c`
    let one = |pi: usize, c: char| -> Option<(usize, bool)> {
        match p[pi] {
            '?' => Some((1, true)),
            '[' => {
                let end = class_end(&p, pi)?;
                Some((end + 1 - pi, class_matches(&p[pi + 1..end], c)))
            }
            '*' => None,
            literal => Some((1, literal == c)),
        }
    };
    let (mut pi, mut ti) = (0, 0);
    let mut star: Option<(usize, usize)> = None;
    while ti < t.len() {
        if pi < p.len()
            && p[pi] != '*'
            && let Some((len, true)) = one(pi, t[ti])
        {
            pi += len;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star = Some((pi, ti));
            pi += 1;
        } else if let Some((star_pi, star_ti)) = star {
            pi = star_pi + 1;
            ti = star_ti + 1;
            star = Some((star_pi, ti));
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

/// Whether `c` is in the bracket class whose body (between `[` and `]`) is `body`: single
/// characters and `a-z` ranges, negated by a leading `!` or `^`
fn class_matches(body: &[char], c: char) -> bool {
    let (negated, body) = match body.split_first() {
        Some(('!' | '^', rest)) => (true, rest),
        _ => (false, body),
    };
    let mut i = 0;
    let mut found = false;
    while i < body.len() {
        if i + 2 < body.len() && body[i + 1] == '-' {
            found |= (body[i]..=body[i + 2]).contains(&c);
            i += 3;
        } else {
            found |= body[i] == c;
            i += 1;
        }
    }
    found != negated
}

/// Where a release's metadata and assets come from
struct Source {
    api: String,
    download: String,
    /// Whether plain HTTP may be used, only for a base set by environment
    allow_http: bool,
}

impl Source {
    fn from_env() -> Self {
        let var = |name| std::env::var(name).ok().filter(|v| !v.is_empty());
        let api = var(API_ENV);
        let download = var(DOWNLOAD_ENV);
        let allow_http = api.is_some() || download.is_some();
        Self {
            api: api.unwrap_or_else(|| format!("https://api.github.com/repos/{REPO}")),
            download: download
                .unwrap_or_else(|| format!("https://github.com/{REPO}/releases/download")),
            allow_http,
        }
    }

    /// Downloads `url` to `dest`
    fn fetch(&self, url: &str, dest: &Path) -> Result<(), String> {
        let protocols = if self.allow_http {
            "=http,https"
        } else {
            "=https"
        };
        let out = crate::proc::output(
            Command::new("curl")
                .args(["--proto", protocols, "-fsSL", "--retry", "2"])
                .args(["-w", "%{http_code}", "-o"])
                .arg(dest)
                .arg(url),
        )
        .map_err(|e| format!("run curl: {e}"))?;
        if out.status.success() {
            return Ok(());
        }
        // curl exits 22 when -f turns an HTTP error into a failure, and -w still prints the code
        let http = String::from_utf8_lossy(&out.stdout)
            .trim()
            .parse::<u16>()
            .ok();
        match (out.status.code(), http) {
            (Some(22), Some(404)) => Err(format!("download {url}: not found (HTTP 404)")),
            _ => Err(format!(
                "download {url}: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            )),
        }
    }

    /// The latest published release's version, as GitHub's API names it (never a prerelease)
    fn latest(&self, scratch: &Path) -> Result<Version, String> {
        #[derive(serde::Deserialize)]
        struct Release {
            tag_name: String,
        }
        let url = format!("{}/releases/latest", self.api);
        let dest = scratch.join("latest.json");
        self.fetch(&url, &dest)?;
        let text =
            std::fs::read_to_string(&dest).map_err(|e| format!("read {}: {e}", dest.display()))?;
        let release: Release = serde_json::from_str(&text)
            .map_err(|e| format!("{url} is not a GitHub release: {e}"))?;
        Version::parse(&release.tag_name)
    }

    /// Fails unless GitHub has a published release with exactly this tag
    fn require_release(&self, version: &Version, scratch: &Path) -> Result<(), String> {
        #[derive(serde::Deserialize)]
        struct Release {
            tag_name: String,
        }
        let url = format!("{}/releases/tags/{}", self.api, version.tag());
        let dest = scratch.join("release.json");
        self.fetch(&url, &dest)
            .map_err(|e| format!("no release {}: {e}", version.tag()))?;
        let text =
            std::fs::read_to_string(&dest).map_err(|e| format!("read {}: {e}", dest.display()))?;
        let release: Release = serde_json::from_str(&text)
            .map_err(|e| format!("{url} is not a GitHub release: {e}"))?;
        if release.tag_name == version.tag() {
            Ok(())
        } else {
            Err(format!(
                "{url} names release {}, not {}",
                release.tag_name,
                version.tag()
            ))
        }
    }

    fn asset_url(&self, version: &Version, asset: &str) -> String {
        format!("{}/{}/{asset}", self.download, version.tag())
    }

    /// The archive's digest from the release's `SHA256SUMS.txt`
    fn expected_digest(
        &self,
        version: &Version,
        archive: &str,
        scratch: &Path,
    ) -> Result<Digest, String> {
        let sums = scratch.join(SUMS);
        self.fetch(&self.asset_url(version, SUMS), &sums)?;
        let text = std::fs::read_to_string(&sums).map_err(|e| format!("read {SUMS}: {e}"))?;
        Checksums::parse(&text)?
            .get(archive)
            .ok_or_else(|| format!("{SUMS} of {} lists no {archive}", version.tag()))
    }
}

/// Whether the installed version needs replacing
#[derive(Debug, PartialEq, Eq)]
enum Status {
    UpToDate,
    Available,
    /// The installed version is newer than the latest release, as a build from master is
    Ahead,
}

fn status(installed: &Version, release: &Version) -> Status {
    match installed.cmp(release) {
        Ordering::Less => Status::Available,
        Ordering::Equal => Status::UpToDate,
        Ordering::Greater => Status::Ahead,
    }
}

pub fn run(args: &UpgradeArgs) -> ExitCode {
    match upgrade(args, &mut download::Terminal) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("warpspec: {e}");
            ExitCode::from(1)
        }
    }
}

fn upgrade(args: &UpgradeArgs, prompt: &mut impl download::Prompt) -> Result<(), String> {
    if args.print_generator {
        println!("{GENERATOR_MARKER}");
        return Ok(());
    }
    let installed = Version::parse(env!("CARGO_PKG_VERSION")).expect("the crate version parses");
    let install = Install::locate()?;
    let requested = args.tag.as_deref().map(Version::requested).transpose()?;
    let asked = requested.as_ref().map_or(Wanted::Latest, Wanted::Tag);
    let replace = install.owner.replace();
    let blocked = match replace {
        Replace::Yes => false,
        Replace::Forced => !args.force,
        Replace::Never => true,
    };
    if blocked && !args.check {
        let mut msg = format!(
            "{} is managed by {}; upgrade it with: {}",
            install.exe.display(),
            install.owner.name(),
            install.owner.upgrade_command(asked)
        );
        if replace == Replace::Forced {
            msg.push_str(" (or pass --force to replace it anyway)");
        }
        return Err(msg);
    }
    let target = Target::current().ok_or_else(|| {
        "no release binary is built for this platform; build with: cargo install --locked warpspec".to_owned()
    })?;

    let source = Source::from_env();
    let scratch = scratch_dir()?;
    let wanted = match &requested {
        Some(v) => v.clone(),
        None => source.latest(scratch.path())?,
    };
    let state = status(&installed, &wanted);

    if args.check {
        if requested.is_some() {
            source.require_release(&wanted, scratch.path())?;
        }
        match state {
            Status::UpToDate => println!("warpspec {installed} is up to date"),
            Status::Ahead => {
                println!(
                    "warpspec {installed} is newer than release {}",
                    wanted.tag()
                )
            }
            Status::Available => {
                println!(
                    "warpspec {} is available (installed: {installed})",
                    wanted.tag()
                );
                // the tag the check named, or the latest a bare upgrade looks up
                println!("upgrade with: {}", install.owner.upgrade_command(asked));
            }
        }
        return Ok(());
    }
    // only the latest release is skipped when not newer; a named tag is installed as asked,
    // which is why an interrupted `--version TAG` upgrade is finished by repeating it, not by a
    // bare upgrade that may find nothing newer
    if requested.is_none() && state != Status::Available {
        println!(
            "warpspec {installed} is up to date (latest release {})",
            wanted.tag()
        );
        return Ok(());
    }

    if !args.yes
        && download::interactive()
        && !prompt.confirm(&format!(
            "Replace warpspec {installed} in {} with {}?",
            install.dir.display(),
            wanted.tag()
        ))
    {
        return Err("upgrade cancelled".to_owned());
    }

    let new_bin = fetch_release(&source, &wanted, target, &scratch)?;
    // one upgrade at a time per install, so two never interleave their renames
    let lock = InstallLock::acquire(&install.dir)?;
    // another upgrade may have installed a release at or past this one while this one waited
    // or downloaded, and a bare upgrade never moves the install back; a named tag still does
    if requested.is_none()
        && let Some(now) = version_report(&install.exe, BIN).version
        && now >= wanted
    {
        println!(
            "warpspec {now} is up to date (latest release {}); another upgrade installed it",
            wanted.tag()
        );
        return Ok(());
    }
    // the new binary is written in a directory of this upgrade's own beside the old one, so
    // moving it into place is a rename
    let staging = Staging::create(&lock, &install.dir)?;
    Staged::write(&staging, &new_bin, &install.exe)?
        .install()
        .map_err(SwapError::into_message)?;
    // only now that a working binary is in place can what earlier upgrades kept go
    remove_stale_staging(&lock, &install.dir, &install.exe, &staging);
    drop(staging);
    eprintln!(
        "warpspec: upgraded {installed} to {} in {}",
        wanted.tag(),
        install.dir.display()
    );
    Ok(())
}

/// An exclusive lock on the install directory's upgrade lock file, held until dropped; the
/// functions that change the install take it as proof. A check or generation holds the same
/// file shared while it runs (`install::Pinned`), so an upgrade waits for running checks too.
/// The file stays: removing it would let a waiting upgrade and a new one each hold a lock
struct InstallLock {
    _file: std::fs::File,
}

impl InstallLock {
    fn acquire(dir: &Path) -> Result<Self, String> {
        let path = dir.join(LOCK_FILE);
        let file = std::fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .map_err(|e| format!("open {}: {e}", path.display()))?;
        match file.try_lock() {
            Ok(()) => {}
            Err(std::fs::TryLockError::WouldBlock) => {
                eprintln!(
                    "warpspec: waiting for running checks and other upgrades in {} to finish",
                    dir.display()
                );
                file.lock()
                    .map_err(|e| format!("lock {}: {e}", path.display()))?;
            }
            Err(std::fs::TryLockError::Error(e)) => {
                return Err(format!("lock {}: {e}", path.display()));
            }
        }
        Ok(Self { _file: file })
    }
}

/// Downloads `version`'s archive for `target`, checks it against the release's checksums,
/// unpacks it and runs the new warpspec's `--version`. Returns the new binary's path in
/// `scratch`
fn fetch_release(
    source: &Source,
    version: &Version,
    target: Target,
    scratch: &download::TempDir,
) -> Result<PathBuf, String> {
    let archive = format!(
        "{BIN}-{}-{}.{}",
        version.tag(),
        target.triple(),
        target.archive_ext()
    );
    let expected = source.expected_digest(version, &archive, scratch.path())?;
    let archive_path = scratch.path().join(&archive);
    eprintln!("warpspec: downloading {archive}");
    source.fetch(&source.asset_url(version, &archive), &archive_path)?;
    let actual = download::sha256_file(&archive_path)?;
    if actual != expected.to_string() {
        return Err(format!(
            "checksum mismatch for {archive}: expected {expected}, got {actual}; nothing was replaced"
        ));
    }

    let unpacked = scratch.path().join(format!("unpacked-{}", version.tag()));
    std::fs::create_dir(&unpacked).map_err(|e| format!("create {}: {e}", unpacked.display()))?;
    extract(&archive_path, &unpacked)?;
    let bin = archive_entry(
        &unpacked,
        &format!("{BIN}{}", target.exe_suffix()),
        &archive,
    )?;
    check_runs(&bin, BIN, version)?;
    Ok(bin)
}

/// A staging directory in the system's temporary directory
fn scratch_dir() -> Result<download::TempDir, String> {
    private_dir_in(&std::env::temp_dir())
}

/// A new directory in `parent` that only this user can enter (mode 0700 on Unix, whatever the
/// umask), so nobody else can swap the release files between their checksum and their
/// install. The name is created exclusively, never reusing a directory someone made first
fn private_dir_in(parent: &Path) -> Result<download::TempDir, String> {
    create_private_dir(parent, "warpspec-upgrade-").map(download::TempDir)
}

/// Creates a directory named `<prefix><pid>-<time>-<attempt>` in `parent` that only this user
/// can enter, never one that already exists
pub(crate) fn create_private_dir(parent: &Path, prefix: &str) -> Result<PathBuf, String> {
    #[cfg(unix)]
    let builder = {
        use std::os::unix::fs::DirBuilderExt;
        let mut builder = std::fs::DirBuilder::new();
        builder.mode(0o700);
        builder
    };
    #[cfg(not(unix))]
    let builder = std::fs::DirBuilder::new();
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let mut last = None;
    for attempt in 0..100u32 {
        let dir = parent.join(format!("{prefix}{}-{stamp}-{attempt}", std::process::id()));
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => last = Some(e),
            Err(e) => return Err(format!("create {}: {e}", dir.display())),
        }
    }
    Err(format!(
        "create a directory in {}: {}",
        parent.display(),
        last.map_or_else(String::new, |e| e.to_string())
    ))
}

/// The unpacked archive's entry `name`, which must be a regular file
fn archive_entry(dir: &Path, name: &str, archive: &str) -> Result<PathBuf, String> {
    let path = dir.join(name);
    match std::fs::symlink_metadata(&path) {
        Ok(m) if m.file_type().is_file() => Ok(path),
        Ok(_) => Err(format!(
            "{archive}'s {name} is not a regular file; nothing was replaced"
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            Err(format!("{archive} holds no {name}; nothing was replaced"))
        }
        Err(e) => Err(format!("read {}: {e}", path.display())),
    }
}

/// Unpacks a release archive; tar on Windows is the system's bsdtar, which reads .zip
fn extract(archive: &Path, into: &Path) -> Result<(), String> {
    let mut tar = if cfg!(windows) {
        std::env::var_os("SystemRoot")
            .map(|root| Path::new(&root).join("System32").join("tar.exe"))
            .filter(|p| p.is_file())
            .map_or_else(|| Command::new("tar"), Command::new)
    } else {
        Command::new("tar")
    };
    tar.arg("-xf").arg(archive).arg("-C").arg(into);
    let out = crate::proc::output(&mut tar).map_err(|e| format!("run tar: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "unpack {}: {}",
            archive.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

/// What a binary's `--version` printed
struct VersionReport {
    text: String,
    /// The version, when the binary ran, succeeded and printed `<name> <version>`
    version: Option<Version>,
}

/// Runs `bin --version`; failing to start it is an error, any other failure a report without
/// a version
fn try_version_report(bin: &Path, name: &str) -> std::io::Result<VersionReport> {
    let out = crate::proc::output(Command::new(bin).arg("--version"))?;
    let text = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let version = text
        .strip_prefix(name)
        .and_then(|rest| rest.strip_prefix(' '))
        .and_then(|v| Version::parse(v).ok())
        .filter(|_| out.status.success());
    Ok(VersionReport { text, version })
}

/// The version `bin` reports, none when it cannot run or names none
fn version_report(bin: &Path, name: &str) -> VersionReport {
    try_version_report(bin, name).unwrap_or(VersionReport {
        text: String::new(),
        version: None,
    })
}

/// Runs a new binary's `--version` before anything is replaced, so a binary that cannot run
/// here, or is another version than the tag, never lands
fn check_runs(bin: &Path, name: &str, want: &Version) -> Result<(), String> {
    make_executable(bin)?;
    let report = try_version_report(bin, name).map_err(|e| format!("run the new {name}: {e}"))?;
    match report.version {
        Some(v) if v == *want => Ok(()),
        _ => Err(format!(
            "the downloaded {name} reports {:?}, not {name} {want}; nothing was replaced",
            report.text
        )),
    }
}

#[cfg(unix)]
fn make_executable(path: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))
        .map_err(|e| format!("make {} executable: {e}", path.display()))
}

#[cfg(not(unix))]
fn make_executable(_: &Path) -> Result<(), String> {
    Ok(())
}

/// The start of a staging directory's name in the install directory
const STAGING_PREFIX: &str = ".warpspec-staging-";

/// The file an upgrade creates first in its staging directory, which marks the directory as
/// one an upgrade made
const STAGING_MARKER: &str = "warpspec-staging";

/// A file an upgrade keeps in its staging directory, named `<binary>.<kind>`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Spare {
    /// The new binary, written before the swap
    Staged,
    /// The old binary, which Windows moves aside before the swap
    Previous,
}

impl Spare {
    const ALL: [Self; 2] = [Self::Staged, Self::Previous];

    fn kind(self) -> &'static str {
        match self {
            Self::Staged => "new",
            Self::Previous => "previous",
        }
    }

    /// This spare's name for the binary that replaces or is replaced at `dest`
    fn name(self, dest: &Path) -> String {
        let binary = dest.file_name().unwrap_or_default().to_string_lossy();
        format!("{binary}.{}", self.kind())
    }
}

/// A directory one upgrade creates exclusively in the install directory, only this user can
/// enter, and marks as its own: the new binary waits there before the swap, and on Windows the
/// old one goes there during it. The upgrade only ever removes files it names there, so nothing
/// the user owns is touched. Dropped, the directory goes once it holds nothing but its marker;
/// an old binary Windows still runs, or the backup a failed restore names, keeps it for a later
/// upgrade to clear once that one has installed a working binary
struct Staging {
    dir: PathBuf,
}

impl Staging {
    fn create(_lock: &InstallLock, install_dir: &Path) -> Result<Self, String> {
        let dir = create_private_dir(install_dir, STAGING_PREFIX)?;
        let marker = dir.join(STAGING_MARKER);
        if let Err(e) = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&marker)
        {
            let _ = std::fs::remove_dir(&dir);
            return Err(format!("create {}: {e}", marker.display()));
        }
        Ok(Self { dir })
    }

    /// Where this upgrade keeps `spare` of the binary at `dest`
    fn path(&self, spare: Spare, dest: &Path) -> PathBuf {
        self.dir.join(spare.name(dest))
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        remove_if_only_marker(&self.dir);
    }
}

/// Removes the staging directory `dir` and its marker when nothing else is in it
fn remove_if_only_marker(dir: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let only_marker = entries
        .map(|e| e.map(|e| e.file_name()))
        .all(|name| name.is_ok_and(|n| n == STAGING_MARKER));
    if only_marker {
        let _ = std::fs::remove_file(dir.join(STAGING_MARKER));
        let _ = std::fs::remove_dir(dir);
    }
}

/// Clears what earlier upgrades left in their staging directories in `install_dir`: a killed
/// one's files, or on Windows an old binary that was still running when it was replaced. Only
/// a directory with an upgrade's name and marker is read, only the spares of `dest` in it are
/// removed, and the directory goes only once nothing else is left. Called after this upgrade
/// installed a working binary, so a recovery backup stays until something replaced it
fn remove_stale_staging(_lock: &InstallLock, install_dir: &Path, dest: &Path, current: &Staging) {
    let Ok(entries) = std::fs::read_dir(install_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let dir = entry.path();
        let named = entry
            .file_name()
            .to_str()
            .is_some_and(|n| n.starts_with(STAGING_PREFIX));
        // a link is never followed, so a directory elsewhere is never read
        let is_dir = std::fs::symlink_metadata(&dir).is_ok_and(|m| m.file_type().is_dir());
        let marked = std::fs::symlink_metadata(dir.join(STAGING_MARKER))
            .is_ok_and(|m| m.file_type().is_file());
        if !named || !is_dir || !marked || dir == current.dir {
            continue;
        }
        for spare in Spare::ALL {
            let file = dir.join(spare.name(dest));
            if std::fs::symlink_metadata(&file).is_ok_and(|m| m.file_type().is_file()) {
                let _ = std::fs::remove_file(&file);
            }
        }
        remove_if_only_marker(&dir);
    }
}

/// A new binary written, made executable and synced in the upgrade's staging directory; removed
/// when dropped, which after a successful swap finds nothing left to remove
struct Staged {
    path: PathBuf,
    dest: PathBuf,
    /// Where the running binary is moved aside to
    #[cfg(not(unix))]
    backup: PathBuf,
}

impl Staged {
    fn write(staging: &Staging, new: &Path, dest: &Path) -> Result<Self, String> {
        let path = staging.path(Spare::Staged, dest);
        copy_new(new, &path).map_err(|e| format!("write {}: {e}", path.display()))?;
        // owned, and so removed when dropped, only once this upgrade created it
        let staged = Self {
            path,
            dest: dest.to_path_buf(),
            #[cfg(not(unix))]
            backup: staging.path(Spare::Previous, dest),
        };
        make_executable(&staged.path)?;
        Ok(staged)
    }

    /// Renames the new binary over the old one atomically
    #[cfg(unix)]
    fn install(self) -> Result<(), SwapError> {
        dest_exists(&self.dest)?;
        std::fs::rename(&self.path, &self.dest).map_err(|e| SwapError {
            message: format!("replace {}: {e}", self.dest.display()),
            intact: true,
        })
    }

    /// Windows cannot rename over a running executable but can rename it away, so the old
    /// file moves into this upgrade's staging directory and the new one takes its name. An old
    /// binary that still runs stays there for a later upgrade to clear
    #[cfg(not(unix))]
    fn install(self) -> Result<(), SwapError> {
        let backup =
            swap_via_backup_with(&self.path, &self.dest, self.backup.clone(), |from, to| {
                std::fs::rename(from, to)
            })?;
        if let Some(old) = backup {
            let _ = std::fs::remove_file(old);
        }
        Ok(())
    }
}

/// Copies `from` into a file this call creates at `to` and syncs it. An existing file or link
/// at `to` is an error, never written through or removed; on Unix the file starts readable
/// only by this user until its mode is set. A copy that fails after creating `to` removes it
fn copy_new(from: &Path, to: &Path) -> std::io::Result<()> {
    let mut source = std::fs::File::open(from)?;
    // a writable handle: Windows flushes a file only through one
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut dest = options.open(to)?;
    let copied = std::io::copy(&mut source, &mut dest).and_then(|_| dest.sync_all());
    if copied.is_err() {
        drop(dest);
        let _ = std::fs::remove_file(to);
    }
    copied
}

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// How moving a staged binary into place failed
#[derive(Debug)]
struct SwapError {
    message: String,
    /// Whether the original binary is still at its destination (or did not exist)
    intact: bool,
}

impl SwapError {
    /// The error for the user, saying so when the old binary is untouched
    fn into_message(self) -> String {
        if self.intact {
            format!("{}; nothing was replaced", self.message)
        } else {
            self.message
        }
    }
}

/// Whether `dest` holds a file or a link, which may dangle, to replace. Anything else there is
/// an error
fn dest_exists(dest: &Path) -> Result<bool, SwapError> {
    let refused = |message| SwapError {
        message,
        intact: true,
    };
    match std::fs::symlink_metadata(dest) {
        Ok(meta) if meta.is_file() || meta.is_symlink() => Ok(true),
        Ok(_) => Err(refused(format!(
            "{} is not a regular file or symlink",
            dest.display()
        ))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(refused(format!("inspect {}: {e}", dest.display()))),
    }
}

/// Moves `dest` to `backup_path` before renaming `staged` into `dest`, as Windows requires for
/// a running executable. If the second rename fails, tries to move the backup back and reports
/// both errors and the backup path when restoration fails too
#[cfg(any(not(unix), test))]
fn swap_via_backup_with<F>(
    staged: &Path,
    dest: &Path,
    backup_path: PathBuf,
    mut rename: F,
) -> Result<Option<PathBuf>, SwapError>
where
    F: FnMut(&Path, &Path) -> std::io::Result<()>,
{
    let backup = if dest_exists(dest)? {
        rename(dest, &backup_path).map_err(|e| SwapError {
            message: format!("move {} aside: {e}", dest.display()),
            intact: true,
        })?;
        Some(backup_path)
    } else {
        None
    };
    if let Err(e) = rename(staged, dest) {
        if let Some(b) = &backup
            && let Err(restore_err) = rename(b, dest)
        {
            return Err(SwapError {
                message: format!(
                    "replace {}: {e}; also failed to restore {} from {}: {restore_err}",
                    dest.display(),
                    dest.display(),
                    b.display()
                ),
                intact: false,
            });
        }
        return Err(SwapError {
            message: format!("replace {}: {e}", dest.display()),
            intact: true,
        });
    }
    Ok(backup)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_order_as_semver() {
        let v = |s| Version::parse(s).unwrap();
        assert!(v("0.2.1") < v("v0.3.0"));
        assert!(v("0.3.0-rc.1") < v("0.3.0"));
        assert!(v("0.3.0-rc.2") < v("0.3.0-rc.10"));
        assert!(v("0.3.0-alpha") < v("0.3.0-beta"));
        assert!(v("0.3.0-rc.1") < v("0.3.0-rc.1.x"));
        assert_eq!(v("v1.2.3"), v("1.2.3"));
        assert_eq!(v("1.2.3").tag(), "v1.2.3");
        for bad in [
            "",
            "1.2",
            "1.2.3.4",
            "v1.x.3",
            "1.2.3-",
            "1.2.3-a..b",
            "1.2.3+build.1",
            "99.0.0-rc/name",
            "1.2.3 ",
            " 1.2.3",
            "01.2.3",
            "1.+2.3",
            "1.2.3-rc.01",
            "1.2.3-\"x",
            "vv1.2.3",
        ] {
            assert!(Version::parse(bad).is_err(), "{bad} parsed");
        }
        assert_eq!(status(&v("0.2.1"), &v("0.3.0")), Status::Available);
        assert_eq!(status(&v("0.3.0"), &v("0.3.0")), Status::UpToDate);
        assert_eq!(status(&v("0.4.0"), &v("0.3.0")), Status::Ahead);
    }

    #[test]
    fn checksums_parse_sha256sum_output() {
        let a = "a".repeat(64);
        let b = "0123456789abcdef".repeat(4);
        let text = format!("{a}  one.tar.gz\n{b} *two.zip\nnot a line\nshort  three\n");
        let sums = Checksums::parse(&text).unwrap();
        assert_eq!(sums.get("one.tar.gz").unwrap().to_string(), a);
        assert_eq!(sums.get("two.zip").unwrap().to_string(), b);
        assert!(sums.get("three").is_none());
        let clash = format!("{a}  x\n{b}  x\n");
        assert!(Checksums::parse(&clash).is_err());
    }

    /// An environment with one cargo root, as configured and as resolved
    fn env_with(cargo_roots: Vec<CargoRoot>) -> Env {
        Env {
            cargo_roots,
            nix_store: PathBuf::from("/nix/store"),
        }
    }

    fn at(dir: impl Into<PathBuf>) -> Place {
        Place {
            dir: dir.into(),
            invoked: Vec::new(),
        }
    }

    #[test]
    fn owner_follows_the_real_path() {
        let env = env_with(vec![CargoRoot {
            root: PathBuf::from("/home/u/.cargo"),
            bin: PathBuf::from("/home/u/.cargo/bin"),
        }]);
        let owner = |d: &str| owner_of(&at(d), &env);
        assert_eq!(
            owner("/opt/homebrew/Cellar/warpspec/0.2.1/bin"),
            Owner::Homebrew
        );
        assert_eq!(
            owner("/home/linuxbrew/.linuxbrew/Cellar/warpspec/0.2.1/bin"),
            Owner::Homebrew
        );
        assert_eq!(
            owner("/nix/store/0123456789abcdfghijklmnpqrsvwxyz-warpspec-0.2.1/bin"),
            Owner::Nix
        );
        assert_eq!(owner("/home/u/nix/store/x/bin"), Owner::Standalone);
        assert_eq!(
            owner("/home/u/.npm/_npx/0123abcd/node_modules/@warpspec/linux-x64-gnu"),
            Owner::Npm(NpmScope::Npx)
        );
        assert_eq!(
            owner("/home/u/.cargo/bin"),
            Owner::Cargo {
                root: PathBuf::from("/home/u/.cargo")
            }
        );
        assert_eq!(owner("/home/u/.local/bin"), Owner::Standalone);

        let t = tempfile::tempdir().unwrap();
        // a project's own dependency, which has a package.json beside its node_modules
        let dir = t.path().join("app/node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(t.path().join("app/package.json"), "{}").unwrap();
        assert_eq!(
            owner_of(&at(&dir), &env),
            Owner::Npm(NpmScope::Local {
                project: t.path().join("app"),
                manifest: Manifest::PackageJson,
            })
        );
        // `npm install --no-save` into a directory without one
        let dir = t.path().join("bare/node_modules/@warpspec/linux-x64-gnu");
        assert_eq!(
            owner_of(&at(&dir), &env),
            Owner::Npm(NpmScope::Local {
                project: t.path().join("bare"),
                manifest: Manifest::Absent,
            })
        );
    }

    /// Each owner's command installs the asked-for release where the install is
    #[cfg(unix)]
    #[test]
    fn upgrade_commands_name_the_install() {
        let pkg = "warpspec";
        // releases before crates.io build from their tag
        let git = "--git https://github.com/praveenperera/warpspec";
        let rc = Version::parse("v0.3.0-rc.1").unwrap();
        let cases = [
            (
                Owner::Standalone,
                "warpspec upgrade".to_owned(),
                "warpspec upgrade --version v0.3.0-rc.1".to_owned(),
            ),
            (
                Owner::Homebrew,
                "brew upgrade warpspec".to_owned(),
                "brew upgrade warpspec".to_owned(),
            ),
            (
                Owner::Nix,
                "the Nix profile or configuration that installed it".to_owned(),
                "the Nix profile or configuration that installed it".to_owned(),
            ),
            (
                Owner::Cargo {
                    root: PathBuf::from("/home/u/.cargo"),
                },
                format!("cargo install --locked --force --root /home/u/.cargo {pkg}"),
                format!(
                    "cargo install --locked --force --root /home/u/.cargo {git} --tag v0.3.0-rc.1 {pkg}"
                ),
            ),
            (
                Owner::Cargo {
                    root: PathBuf::from("/opt/my tools/it's"),
                },
                format!("cargo install --locked --force --root '/opt/my tools/it'\\''s' {pkg}"),
                format!(
                    "cargo install --locked --force --root '/opt/my tools/it'\\''s' {git} --tag v0.3.0-rc.1 {pkg}"
                ),
            ),
            (
                Owner::Npm(NpmScope::Global {
                    prefix: PathBuf::from("/opt/npm"),
                }),
                "npm install -g --prefix /opt/npm warpspec@latest".to_owned(),
                "npm install -g --prefix /opt/npm warpspec@0.3.0-rc.1".to_owned(),
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from("/srv/app"),
                    manifest: Manifest::PackageJson,
                }),
                "npm --prefix /srv/app install warpspec@latest".to_owned(),
                "npm --prefix /srv/app install warpspec@0.3.0-rc.1".to_owned(),
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from("/srv/bare"),
                    manifest: Manifest::Absent,
                }),
                "npm --prefix /srv/bare install --no-save --package-lock=false warpspec@latest"
                    .to_owned(),
                "npm --prefix /srv/bare install --no-save --package-lock=false warpspec@0.3.0-rc.1"
                    .to_owned(),
            ),
            (
                Owner::Npm(NpmScope::Npx),
                "npx warpspec@latest".to_owned(),
                "npx warpspec@0.3.0-rc.1".to_owned(),
            ),
        ];
        for (owner, latest, tagged) in cases {
            assert_eq!(owner.upgrade_command(Wanted::Latest), latest, "{owner:?}");
            assert_eq!(owner.upgrade_command(Wanted::Tag(&rc)), tagged, "{owner:?}");
        }
        let cargo = Owner::Cargo {
            root: PathBuf::from("/home/u/.cargo"),
        };
        for (tag, source) in [
            ("v0.3.0", format!("{git} --tag v0.3.0")),
            ("v0.3.1-rc.1", format!("{git} --tag v0.3.1-rc.1")),
            ("v0.3.1", "--version 0.3.1".to_owned()),
            ("v0.4.0-rc.1", "--version 0.4.0-rc.1".to_owned()),
        ] {
            let v = Version::parse(tag).unwrap();
            assert_eq!(
                cargo.upgrade_command(Wanted::Tag(&v)),
                format!("cargo install --locked --force --root /home/u/.cargo {source} {pkg}"),
                "{tag}"
            );
        }
        assert_eq!(Owner::Nix.replace(), Replace::Never);
        assert_eq!(
            Owner::Cargo {
                root: PathBuf::new()
            }
            .replace(),
            Replace::Forced
        );
    }

    /// A tag names a release from v0.3.0 on, its prereleases included
    #[test]
    fn requested_releases_start_at_the_oldest_supported() {
        for old in ["v0.1.0", "0.2.1", "v0.2.99", "v0.2.99-rc.1"] {
            let err = Version::requested(old).unwrap_err();
            assert!(err.contains("is too old to install"), "{old}: {err}");
            assert!(err.contains("v0.3.0"), "{old}: {err}");
        }
        for new in ["v0.3.0-rc.1", "v0.3.0", "1.0.0"] {
            let version = Version::requested(new).unwrap();
            assert_eq!(version, Version::parse(new).unwrap(), "{new}");
        }
    }

    /// A failure moving warpspec into place leaves what was there and removes the new binary
    #[cfg(unix)]
    #[test]
    fn failed_swap_leaves_the_install_alone() {
        let t = tempfile::tempdir().unwrap();
        let new = t.path().join("new");
        std::fs::write(&new, "new warpspec").unwrap();
        let dir = t.path().join("bin");
        // a directory where warpspec goes, which no file can replace
        let dest = dir.join("warpspec");
        std::fs::create_dir_all(&dest).unwrap();
        std::fs::write(dest.join("keep"), "old warpspec").unwrap();

        let lock = InstallLock::acquire(&dir).unwrap();
        let staging = Staging::create(&lock, &dir).unwrap();
        let staged = Staged::write(&staging, &new, &dest).unwrap();
        let err = staged.install().unwrap_err().into_message();
        assert!(err.contains("nothing was replaced"), "{err}");
        // nothing is left in the staging directory, so it goes
        drop(staging);

        let mut names: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, [LOCK_FILE, "warpspec"]);
        assert_eq!(
            std::fs::read_to_string(dest.join("keep")).unwrap(),
            "old warpspec"
        );
    }

    /// A link, a directory or a missing entry in an archive is an error
    #[cfg(unix)]
    #[test]
    fn non_file_archive_entries_are_refused() {
        let t = tempfile::tempdir().unwrap();
        std::fs::write(t.path().join("warpspec"), "bin").unwrap();
        std::os::unix::fs::symlink("/etc/passwd", t.path().join("link")).unwrap();
        std::fs::create_dir(t.path().join("dir")).unwrap();
        assert_eq!(
            archive_entry(t.path(), "warpspec", "a.tar.gz").unwrap(),
            t.path().join("warpspec")
        );
        for (name, why) in [
            ("missing", "a.tar.gz holds no missing"),
            ("link", "is not a regular file"),
            ("dir", "is not a regular file"),
        ] {
            let err = archive_entry(t.path(), name, "a.tar.gz").unwrap_err();
            assert!(err.contains(why), "{name}: {err}");
        }
    }

    /// A `cargo install --root DIR` install is recognized by the binaries its records list
    /// beside DIR/bin, never by other text in them
    #[test]
    fn cargo_records_mark_a_custom_root() {
        let t = tempfile::tempdir().unwrap();
        let env = env_with(Vec::new());
        let root = t.path().join("tools");
        let owner = |dir: &Path| owner_of(&at(dir), &env);
        std::fs::create_dir_all(root.join("bin")).unwrap();
        assert_eq!(owner(&root.join("bin")), Owner::Standalone);
        std::fs::write(
            root.join(".crates.toml"),
            "[v1]\n\"warpspec-other 1.0.0\" = [\"other\"]\n",
        )
        .unwrap();
        assert_eq!(owner(&root.join("bin")), Owner::Standalone);
        // another package with a warpspec feature, which names no warpspec binary
        std::fs::write(
            root.join(".crates2.json"),
            r#"{"installs":{"other 1.0.0 (path+file:///src/other)":{"bins":["other"],"features":["warpspec"]}}}"#,
        )
        .unwrap();
        assert_eq!(owner(&root.join("bin")), Owner::Standalone);
        std::fs::write(
            root.join(".crates.toml"),
            "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
        )
        .unwrap();
        assert_eq!(
            owner(&root.join("bin")),
            Owner::Cargo { root: root.clone() }
        );
        assert_eq!(owner(&root), Owner::Standalone);
        std::fs::remove_file(root.join(".crates.toml")).unwrap();
        std::fs::write(
            root.join(".crates2.json"),
            r#"{"installs":{"warpspec 0.2.1 (git+https://github.com/praveenperera/warpspec)":{"bins":["warpspec.exe"]}}}"#,
        )
        .unwrap();
        assert_eq!(
            owner(&root.join("bin")),
            Owner::Cargo { root: root.clone() }
        );
    }

    /// A cargo root whose bin/ links elsewhere is named as configured, and its records are
    /// read beside the link the binary was started through
    #[cfg(unix)]
    #[test]
    fn linked_cargo_root_keeps_its_name() {
        let t = tempfile::tempdir().unwrap();
        let shared = t.path().join("shared/bin");
        std::fs::create_dir_all(&shared).unwrap();
        let linked = t.path().join("linked-tools");
        std::fs::create_dir_all(&linked).unwrap();
        std::os::unix::fs::symlink(&shared, linked.join("bin")).unwrap();
        let real = std::fs::canonicalize(&shared).unwrap();

        let configured = env_with(vec![CargoRoot::new(linked.clone()).unwrap()]);
        assert_eq!(
            owner_of(&at(&real), &configured),
            Owner::Cargo {
                root: linked.clone()
            }
        );

        std::fs::write(
            linked.join(".crates.toml"),
            "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
        )
        .unwrap();
        let place = Place {
            dir: real.clone(),
            invoked: vec![linked.join("bin")],
        };
        assert_eq!(
            owner_of(&place, &env_with(Vec::new())),
            Owner::Cargo { root: linked }
        );
        assert_eq!(
            owner_of(&at(&real), &env_with(Vec::new())),
            Owner::Standalone
        );
    }

    /// `install.root` in cargo's config names a root, relative to the directory holding
    /// CARGO_HOME when it is not absolute
    #[test]
    fn cargo_config_names_an_install_root() {
        let t = tempfile::tempdir().unwrap();
        let home = t.path().join(".cargo");
        std::fs::create_dir_all(&home).unwrap();
        assert_eq!(config_install_root(&home), None);
        std::fs::write(home.join("config.toml"), "[install]\nroot = \"tools\"\n").unwrap();
        assert_eq!(config_install_root(&home), Some(t.path().join("tools")));
        std::fs::create_dir_all(t.path().join("tools/bin")).unwrap();
        let roots = cargo_roots(Some(home.clone()), None);
        assert_eq!(
            roots.iter().map(|r| r.root.clone()).collect::<Vec<_>>(),
            [t.path().join("tools")]
        );
    }

    /// Cleanup takes only what an upgrade wrote: the spares in a marked staging directory of
    /// its own. Files with an upgrade-like name, an unmarked directory with the staging name and
    /// anything else in a marked one stay
    #[test]
    fn stale_staging_cleanup_removes_only_owned_files() {
        let t = tempfile::tempdir().unwrap();
        let bin = t.path().join("warpspec");
        let user_files = [
            ".warpspec.previous-12345",
            ".warpspec.upgrade-12345",
            "warpspec.old",
        ];
        for f in user_files {
            std::fs::write(t.path().join(f), f).unwrap();
        }
        // a directory named like a staging directory, with no marker: the user's
        let unmarked = t.path().join(format!("{STAGING_PREFIX}1-2-3"));
        std::fs::create_dir(&unmarked).unwrap();
        std::fs::write(unmarked.join("warpspec.previous"), "user's").unwrap();
        // a killed upgrade's staging directory, holding a note the upgrade never wrote
        let shared = t.path().join(format!("{STAGING_PREFIX}4-5-6"));
        std::fs::create_dir(&shared).unwrap();
        for f in [STAGING_MARKER, "warpspec.previous", "warpspec.new", "note"] {
            std::fs::write(shared.join(f), f).unwrap();
        }
        // one holding only an upgrade's spares
        let owned = t.path().join(format!("{STAGING_PREFIX}7-8-9"));
        std::fs::create_dir(&owned).unwrap();
        for f in [STAGING_MARKER, "warpspec.previous"] {
            std::fs::write(owned.join(f), f).unwrap();
        }

        let lock = InstallLock::acquire(t.path()).unwrap();
        let staging = Staging::create(&lock, t.path()).unwrap();
        let current = staging.dir.clone();
        std::fs::write(staging.path(Spare::Previous, &bin), "running").unwrap();
        remove_stale_staging(&lock, t.path(), &bin, &staging);
        // this upgrade's own backup stays
        assert!(staging.path(Spare::Previous, &bin).is_file());
        std::fs::remove_file(staging.path(Spare::Previous, &bin)).unwrap();
        drop(staging);
        assert!(!current.exists());

        for f in user_files {
            assert_eq!(std::fs::read_to_string(t.path().join(f)).unwrap(), f);
        }
        assert_eq!(
            std::fs::read_to_string(unmarked.join("warpspec.previous")).unwrap(),
            "user's"
        );
        let mut left: Vec<_> = std::fs::read_dir(&shared)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        left.sort();
        assert_eq!(left, ["note", STAGING_MARKER]);
        assert!(!owned.exists());
    }

    /// A bare argv[0] resolves through PATH without following symlinks on its parent directory,
    /// so Cargo records beside a symlinked bin/ are still found
    #[cfg(unix)]
    #[test]
    fn argv0_resolves_through_path_without_following_bin_symlink() {
        use std::os::unix::fs::PermissionsExt;

        let t = tempfile::tempdir().unwrap();
        let shared = t.path().join("shared/bin");
        let root = t.path().join("root");
        let decoy = t.path().join("decoy/bin");
        std::fs::create_dir_all(&shared).unwrap();
        std::fs::create_dir_all(&root).unwrap();
        std::fs::create_dir_all(&decoy).unwrap();
        std::os::unix::fs::symlink(&shared, root.join("bin")).unwrap();

        let real_exe = shared.join("warpspec");
        std::fs::write(&real_exe, "#!/bin/sh\n").unwrap();
        std::fs::set_permissions(&real_exe, std::fs::Permissions::from_mode(0o755)).unwrap();
        let canonical = std::fs::canonicalize(&real_exe).unwrap();

        // non-executable decoy earlier on PATH must be skipped
        let decoy_exe = decoy.join("warpspec");
        std::fs::write(&decoy_exe, "not executable").unwrap();
        std::fs::set_permissions(&decoy_exe, std::fs::Permissions::from_mode(0o644)).unwrap();

        let path_env = std::env::join_paths([&decoy, &root.join("bin")]).unwrap();
        let resolved = resolve_argv0(Path::new("warpspec"), &canonical, Some(&path_env), None)
            .expect("PATH entry should resolve to the running executable");
        assert_eq!(resolved, root.join("bin/warpspec"));

        std::fs::write(
            root.join(".crates.toml"),
            "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
        )
        .unwrap();
        let place = Place {
            dir: canonical.parent().unwrap().to_path_buf(),
            invoked: vec![resolved.parent().unwrap().to_path_buf()],
        };
        assert_eq!(
            owner_of(&place, &env_with(Vec::new())),
            Owner::Cargo { root }
        );
    }

    /// Hoisted npm workspace installs name the workspace member depending on warpspec or give
    /// workspace-aware guidance when multiple or no members match
    #[test]
    fn npm_workspace_targets_member_or_flags_ambiguity() {
        let env = env_with(Vec::new());
        let v = Version::parse("v0.3.0").unwrap();

        let t = tempfile::tempdir().unwrap();
        let ws = t.path().join("mono");
        let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&bin_dir).unwrap();
        std::fs::create_dir_all(ws.join("packages/tool")).unwrap();
        std::fs::create_dir_all(ws.join("packages/ignored")).unwrap();
        std::fs::write(
            ws.join("package.json"),
            r#"{"private":true,"workspaces":["packages/*","!packages/ignored"]}"#,
        )
        .unwrap();
        std::fs::write(
            ws.join("packages/tool/package.json"),
            r#"{"name":"@acme/tool","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        std::fs::write(
            ws.join("packages/ignored/package.json"),
            r#"{"name":"ignored","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();

        let owner = owner_of(&at(&bin_dir), &env);
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Member("@acme/tool".to_owned()),
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Tag(&v)),
            format!(
                "npm --prefix {} install --workspace=@acme/tool warpspec@0.3.0",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );

        // adding a second member depending on warpspec makes the target ambiguous
        std::fs::create_dir_all(ws.join("packages/other")).unwrap();
        std::fs::write(
            ws.join("packages/other/package.json"),
            r#"{"name":"other","version":"1.0.0","devDependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env);
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Ambiguous {
                    includes_root: false,
                    members: vec!["@acme/tool".to_owned(), "other".to_owned()],
                },
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Tag(&v)),
            format!(
                "npm --prefix {} install --workspace=<member> warpspec@0.3.0 (members: @acme/tool, other)",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );

        // root also depending on warpspec notes both root and members
        std::fs::write(
            ws.join("package.json"),
            r#"{"private":true,"workspaces":["packages/*","!packages/ignored"],"dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env);
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Ambiguous {
                    includes_root: true,
                    members: vec!["@acme/tool".to_owned(), "other".to_owned()],
                },
            })
        );
        assert!(
            owner
                .upgrade_command(Wanted::Latest)
                .contains("workspace root and members: @acme/tool, other")
        );

        // when only the root depends on warpspec, a plain root install is exact
        std::fs::write(
            ws.join("packages/tool/package.json"),
            r#"{"name":"@acme/tool","version":"1.0.0"}"#,
        )
        .unwrap();
        std::fs::write(
            ws.join("packages/other/package.json"),
            r#"{"name":"other","version":"1.0.0"}"#,
        )
        .unwrap();
        assert_eq!(
            owner_of(&at(&bin_dir), &env),
            Owner::Npm(NpmScope::Local {
                project: ws.clone(),
                manifest: Manifest::PackageJson,
            })
        );

        // workspace root with no direct warpspec dependency anywhere still instructs --workspace
        std::fs::write(
            ws.join("package.json"),
            r#"{"private":true,"workspaces":["packages/*","!packages/ignored"]}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env);
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Ambiguous {
                    includes_root: false,
                    members: Vec::new(),
                },
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Tag(&v)),
            format!(
                "npm --prefix {} install --workspace=<member> warpspec@0.3.0",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );
    }

    /// Windows move-aside swap reports both the swap error and any restore error with the exact
    /// backup path, and never claims nothing was replaced when restoration failed
    #[test]
    fn windows_swap_reports_restore_failure_and_backup_path() {
        let t = tempfile::tempdir().unwrap();
        let dest = t.path().join("warpspec.exe");
        let staged = t.path().join(".warpspec.exe.upgrade-99");
        let backup = t.path().join(".warpspec.exe.previous-99");
        std::fs::write(&dest, "old").unwrap();

        // second rename fails, restore succeeds -> intact
        let mut step = 0;
        let err = swap_via_backup_with(&staged, &dest, backup.clone(), |_, _| {
            step += 1;
            match step {
                1 => Ok(()),
                2 => Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "swap denied",
                )),
                3 => Ok(()),
                _ => unreachable!(),
            }
        })
        .unwrap_err();
        assert!(err.intact);
        assert!(err.message.contains("swap denied"), "{}", err.message);
        let msg = err.into_message();
        assert!(msg.contains("nothing was replaced"), "{msg}");

        // second rename fails, restore ALSO fails -> not intact, names backup path and both errors
        let mut step = 0;
        let err = swap_via_backup_with(&staged, &dest, backup.clone(), |_, _| {
            step += 1;
            match step {
                1 => Ok(()),
                2 => Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "swap denied",
                )),
                3 => Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "restore denied",
                )),
                _ => unreachable!(),
            }
        })
        .unwrap_err();
        assert!(!err.intact);
        assert!(err.message.contains("swap denied"), "{}", err.message);
        assert!(err.message.contains("restore denied"), "{}", err.message);
        assert!(
            err.message.contains(&backup.display().to_string()),
            "{}",
            err.message
        );
        let msg = err.into_message();
        assert!(!msg.contains("nothing was replaced"), "{msg}");
    }

    /// A manifest-free node_modules under a directory named lib is a global install only when
    /// the prefix's bin/warpspec is that package's command; a project named lib is local
    #[cfg(unix)]
    #[test]
    fn npm_lib_dir_is_global_only_with_the_prefix_command() {
        let t = tempfile::tempdir().unwrap();
        let prefix = std::fs::canonicalize(t.path()).unwrap();
        let lib = prefix.join("lib");
        let dir = lib.join("node_modules/warpspec/node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&dir).unwrap();
        let local = Owner::Npm(NpmScope::Local {
            project: lib.clone(),
            manifest: Manifest::Absent,
        });
        let env = env_with(Vec::new());
        assert_eq!(owner_of(&at(&dir), &env), local);

        // a command of another package in prefix/bin is not this install's
        std::fs::create_dir_all(prefix.join("bin")).unwrap();
        std::fs::create_dir_all(prefix.join("other")).unwrap();
        std::fs::write(prefix.join("other/warpspec.js"), "").unwrap();
        std::os::unix::fs::symlink(
            prefix.join("other/warpspec.js"),
            prefix.join("bin/warpspec"),
        )
        .unwrap();
        assert_eq!(owner_of(&at(&dir), &env), local);

        // `npm install -g` links prefix/bin/warpspec into the package
        std::fs::remove_file(prefix.join("bin/warpspec")).unwrap();
        std::fs::create_dir_all(lib.join("node_modules/warpspec/bin")).unwrap();
        std::fs::write(lib.join("node_modules/warpspec/bin/warpspec.js"), "").unwrap();
        std::os::unix::fs::symlink(
            "../lib/node_modules/warpspec/bin/warpspec.js",
            prefix.join("bin/warpspec"),
        )
        .unwrap();
        let owner = owner_of(&at(&dir), &env);
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Global {
                prefix: prefix.clone()
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Latest),
            format!(
                "npm install -g --prefix {} warpspec@latest",
                quote_arg(&prefix.to_string_lossy(), cfg!(windows))
            )
        );
    }

    /// When two cargo roots link bin/ to one directory, the root whose records list the
    /// install it was started through wins over a configured root that only links there
    #[cfg(unix)]
    #[test]
    fn recording_cargo_root_wins_over_a_configured_link() {
        let t = tempfile::tempdir().unwrap();
        let shared = t.path().join("shared-bin");
        let actual = t.path().join("actual-root");
        let configured = t.path().join("unrelated-cargo-home");
        for d in [&shared, &actual, &configured] {
            std::fs::create_dir_all(d).unwrap();
        }
        for root in [&actual, &configured] {
            std::os::unix::fs::symlink(&shared, root.join("bin")).unwrap();
        }
        std::fs::write(
            actual.join(".crates.toml"),
            "[v1]\n\"warpspec 0.2.1 (git+https://example.test/repo#1234)\" = [\"warpspec\"]\n",
        )
        .unwrap();
        let env = env_with(vec![CargoRoot::new(configured.clone()).unwrap()]);
        let real = std::fs::canonicalize(&shared).unwrap();
        let through_actual = Place {
            dir: real.clone(),
            invoked: vec![real.clone(), actual.join("bin")],
        };
        assert_eq!(
            owner_of(&through_actual, &env),
            Owner::Cargo {
                root: actual.clone()
            }
        );
        // without records in the root it was started through, the configured root names it
        let through_configured = Place {
            dir: real.clone(),
            invoked: vec![real, configured.join("bin")],
        };
        assert_eq!(
            owner_of(
                &through_configured,
                &env_with(vec![CargoRoot::new(configured.clone()).unwrap()])
            ),
            Owner::Cargo { root: configured }
        );
    }

    /// Canonical Windows paths lose their verbatim prefix but keep their root: a network share
    /// stays a UNC path, and each path stays one argument
    #[test]
    fn windows_paths_keep_their_root() {
        let win = |p| quote_arg(p, true);
        assert_eq!(win(r"\\?\UNC\server\share\tools"), r"\\server\share\tools");
        assert_eq!(
            win(r"\\?\UNC\server\my share\tools"),
            r#""\\server\my share\tools""#
        );
        assert_eq!(
            win(r"\\?\C:\Program Files\npm"),
            r#""C:\Program Files\npm""#
        );
        assert_eq!(win(r"\\?\C:\npm"), r"C:\npm");
        assert_eq!(win(r"\\server\share"), r"\\server\share");
        // Unix paths are never rewritten
        assert_eq!(quote_arg("/srv/a b", false), "'/srv/a b'");
        assert_eq!(quote_arg(r"\\?\UNC\x", false), r"'\\?\UNC\x'");
    }

    /// Windows npm upgrade commands avoid shell chaining (`&&`), so Windows PowerShell 5.1,
    /// PowerShell 7 and cmd.exe all parse them for local projects, workspaces, spaces and UNC paths
    #[test]
    fn windows_npm_upgrade_commands_are_powershell_5_1_safe() {
        let v = Version::parse("v0.3.0").unwrap();
        let cases = [
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from(r"\\?\C:\Users\dev\my app"),
                    manifest: Manifest::PackageJson,
                }),
                Wanted::Latest,
                r#"npm --prefix "C:\Users\dev\my app" install warpspec@latest"#,
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from(r"\\?\UNC\server\my share\bare"),
                    manifest: Manifest::Absent,
                }),
                Wanted::Tag(&v),
                r#"npm --prefix "\\server\my share\bare" install --no-save --package-lock=false warpspec@0.3.0"#,
            ),
            (
                Owner::Npm(NpmScope::Workspace {
                    root: PathBuf::from(r"\\?\C:\work\mono repo"),
                    target: WorkspaceTarget::Member("@acme/tool".to_owned()),
                }),
                Wanted::Tag(&v),
                r#"npm --prefix "C:\work\mono repo" install --workspace=@acme/tool warpspec@0.3.0"#,
            ),
            (
                Owner::Npm(NpmScope::Workspace {
                    root: PathBuf::from(r"\\?\UNC\server\share\mono"),
                    target: WorkspaceTarget::Ambiguous {
                        includes_root: true,
                        members: vec!["@acme/tool".to_owned(), "other".to_owned()],
                    },
                }),
                Wanted::Latest,
                r"npm --prefix \\server\share\mono install --workspace=<member> warpspec@latest (workspace root and members: @acme/tool, other)",
            ),
        ];
        for (owner, wanted, expected) in cases {
            let cmd = owner.upgrade_command_for(wanted, true);
            assert!(!cmd.contains("&&"), "unexpected shell chain in {cmd}");
            assert_eq!(cmd, expected);
        }
    }

    /// npm expands braces in workspace patterns, so the one member they name is found
    #[test]
    fn workspace_brace_patterns_find_the_member() {
        assert_eq!(
            expand_braces("packages/{checker,other}"),
            ["packages/checker", "packages/other"]
        );
        assert_eq!(
            expand_braces("{apps,libs/{a,b}}/*"),
            ["apps/*", "libs/a/*", "libs/b/*"]
        );
        assert_eq!(expand_braces("x/{a}"), ["x/{a}"]);
        assert_eq!(expand_braces("x/{a,b"), ["x/{a,b"]);

        let t = tempfile::tempdir().unwrap();
        let ws = t.path().join("brace-glob");
        let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&bin_dir).unwrap();
        std::fs::create_dir_all(ws.join("packages/checker")).unwrap();
        std::fs::write(
            ws.join("package.json"),
            r#"{"name":"root","private":true,"workspaces":["packages/{checker,other}"]}"#,
        )
        .unwrap();
        std::fs::write(
            ws.join("packages/checker/package.json"),
            r#"{"name":"checker","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Member("checker".to_owned()),
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Latest),
            format!(
                "npm --prefix {} install --workspace=checker warpspec@latest",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );

        // a braced exclusion removes the member too
        std::fs::write(
            ws.join("package.json"),
            r#"{"private":true,"workspaces":["packages/*","!packages/{checker,x}"]}"#,
        )
        .unwrap();
        assert_eq!(
            owner_of(&at(&bin_dir), &env_with(Vec::new())),
            Owner::Npm(NpmScope::Workspace {
                root: ws,
                target: WorkspaceTarget::Ambiguous {
                    includes_root: false,
                    members: Vec::new(),
                },
            })
        );
    }

    /// npm expands brace sequences such as `p{1..2}` too, so a member one names is never
    /// hidden behind another pattern's; a brace or extglob the matcher does not expand leaves
    /// the target unresolved rather than naming one member
    #[test]
    fn workspace_brace_sequences_and_unread_braces_never_hide_a_member() {
        assert_eq!(
            expand_braces("packages/p{1..3}"),
            ["packages/p1", "packages/p2", "packages/p3"]
        );
        assert_eq!(expand_braces("p{3..1}"), ["p3", "p2", "p1"]);
        assert_eq!(expand_braces("p{-1..1}"), ["p-1", "p0", "p1"]);
        assert_eq!(expand_braces("p{1..7..3}"), ["p1", "p4", "p7"]);
        assert_eq!(expand_braces("{a..c}"), ["a", "b", "c"]);
        assert_eq!(expand_braces("{x,{1..2}}"), ["x", "1", "2"]);
        for literal in [
            "p{01..10}",
            "p{Z..a}",
            "p{1..2..0}",
            "p{a..1}",
            "p{1..2000}",
            "packages/{1..1000}/{1..1000}",
        ] {
            assert_eq!(expand_braces(literal), [literal]);
            assert!(!glob_supported(literal), "{literal}");
        }
        let cartesian = "{a,b}".repeat(25);
        assert_eq!(expand_braces(&cartesian), [cartesian.as_str()]);
        assert!(!glob_supported(&cartesian));
        let deep = format!("{}x{}", "{a,".repeat(40), "}".repeat(40));
        assert_eq!(expand_braces(&deep), [deep.as_str()]);
        assert!(!glob_supported(&deep));
        for extglob in ["p/+(a)", "p/*(a)", "p/?(a)", "p/@(a)", "p/!(a)"] {
            assert!(!glob_supported(extglob), "{extglob}");
        }

        let t = tempfile::tempdir().unwrap();
        let ws = t.path().join("ws");
        let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&bin_dir).unwrap();
        for member in ["p1", "p2"] {
            std::fs::create_dir_all(ws.join("packages").join(member)).unwrap();
            std::fs::write(
                ws.join("packages").join(member).join("package.json"),
                format!(r#"{{"name":"{member}","dependencies":{{"warpspec":"0.2.1"}}}}"#),
            )
            .unwrap();
        }
        let owner = |workspaces: &str| {
            std::fs::write(
                ws.join("package.json"),
                format!(r#"{{"name":"root","private":true,"workspaces":{workspaces}}}"#),
            )
            .unwrap();
            owner_of(&at(&bin_dir), &env_with(Vec::new()))
        };
        let both = Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Ambiguous {
                includes_root: false,
                members: vec!["p1".to_owned(), "p2".to_owned()],
            },
        });
        assert_eq!(owner(r#"["packages/p1","packages/p{1..2}"]"#), both);
        assert_eq!(owner(r#"["packages/{p1,p2}"]"#), both);
        assert_eq!(
            owner(r#"["packages/p1","packages/p{01..2}"]"#),
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Unresolved {
                    includes_root: false,
                    members: vec!["p1".to_owned()],
                    patterns: vec!["packages/p{01..2}".to_owned()],
                },
            })
        );
        assert_eq!(
            owner(r#"["packages/p1","packages/+(p2)"]"#),
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Unresolved {
                    includes_root: false,
                    members: vec!["p1".to_owned()],
                    patterns: vec!["packages/+(p2)".to_owned()],
                },
            })
        );
    }

    /// A bracket class names the members npm's glob does, so a member that declares warpspec
    /// beside the root is never hidden; a pattern the matcher cannot read leaves the target
    /// unresolved rather than the root's alone
    #[test]
    fn workspace_classes_and_unread_patterns_never_hide_a_member() {
        assert!(wildcard_match("review-[ab]", "review-a"));
        assert!(wildcard_match("[a-c]x", "bx"));
        assert!(!wildcard_match("[!a]", "a"));
        assert!(wildcard_match("[^a]", "b"));
        assert!(wildcard_match("[]a]", "]"));
        assert!(!wildcard_match("*", ".hidden"));
        assert!(wildcard_match(".*", ".hidden"));
        for unread in [
            "packages/@(a|b)",
            "packages/!(x)",
            r"packages/\*",
            "p/[[:alpha:]]",
            "p/[ab",
        ] {
            assert!(!glob_supported(unread), "{unread}");
        }
        assert!(glob_supported("packages/[ab]/**/*"));

        let t = tempfile::tempdir().unwrap();
        let ws = t.path().join("ws");
        let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&bin_dir).unwrap();
        for (dir, deps) in [
            ("packages/a", r#","dependencies":{"warpspec":"0.2.1"}"#),
            ("packages/b", ""),
        ] {
            std::fs::create_dir_all(ws.join(dir)).unwrap();
            std::fs::write(
                ws.join(dir).join("package.json"),
                format!(r#"{{"name":"review-{}"{deps}}}"#, &dir[dir.len() - 1..]),
            )
            .unwrap();
        }
        std::fs::write(
            ws.join("package.json"),
            r#"{"name":"root","private":true,"workspaces":["packages/[ab]"],"dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Ambiguous {
                    includes_root: true,
                    members: vec!["review-a".to_owned()],
                },
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Latest),
            format!(
                "npm --prefix {} install --workspace=<member> warpspec@latest (workspace root and members: review-a)",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );

        // an extglob the matcher cannot read never leaves the root as the only owner
        std::fs::write(
            ws.join("package.json"),
            r#"{"name":"root","private":true,"workspaces":["packages/@(a|b)"],"dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Unresolved {
                    includes_root: true,
                    members: Vec::new(),
                    patterns: vec!["packages/@(a|b)".to_owned()],
                },
            })
        );
        assert_eq!(
            owner.upgrade_command(Wanted::Latest),
            format!(
                "npm --prefix {} install --workspace=<member> warpspec@latest (warpspec could not read the workspace patterns packages/@(a|b), so it cannot tell which members declare warpspec; it is declared by the workspace root and maybe others)",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );
    }

    /// The upgrade's scratch directory is created fresh and private, and staged files never
    /// write through a path that already exists
    #[cfg(unix)]
    #[test]
    fn scratch_is_private_and_staging_is_exclusive() {
        use std::os::unix::fs::PermissionsExt;
        let t = tempfile::tempdir().unwrap();
        let scratch = private_dir_in(t.path()).unwrap();
        let mode = std::fs::metadata(scratch.path())
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(mode & 0o777, 0o700);
        let other = private_dir_in(t.path()).unwrap();
        assert_ne!(scratch.path(), other.path());

        let new = t.path().join("new");
        std::fs::write(&new, "new").unwrap();
        let victim = t.path().join("victim");
        std::fs::write(&victim, "keep").unwrap();
        let dest = t.path().join("warpspec");
        let lock = InstallLock::acquire(t.path()).unwrap();
        let staging = Staging::create(&lock, t.path()).unwrap();
        let mode = std::fs::metadata(&staging.dir)
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(mode & 0o777, 0o700);
        std::os::unix::fs::symlink(&victim, staging.path(Spare::Staged, &dest)).unwrap();
        assert!(Staged::write(&staging, &new, &dest).is_err());
        assert_eq!(std::fs::read_to_string(&victim).unwrap(), "keep");
        // the refused path is not the upgrade's, so it stays
        assert!(staging.path(Spare::Staged, &dest).is_symlink());

        std::fs::remove_file(staging.path(Spare::Staged, &dest)).unwrap();
        let staged = Staged::write(&staging, &new, &dest).unwrap();
        let mode = std::fs::metadata(&staged.path)
            .unwrap()
            .permissions()
            .mode();
        assert_eq!(mode & 0o777, 0o755);
    }

    /// npm applies workspace inclusions and `!` exclusions in declaration order, so a later
    /// positive pattern re-includes a member excluded earlier
    #[test]
    fn npm_workspace_reinclude_after_exclusion_matches_in_order() {
        let t = tempfile::tempdir().unwrap();
        let ws = t.path().join("repo");
        let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
        std::fs::create_dir_all(&bin_dir).unwrap();
        std::fs::create_dir_all(ws.join("packages/a")).unwrap();
        std::fs::create_dir_all(ws.join("packages/b")).unwrap();
        std::fs::write(
            ws.join("package.json"),
            r#"{"private":true,"workspaces":["packages/*","!packages/b","packages/b"]}"#,
        )
        .unwrap();
        std::fs::write(
            ws.join("packages/a/package.json"),
            r#"{"name":"a","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        std::fs::write(
            ws.join("packages/b/package.json"),
            r#"{"name":"b","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
        )
        .unwrap();
        let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
        assert_eq!(
            owner,
            Owner::Npm(NpmScope::Workspace {
                root: ws.clone(),
                target: WorkspaceTarget::Ambiguous {
                    includes_root: false,
                    members: vec!["a".to_owned(), "b".to_owned()],
                },
            })
        );
        let v = Version::parse("v0.3.0").unwrap();
        assert_eq!(
            owner.upgrade_command(Wanted::Tag(&v)),
            format!(
                "npm --prefix {} install --workspace=<member> warpspec@0.3.0 (members: a, b)",
                quote_arg(&ws.to_string_lossy(), cfg!(windows))
            )
        );
    }
}
