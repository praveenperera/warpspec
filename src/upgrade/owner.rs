//! Who owns the installed warpspec, and so who may replace it
//!
//! [`Install::locate`] resolves the running binary and [`owner_of`] judges it by where the file
//! really is: a Homebrew Cellar, the Nix store, a node_modules directory, a cargo root, or none
//! of them

use super::{
    BIN, platform,
    workspace::{self, WorkspaceTarget},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    path::{Component, Path, PathBuf},
};

/// Who owns the installed binary, and so who replaces it
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Owner {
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
pub(super) enum NpmScope {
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

/// Whether a local npm install's directory has a package.json that records it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Manifest {
    PackageJson,
    /// Installed with `--no-save` into a directory without one, which a plain `npm install`
    /// would give a package.json
    Absent,
}

/// Whether `upgrade` may replace an install its owner manages
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Replace {
    Yes,
    /// Only with `--force`, which leaves the owner's records stale
    Forced,
    Never,
}

impl Owner {
    pub(super) fn replace(&self) -> Replace {
        match self {
            Self::Standalone => Replace::Yes,
            Self::Cargo { .. } => Replace::Forced,
            Self::Homebrew | Self::Nix | Self::Npm(_) => Replace::Never,
        }
    }

    pub(super) fn name(&self) -> &'static str {
        match self {
            Self::Standalone => "a standalone install",
            Self::Homebrew => "Homebrew",
            Self::Nix => "Nix",
            Self::Cargo { .. } => "cargo",
            Self::Npm(_) => "npm",
        }
    }
}

/// The installed warpspec: its real path, symlinks resolved, and who owns it
pub(super) struct Install {
    pub(super) exe: PathBuf,
    pub(super) dir: PathBuf,
    pub(super) owner: Owner,
}

impl Install {
    pub(super) fn locate() -> Result<Self, String> {
        let invoked = std::env::current_exe().map_err(|e| format!("find this executable: {e}"))?;
        // Homebrew links bin/warpspec into its Cellar; replacing the link would break brew's
        // own bookkeeping, so the owner is judged by where the file really is
        let exe = fs::canonicalize(&invoked)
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
    path_env: Option<&OsStr>,
    pathext_env: Option<&OsStr>,
) -> Option<PathBuf> {
    let matches_exe = |cand: &Path| fs::canonicalize(cand).ok().as_deref() == Some(canonical_exe);
    if argv0.components().count() > 1 {
        let abs = std::path::absolute(argv0).ok()?;
        return matches_exe(&abs).then_some(abs);
    }
    if !matches!(argv0.components().next(), Some(Component::Normal(_))) {
        return None;
    }
    let path_env = path_env?;
    for dir in std::env::split_paths(path_env) {
        for cand in platform::command_files(&dir, argv0, pathext_env) {
            if fs::metadata(&cand).is_ok_and(|m| platform::is_executable(&m)) && matches_exe(&cand)
            {
                return std::path::absolute(&cand).ok();
            }
        }
    }
    None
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
                .map(|d| fs::canonicalize(&d).unwrap_or(d))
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
        let bin = fs::canonicalize(root.join("bin")).ok()?;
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
        .find_map(|name| fs::read_to_string(cargo_home.join(name)).ok())?;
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
    let read = |name| fs::read_to_string(root.join(name)).ok();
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
fn npm_scope(parent: PathBuf, names: &[&OsStr]) -> NpmScope {
    if names.iter().any(|n| *n == "_npx") {
        return NpmScope::Npx;
    }
    let manifest_path = parent.join("package.json");
    if manifest_path.is_file() {
        if let Some(target) = workspace::npm_workspace_target(&parent, &manifest_path) {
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
        fs::canonicalize(prefix.join("bin").join(BIN)),
        fs::canonicalize(lib.join("node_modules").join(BIN)),
    ) else {
        return false;
    };
    command.starts_with(package)
}

#[cfg(test)]
mod tests;
