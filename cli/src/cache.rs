//! The on-disk cache: `runtime/<hash>/` holds the embedded host sources, written when a runner
//! is first built with rustc, `bundled/<hash>/` the generator's bundled modules, `models/<key>/`
//! one generated model and its compiled runner, `inputs/<key>.json` what the generator wrote
//! for one set of inputs, `inputs/<key>.disputed` that a cold check's compiled verdict on
//! them disagreed with tier 0's, `digests/` the SHA-256 of the generator executable the input keys
//! cover, and `targets/<hash>/` the cargo build directory every runner built from runtime
//! `<hash>` shares, where the host library compiles once and a new model recompiles only the
//! runner binary. `code/` holds the native code Cranelift compiled for each model, kept
//! within a budget (`zero_rustc::code_cache`). `ptx/` and `cuda/` hold compiled GPU kernels, `target-oxide/` cuda-oxide's
//! build directory, `nvrtc/` the NVRTC `warpspec install-nvrtc` downloads, `spill/` a search's
//! spilled states and `tmp/` scratch space. [`Area`] and [`child_area`] sort these for
//! `warpspec cache`, which deletes only entries named as warpspec names them

use std::fs::File;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Result, WrapErr, eyre};
use sha2::{Digest, Sha256};

use crate::generator::Generated;

/// The cache root and the directories under it
#[derive(Clone, Debug)]
pub struct Cache {
    pub root: PathBuf,
    /// The shared in-use lock (`IN_USE_LOCK`), held while any clone lives, so `warpspec
    /// cache clean` and `prune` wait for this process to finish with the cache
    pub _in_use: Option<Arc<File>>,
}

impl Cache {
    /// `--cache-dir`, else `$WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec` or the platform's
    /// default (`default_root`), created when missing
    pub fn locate(flag: Option<&Path>) -> Result<Self> {
        let root = Self::resolve(flag)?;
        std::fs::create_dir_all(&root)
            .wrap_err_with(|| format!("create cache directory {}", root.display()))?;
        let path = root.join(IN_USE_LOCK);
        let lock = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .wrap_err_with(|| format!("open {}", path.display()))?;
        lock.lock_shared()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(Self {
            root,
            _in_use: Some(Arc::new(lock)),
        })
    }

    /// The absolute cache root `locate` uses, without creating it, for the commands that only
    /// inspect or empty the cache
    pub fn resolve(flag: Option<&Path>) -> Result<PathBuf> {
        let var = |name| std::env::var_os(name).filter(|v| !v.is_empty());
        let root = match flag {
            Some(dir) => dir.to_path_buf(),
            None => match var("WARPSPEC_CACHE_DIR") {
                Some(dir) => PathBuf::from(dir),
                None => match var("XDG_CACHE_HOME") {
                    Some(dir) => PathBuf::from(dir).join("warpspec"),
                    None => default_root()?,
                },
            },
        };
        std::path::absolute(&root)
            .wrap_err_with(|| format!("resolve cache directory {}", root.display()))
    }

    pub fn runtime_dir(&self, hash: &str) -> PathBuf {
        self.root.join(RUNTIME).join(hash)
    }

    pub fn bundled_dir(&self, hash: &str) -> PathBuf {
        self.root.join(BUNDLED).join(hash)
    }

    pub fn model_dir(&self, key: &str) -> PathBuf {
        self.root.join(MODELS).join(key)
    }

    /// Kernels warpspec-ptx wrote, by model
    pub fn ptx_dir(&self) -> PathBuf {
        self.root.join(PTX)
    }

    /// Kernels NVRTC compiled, by model
    pub fn cuda_dir(&self) -> PathBuf {
        self.root.join(CUDA)
    }

    /// Where a search spills states it cannot hold in memory
    pub fn spill_dir(&self) -> PathBuf {
        self.root.join(SPILL)
    }

    /// cuda-oxide's cargo target directory for `arch`
    pub fn oxide_target_dir(&self, arch: &str) -> PathBuf {
        self.root.join(OXIDE_TARGETS).join(arch)
    }

    /// The generation recorded for the generator inputs `key` (`generator::input_key`)
    pub fn recorded(&self, key: &str) -> Option<Generated> {
        let text = std::fs::read(self.inputs_file(key)).ok()?;
        serde_json::from_slice(&text).ok()
    }

    /// Records `generated` as what the generator wrote for the inputs `key`
    pub fn record(&self, key: &str, generated: &Generated) -> Result<()> {
        let path = self.inputs_file(key);
        let dir = path.parent().expect("inputs/<key>.json has a parent");
        std::fs::create_dir_all(dir).wrap_err_with(|| format!("create {}", dir.display()))?;
        let tmp = path.with_extension(format!("partial-{}", std::process::id()));
        std::fs::write(&tmp, serde_json::to_vec(generated)?)
            .wrap_err_with(|| format!("write {}", tmp.display()))?;
        std::fs::rename(&tmp, &path)
            .wrap_err_with(|| format!("rename {} to {}", tmp.display(), path.display()))
    }

    /// Marks the generator inputs `key` as disputed: a cold check's compiled verdict on them
    /// disagreed with tier 0, so a later default check must run tier 0 again rather than
    /// trust what the generator wrote for them. Failing to write the mark fails nothing the
    /// check reports, as the cold check that disputed them stopped already
    pub fn dispute(&self, key: &str) {
        let path = self.disputed_file(key);
        if let Some(dir) = path.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let _ = std::fs::write(path, b"");
    }

    /// Whether [`Cache::dispute`] marked the generator inputs `key`
    pub fn disputed(&self, key: &str) -> bool {
        self.disputed_file(key).is_file()
    }

    fn disputed_file(&self, key: &str) -> PathBuf {
        self.root.join(INPUTS).join(format!("{key}{DISPUTED}"))
    }

    fn inputs_file(&self, key: &str) -> PathBuf {
        self.root.join(INPUTS).join(format!("{key}.json"))
    }

    /// Lowercase hex SHA-256 of the executable at `path` before the program runs: remembered
    /// by an earlier `exe_digest` of the file as it is now, which takes no reading of the file,
    /// or, where this platform remembers none (`MEMO`), hashed now, so a lookup keyed on it
    /// still finds what earlier checks recorded
    pub fn known_exe_digest(&self, path: &Path) -> Option<String> {
        self.known_digest(path, MEMO)
    }

    fn known_digest(&self, path: &Path, memo: bool) -> Option<String> {
        if !memo {
            return self.digest(path, false);
        }
        let id = file_identity(path)?;
        let text = std::fs::read_to_string(self.digest_memo(&id)).ok()?;
        let (who, digest) = text.split_once('\n')?;
        (who == id && digest.len() == 64).then(|| digest.to_string())
    }

    /// Lowercase hex SHA-256 of the executable at `path`, or `None` when it cannot be read or
    /// is a script (`#!`), whose bytes say nothing about the program it runs. Hashing a
    /// generator of several megabytes took longer than the rest of a warm check, so the digest
    /// is remembered under `digests/` by the file's identity (`file_identity`), which any write
    /// to the file changes
    pub fn exe_digest(&self, path: &Path) -> Option<String> {
        self.digest(path, MEMO)
    }

    fn digest(&self, path: &Path, memo: bool) -> Option<String> {
        if memo && let Some(d) = self.known_digest(path, true) {
            return Some(d);
        }
        let id = memo.then(|| file_identity(path)).flatten();
        let bytes = std::fs::read(path).ok()?;
        if bytes.starts_with(b"#!") {
            return None;
        }
        let digest = hash_bytes(&bytes);
        // the file may have changed while it was read, so the memo is kept only when its
        // identity is still the one read before
        if let Some(id) = id
            && file_identity(path).as_deref() == Some(id.as_str())
        {
            let _ = write_atomic(&self.digest_memo(&id), format!("{id}\n{digest}").as_bytes());
        }
        Some(digest)
    }

    fn digest_memo(&self, id: &str) -> PathBuf {
        self.root.join(DIGESTS).join(&id[..32])
    }

    /// The cargo target directory the runners built from runtime `hash` share. Another
    /// warpspec's runtime gets its own, so it never builds over this one's host library
    pub fn target_dir(&self, hash: &str) -> PathBuf {
        self.root.join(TARGETS).join(hash)
    }

    /// A fresh directory under `tmp/` for one invocation's scratch files, removed when the
    /// returned guard drops
    pub fn scratch(&self, tag: &str) -> Result<Scratch> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = self.root.join(TMP).join(format!(
            "{tag}-{}-{nanos}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).wrap_err_with(|| format!("create {}", dir.display()))?;
        Ok(Scratch(dir))
    }

    /// Holds the lock for runtime `hash` until dropped, serializing writes and stale-tree
    /// replacement for that runtime directory across processes
    pub fn runtime_lock(&self, hash: &str) -> Result<File> {
        std::fs::create_dir_all(&self.root)
            .wrap_err_with(|| format!("create {}", self.root.display()))?;
        let path = self
            .root
            .join(format!("{RUNTIME_LOCK_PREFIX}{hash}{LOCK_SUFFIX}"));
        let file = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .wrap_err_with(|| format!("open {}", path.display()))?;
        file.lock()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(file)
    }

    /// Holds the build lock until dropped. Runner builds share `targets/<hash>/`, and each copies
    /// the binary cargo writes at one fixed path out of it, so they take turns
    pub fn build_lock(&self, on_wait: impl FnOnce()) -> Result<File> {
        let path = self.root.join(BUILD_LOCK);
        let file = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .wrap_err_with(|| format!("open {}", path.display()))?;
        match file.try_lock() {
            Ok(()) => {}
            Err(std::fs::TryLockError::WouldBlock) => {
                on_wait();
                file.lock().wrap_err("wait for the build lock")?;
            }
            Err(std::fs::TryLockError::Error(e)) => {
                return Err(e).wrap_err_with(|| format!("lock {}", path.display()));
            }
        }
        Ok(file)
    }
}

pub const MODELS: &str = "models";
pub const CODE: &str = "code";
pub const INPUTS: &str = "inputs";
/// The suffix of `inputs/<key>.disputed`, [`Cache::dispute`]'s mark
const DISPUTED: &str = ".disputed";
pub const TARGETS: &str = "targets";
pub const OXIDE_TARGETS: &str = "target-oxide";
/// The cargo target directory every runner shared before `targets/<hash>/`
pub const LEGACY_TARGET: &str = "target";
pub const RUNTIME: &str = "runtime";
pub const BUNDLED: &str = "bundled";
pub const PTX: &str = "ptx";
pub const CUDA: &str = "cuda";
pub const NVRTC: &str = "nvrtc";
pub const TMP: &str = "tmp";
pub const SPILL: &str = "spill";
pub const DIGESTS: &str = "digests";
pub const BUILD_LOCK: &str = "build.lock";
/// Every process that locates the cache holds this shared, and `warpspec cache clean` and
/// `prune` hold it exclusively, so they never delete what a running check is using
pub const IN_USE_LOCK: &str = "cache.lock";
/// The lock `nvrtc_install::lock` takes, inside `nvrtc/`
pub const NVRTC_INSTALL_LOCK: &str = "install.lock";
const RUNTIME_LOCK_PREFIX: &str = "runtime-";
/// The runtime locks, `runtime-<hash>.lock`, as reports name them together
pub const RUNTIME_LOCKS: &str = "runtime-*.lock";
const LOCK_SUFFIX: &str = ".lock";

/// Every top-level directory the cache writes, by the area it belongs to
const LAYOUT: &[(&str, Area)] = &[
    (MODELS, Area::Models),
    (INPUTS, Area::Models),
    (CODE, Area::Code),
    (TARGETS, Area::Build),
    (OXIDE_TARGETS, Area::Build),
    (LEGACY_TARGET, Area::Build),
    (RUNTIME, Area::Runtime),
    (BUNDLED, Area::Runtime),
    (PTX, Area::Kernels),
    (CUDA, Area::Kernels),
    (NVRTC, Area::Nvrtc),
    (TMP, Area::Scratch),
    (SPILL, Area::Scratch),
    (DIGESTS, Area::Scratch),
];

/// What an entry of the cache holds
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Area {
    /// Generated models with their compiled runners and lowerings, and the generator
    /// records that point at them
    Models,
    /// Native code Cranelift compiled for models, `.wscode` files within a budget
    Code,
    /// Cargo build directories for rustc-built runners and cuda-oxide kernels
    Build,
    /// The embedded host sources and the generator's bundled modules
    Runtime,
    /// GPU kernels compiled as PTX or with NVRTC
    Kernels,
    /// NVRTC downloaded from NVIDIA
    Nvrtc,
    /// Scratch space, spilled states and remembered executable digests
    Scratch,
    /// The lock files concurrent processes coordinate through, which nothing deletes
    Locks,
    /// Anything warpspec does not write, which nothing deletes
    Other,
}

impl Area {
    pub const ALL: [Self; 9] = [
        Self::Models,
        Self::Code,
        Self::Build,
        Self::Runtime,
        Self::Kernels,
        Self::Nvrtc,
        Self::Scratch,
        Self::Locks,
        Self::Other,
    ];

    /// The area whose top-level directory is `name`, if any
    pub fn of_dir(name: &str) -> Option<Self> {
        LAYOUT.iter().find(|(n, _)| *n == name).map(|(_, a)| *a)
    }

    /// The area of `name`, a top-level file: a lock, or something warpspec does not write
    pub fn of_file(name: &str) -> Self {
        let runtime_lock = name
            .strip_prefix(RUNTIME_LOCK_PREFIX)
            .and_then(|n| n.strip_suffix(LOCK_SUFFIX))
            .is_some_and(|h| is_hex(h, 16));
        if name == BUILD_LOCK || name == IN_USE_LOCK || runtime_lock {
            Self::Locks
        } else {
            Self::Other
        }
    }

    /// The top-level directories this area owns
    pub fn dirs(self) -> impl Iterator<Item = &'static str> {
        LAYOUT
            .iter()
            .filter(move |(_, a)| *a == self)
            .map(|(n, _)| *n)
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Models => "models",
            Self::Code => "code",
            Self::Build => "build",
            Self::Runtime => "runtime",
            Self::Kernels => "kernels",
            Self::Nvrtc => "nvrtc",
            Self::Scratch => "scratch",
            Self::Locks => "locks",
            Self::Other => "other",
        }
    }
}

/// The area of `name`, a child of the top-level directory `top` (at `dir`): `top`'s own when
/// its name is one warpspec writes there, `Locks` for a lock, and `Other` for anything else,
/// such as a file a user left there or a directory `--cache-dir` named by mistake, so
/// `warpspec cache clean` and `prune` delete only what warpspec wrote
pub fn child_area(top: &str, dir: &Path, name: &str, is_dir: bool) -> Area {
    let Some(area) = Area::of_dir(top) else {
        return Area::Other;
    };
    // a partial file write_atomic or record left behind: `<name>.partial-<pid>`
    let settled = |n: &str| match n.split_once(".partial-") {
        Some((base, pid)) if is_digits(pid) => base.to_string(),
        _ => n.to_string(),
    };
    let ours = match top {
        MODELS => is_dir && is_hex(name, 20),
        INPUTS => {
            let n = settled(name);
            !is_dir
                && (is_hex(&n, 64)
                    || n.strip_suffix(".json")
                        .or_else(|| n.strip_suffix(DISPUTED))
                        .is_some_and(|k| is_hex(k, 64)))
        }
        DIGESTS => !is_dir && is_hex(&settled(name), 32),
        CODE if name == crate::zero_rustc::code_cache::LOCK => return Area::Locks,
        CODE => !is_dir && crate::zero_rustc::code_cache::is_cache_file(name),
        TARGETS | RUNTIME | BUNDLED => is_dir && is_hex(name, 16),
        OXIDE_TARGETS => is_dir && name.strip_prefix("sm_").is_some_and(is_digits),
        // a cargo target directory, which cargo tags; an untagged `target/` is not ours
        LEGACY_TARGET => dir.join("CACHEDIR.TAG").is_file(),
        PTX | CUDA => !is_dir && is_kernel_file(name),
        NVRTC if name == NVRTC_INSTALL_LOCK => return Area::Locks,
        NVRTC => is_dir && is_nvrtc_dir(name),
        TMP => is_dir && is_scratch_dir(name),
        SPILL => {
            is_dir
                && name
                    .strip_prefix("warpspec-spill-")
                    .and_then(|r| r.split_once('-'))
                    .is_some_and(|(pid, nanos)| is_digits(pid) && is_digits(nanos))
        }
        _ => false,
    };
    if ours { area } else { Area::Other }
}

fn is_hex(s: &str, len: usize) -> bool {
    s.len() == len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// `<key>.ptx` or `<key>.cubin`, or one being written, `<key>.<ext>.<pid>.tmp`
fn is_kernel_file(name: &str) -> bool {
    let Some((key, rest)) = name.split_once('.') else {
        return false;
    };
    let ext_ok = |e: &str| e == "ptx" || e == "cubin";
    is_hex(key, 20)
        && match rest.split_once('.') {
            None => ext_ok(rest),
            Some((ext, tail)) => ext_ok(ext) && tail.strip_suffix(".tmp").is_some_and(is_digits),
        }
}

/// An install `<version>-<platform>`, its staging `.<version>-<pid>-<nanos>` or the copy an
/// install set aside, `.<version>-<platform>.replaced`
fn is_nvrtc_dir(name: &str) -> bool {
    let (hidden, n) = match name.strip_prefix('.') {
        Some(n) => (true, n),
        None => (false, name),
    };
    let n = match n.strip_suffix(".replaced") {
        Some(n) if hidden => n,
        Some(_) => return false,
        None => n,
    };
    let Some((version, rest)) = n.split_once('-') else {
        return false;
    };
    version.contains('.')
        && version.split('.').all(is_digits)
        && !rest.is_empty()
        && rest
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

/// A `Cache::scratch` directory, `<tag>-<pid>-<nanos>-<seq>`, as are the C-compiler probe
/// directories releases before the C backend was removed left
fn is_scratch_dir(name: &str) -> bool {
    let mut parts = name.rsplitn(4, '-');
    let numbers = (&mut parts).take(3).all(is_digits);
    numbers
        && parts.next().is_some_and(|tag| {
            !tag.is_empty()
                && tag
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        })
}

/// Who may delete from the cache now
pub enum Maintenance {
    /// No process is using the cache, and none can start until this is dropped
    Held(File),
    /// A process holds the cache's in-use lock, so nothing may be deleted
    Busy,
}

/// Takes the cache's in-use lock exclusively without waiting, for deleting from the cache at
/// `root`, which exists
pub fn maintenance(root: &Path) -> std::io::Result<Maintenance> {
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(root.join(IN_USE_LOCK))?;
    match file.try_lock() {
        Ok(()) => Ok(Maintenance::Held(file)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(Maintenance::Busy),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
    }
}

/// `~/.cache/warpspec`
#[cfg(not(windows))]
fn default_root() -> Result<PathBuf> {
    let home = std::env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| eyre!("no cache directory: set HOME, WARPSPEC_CACHE_DIR or --cache-dir"))?;
    Ok(PathBuf::from(home).join(".cache").join("warpspec"))
}

/// `%LOCALAPPDATA%\warpspec`, which stays on this machine rather than roaming with the profile
#[cfg(windows)]
fn default_root() -> Result<PathBuf> {
    let local = std::env::var_os("LOCALAPPDATA")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| {
            eyre!("no cache directory: set LOCALAPPDATA, WARPSPEC_CACHE_DIR or --cache-dir")
        })?;
    Ok(PathBuf::from(local).join("warpspec"))
}

/// A scratch directory, removed with everything in it when dropped
#[derive(Debug)]
pub struct Scratch(PathBuf);

impl Scratch {
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // a directory renamed into place is gone from here already
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Lowercase hex SHA-256 of `bytes`
fn hash_bytes(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Lowercase hex SHA-256 over `parts`, each length-prefixed so that no two part lists
/// hash the same
pub fn hash_parts<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> String {
    let mut h = Sha256::new();
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// Whether digests are remembered, which takes `file_identity`'s inode and change time.
/// Windows exposes neither on stable Rust, and a file replaced there with its old size and
/// modification time would keep the old digest, so it hashes every time
const MEMO: bool = cfg!(unix);

/// What identifies the file at `path` without reading it: its path, size and modification
/// time, and on Unix its device, inode and change time, which no tool sets back, so a file
/// rewritten in place with its old size and modification time still gets another
pub fn file_identity(path: &Path) -> Option<String> {
    let meta = std::fs::metadata(path).ok()?;
    let modified = meta
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?
        .as_nanos();
    #[cfg(unix)]
    let extra = {
        use std::os::unix::fs::MetadataExt;
        format!(
            "{} {} {}.{}",
            meta.dev(),
            meta.ino(),
            meta.ctime(),
            meta.ctime_nsec()
        )
    };
    #[cfg(not(unix))]
    let extra = String::new();
    Some(hash_parts([
        path.as_os_str().as_encoded_bytes(),
        &meta.len().to_le_bytes(),
        &modified.to_le_bytes(),
        extra.as_bytes(),
    ]))
}

/// Writes `bytes` to `to` through a temporary file and a rename, so no reader sees part of it
fn write_atomic(to: &Path, bytes: &[u8]) -> Result<()> {
    let dir = to.parent().expect("a cache file has a parent");
    std::fs::create_dir_all(dir).wrap_err_with(|| format!("create {}", dir.display()))?;
    let tmp = to.with_extension(format!("partial-{}", std::process::id()));
    std::fs::write(&tmp, bytes).wrap_err_with(|| format!("write {}", tmp.display()))?;
    std::fs::rename(&tmp, to)
        .wrap_err_with(|| format!("rename {} to {}", tmp.display(), to.display()))
}

/// Copies `from` to `to` through a temporary file and a rename, keeping the permissions
pub fn copy_atomic(from: &Path, to: &Path) -> Result<()> {
    let tmp = to.with_extension(format!("partial-{}", std::process::id()));
    std::fs::copy(from, &tmp)
        .wrap_err_with(|| format!("copy {} to {}", from.display(), tmp.display()))?;
    std::fs::rename(&tmp, to)
        .wrap_err_with(|| format!("rename {} to {}", tmp.display(), to.display()))
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::Cache;

    /// The digest is remembered for the file as it is, and a rewrite of the file is hashed
    /// again; a script has none
    #[test]
    fn an_executable_s_digest_is_remembered_until_it_changes() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache {
            root: dir.path().join("cache"),
            _in_use: None,
        };
        let exe = dir.path().join("tla-gpu-gen");
        std::fs::write(&exe, b"generator one").unwrap();
        assert_eq!(cache.known_digest(&exe, true), None);
        let one = cache.digest(&exe, true).unwrap();
        assert_eq!(
            one,
            "a738335ecd000a6b220df198f739ba0da3a23e8124749c2384fd3d1ac6fcff31"
        );
        assert_eq!(
            cache.known_digest(&exe, true).as_deref(),
            Some(one.as_str())
        );

        // the same length, so only the file's identity tells the two apart: its inode and
        // change time on Unix, while elsewhere only the modification time could, which a
        // coarse clock may leave unchanged
        std::fs::write(&exe, b"generator two").unwrap();
        #[cfg(unix)]
        assert_eq!(cache.known_digest(&exe, true), None);
        let two = "8b955764476ffd9487a715966495f11c70277882af5f7e61df78aca27bf7fd0d";
        #[cfg(unix)]
        assert_eq!(cache.digest(&exe, true).as_deref(), Some(two));

        // with no memo, as on Windows, the digest is hashed up front, so a lookup keyed on it
        // still hits, and nothing is remembered
        let bare = Cache {
            root: dir.path().join("bare"),
            _in_use: None,
        };
        assert_eq!(bare.known_digest(&exe, false).as_deref(), Some(two));
        assert_eq!(bare.digest(&exe, false).as_deref(), Some(two));
        assert!(!bare.root.join("digests").exists());

        let script = dir.path().join("launcher");
        std::fs::write(&script, b"#!/bin/sh\nexec tla-gpu-gen \"$@\"\n").unwrap();
        assert_eq!(cache.exe_digest(&script), None);
    }

    #[test]
    fn each_runtime_builds_in_its_own_target_dir() {
        let cache = Cache {
            root: PathBuf::from("/cache"),
            _in_use: None,
        };
        assert_eq!(cache.target_dir("0a1b"), Path::new("/cache/targets/0a1b"));
        assert_ne!(cache.target_dir("0a1b"), cache.target_dir("2c3d"));
    }
}
