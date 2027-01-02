//! The compiled code warpspec keeps between runs, and every rule for reading, publishing,
//! leasing and removing it
//!
//! [`Store`] is one run's cache. [`Store::keyed`] gives the entries of a compiled package, as a
//! [`Keyed`], and [`Store::input_key`] probes for a warm one before compiling. An entry is
//! written in four steps, each a type the next one needs:
//!
//! 1. [`lease::SharedLayout`] holds the layout, so nothing is removed meanwhile
//! 2. `PublishPermit` keeps every other writer out, and is consumed by staging one entry
//! 3. `StagedEntry` holds complete files no reader can see, and is consumed by publishing them
//! 4. `Released` is the hold given up again, and is consumed by the trim that follows a write
//!
//! Removing entries takes an [`lease::ExclusiveLayout`], which no live reader or writer allows
//!
//! What a failure leaves, by where it happens:
//!
//! - before an entry is published, dropping it removes its files and then lets the next writer
//!   in, so no reader sees any of it
//! - a process killed there leaves its staged files, which no reader looks for and the next
//!   trim removes as [`eviction`]'s abandoned entries
//! - between the renames of one entry, a reader finds files whose checksum or stamp does not
//!   match, uses none that depends on the missing one, and the next write completes the entry
//! - a damaged, foreign-target or oversized entry is a miss, never an error
//! - a file or directory warpspec did not write is never replaced or removed, whatever its name
//!   and marker: a check that needs its place runs without the cache
//! - a cache that cannot keep metadata, a warm startup or a trim still answers the check, which
//!   only loses speed
//!
<<<<<<< HEAD
//! A change here reaches the JIT, rustc, CUDA and Metal backends through [`Store`], `gen --target
||||||| 3e86a7b80
//! A change here reaches the JIT, rustc and CUDA backends through [`Store`], `gen --target
=======
//! A change here reaches the JIT and CUDA backends through [`Store`], `gen --target
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
//! wscode` through [`image()`] and `warpspec cache` through [`eviction`]. `tests/cache_eviction.rs`,
//! `tests/code_cache.rs` and `tests/cache_doctor.rs` check it from outside
//!
//! - `entry` is where an entry lives, `EntryFile::owns` and `EntryTree::owns` what proves that
//!   warpspec wrote what stands there, and `inventory` what a directory of its may hold
//! - `policy` is what the cache limits keep
//! - `key` is what an entry is stored under
//! - `lookup` finds entries by key, `model` rebuilds a checkable model from a pair of them
//! - `image`, `meta` and `startup` own `.wscode`, `.wsmeta` and `.wswarm` entries, `frame` their
//!   checksummed encoding
<<<<<<< HEAD
//! - `health` finds what would keep a check from using the cache directory
//! - `survey` lists everything under the cache directory for `warpspec cache status`
//! - `runner` owns rustc runners and the directory they are built in, `kernel` the GPU kernels
||||||| 3e86a7b80
//! - `runner` owns rustc runners and the directory they are built in, `kernel` the CUDA kernels
=======
//! - `kernel` owns the CUDA kernels
//!
//! Releases before 0.5.0 also kept the runners rustc built, and the directory they were built
//! in. Nothing reads those entries now, but [`eviction`] still counts them and removes them
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

mod entry;
pub(crate) mod eviction;
mod frame;
pub(crate) mod health;
mod image;
mod inventory;
mod kernel;
pub(crate) mod key;
pub(crate) mod lease;
mod lookup;
mod meta;
mod model;
mod nvrtc;
mod policy;
mod startup;
pub(crate) mod survey;

pub(crate) use kernel::KernelSession;
pub(crate) use lookup::{CodeUse, InputKey, Keyed, WarmLookup};
pub(crate) use model::{CachedModel, WarmJit};
<<<<<<< HEAD
pub(crate) use nvrtc::Installs;
pub(crate) use policy::{DEFAULT_LIMIT, Limits, limit_set};
pub(crate) use runner::RunnerDir;
pub(crate) use startup::{LoadedWarmStartup, WarmStartupMeta, load_warm_startup};
||||||| 3e86a7b80
pub(crate) use policy::{DEFAULT_LIMIT, Limits};
pub(crate) use runner::RunnerDir;
pub(crate) use startup::{LoadedWarmStartup, WarmStartupMeta, load_warm_startup};
=======
pub(crate) use policy::{DEFAULT_LIMIT, Limits};
pub(crate) use startup::{LoadedWarmStartup, WarmStartupMeta, WarmWalk, load_warm_startup};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

use crate::{
    install::Pinned,
    request::{Cache, Request},
};
use color_eyre::eyre::{Result, eyre};
use entry::EntryFile;
use health::Keeping;
use image::{ImageEntry, TraceCode, VerdictPackage};
use key::Key;
use std::{
    env,
    path::{Path, PathBuf},
};
use warpspec_cranelift::{TracedImage, wscode::Artifact};
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_interp::Options;

pub(crate) fn root(dir: Option<PathBuf>) -> Result<PathBuf> {
    let dir =
        crate::request::cache_directory(dir, &|key| env::var_os(key)).map_err(|e| eyre!(e))?;
    Ok(resolve(dir.map(|(path, _)| path))?)
}

/// The run named no cache directory, and the system has none for this user
#[derive(Debug)]
pub(crate) struct NoDirectory;

impl std::fmt::Display for NoDirectory {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("no cache directory: set HOME, WARPSPEC_CACHE_DIR or --cache-dir")
    }
}

impl std::error::Error for NoDirectory {}

/// The cache root, `dir` or the one of the OS, in the platform's own separators and without
/// redundant ones. Every path of an entry starts with it, so one entry has one spelling however
/// the user wrote the directory
fn resolve(dir: Option<PathBuf>) -> Result<PathBuf, NoDirectory> {
    let dir = match dir {
        Some(dir) => dir,
        None => {
            os_root(cfg!(windows), &|key| env::var_os(key), env::home_dir()).ok_or(NoDirectory)?
        }
    };
    Ok(dir.components().collect())
}

/// Where the cache is when nobody says: `$XDG_CACHE_HOME/warpspec`, else `~/.cache/warpspec`, or
/// `%LOCALAPPDATA%\warpspec` on Windows, which stays on the machine rather than roaming with the
/// profile. `warpspec_host::liveness::default_spill_root` follows the same rule
fn os_root(
    windows: bool,
    var: &dyn Fn(&str) -> Option<std::ffi::OsString>,
    home: Option<PathBuf>,
) -> Option<PathBuf> {
    let var = |key| var(key).filter(|v| !v.is_empty()).map(PathBuf::from);
    let parent = var("XDG_CACHE_HOME").or_else(|| {
        if windows {
            var("LOCALAPPDATA")
        } else {
            home.map(|home| home.join(".cache"))
        }
    })?;
    Some(parent.join("warpspec"))
}

/// The NVRTC installs beside the entries of the cache `cache` configures, which `--no-cache` does
/// not turn off
pub(crate) fn nvrtc_installs(cache: &crate::request::Cache) -> Result<Installs, NoDirectory> {
    resolve(cache.directory().cloned()).map(Installs::under)
}

/// The encoded code image the cache at `root` holds under `key`
pub(crate) fn read(root: &Path, key: &Key) -> Result<Vec<u8>> {
    EntryFile::Code.read(root, key)
}

/// The native image of `package`, with the same warm metadata as a JIT check
pub(crate) fn image(
    _pinned: &Pinned,
    root: &Path,
    key: &Key,
    package: &CompiledPackage,
    limits: Limits,
) -> Result<Artifact> {
    let entry = ImageEntry {
        root,
        key,
        verdict: VerdictPackage::of(package).ok_or_else(|| eyre!("missing verdict module"))?,
        limits,
    };
    Ok(entry.cached_or_compiled(TraceCode::Lazy)?.0)
}

/// The cache one run of a model reads and writes
pub(crate) struct Store {
    root: PathBuf,
    spec: PathBuf,
    cfg: PathBuf,
    options: Options,
    limits: Limits,
}

impl Store {
    /// The cache a check reads and writes, and where it may keep what it compiles. There is no
    /// cache under `--no-cache`, nor where the system has no directory for it, which stops no
    /// check; the pin keeps an upgrade from replacing this warpspec while the check writes there
    pub(crate) fn for_check(request: &Request, pinned: &Pinned) -> (Option<Self>, Keeping) {
        let store = Self::for_model(
            &request.spec,
            &request.cfg,
            &request.options,
            &request.effects.cache,
            pinned,
        );
        let keeping = match &store {
            Ok(Some(store)) if store.limits.enabled() => Keeping::In(store.root.clone()),
            Ok(_) => Keeping::Nothing,
            Err(NoDirectory) => Keeping::Nowhere,
        };
        (store.ok().flatten(), keeping)
    }

    /// The cache a run of the model `spec` and `cfg` name reads and writes under `cache`'s
    /// policy, none under `--no-cache`; the pin keeps an upgrade from replacing this warpspec
    /// while the run writes there
    pub(crate) fn for_model(
        spec: &Path,
        cfg: &Path,
        options: &Options,
        cache: &Cache,
        _pinned: &Pinned,
    ) -> Result<Option<Self>, NoDirectory> {
        Self::for_model_unpinned(spec, cfg, options, cache)
    }

    fn for_model_unpinned(
        spec: &Path,
        cfg: &Path,
        options: &Options,
        cache: &Cache,
    ) -> Result<Option<Self>, NoDirectory> {
        let Some((dir, limits)) = policy::configured(cache) else {
            return Ok(None);
        };
        Ok(Some(Self {
            root: resolve(dir)?,
            spec: spec.to_owned(),
            cfg: cfg.to_owned(),
            options: options.clone(),
            limits,
        }))
    }

    /// Whether JIT `.wscode` images may be read from or written to this cache
    pub(crate) fn keeps_images(&self) -> bool {
        self.limits.keeps_images()
    }

    /// Whether the `.wscode` directory already exists under this cache root
    pub(crate) fn has_code_dir(&self) -> bool {
        EntryFile::Code.dir(&self.root).path().is_dir()
    }

    /// Persists a lazily compiled `traced` image into the existing cached `.wscode` entry under
    /// `key` and refreshes its paired `.wsmeta` checksum, respecting cache limits and atomic
    /// replacement. Returns `true` when the on-disk `.wscode` entry now
    /// carries compiled trace walks (whether newly upgraded or already present)
    pub(crate) fn persist_traced(
        &self,
        key: &Key,
        traced: TracedImage,
        package: Option<&CompiledPackage>,
    ) -> bool {
        image::persist_traced(&self.root, self.limits, key, traced, package)
    }
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::{Result, Store};
    use crate::request::Request;
    use std::path::Path;

    /// Constructs a cache store for unit tests without holding the process-wide upgrade lock
    /// on the test binary directory, which `install::tests` acquires exclusively
    pub(crate) fn store_for_check(request: &Request) -> Result<Option<Store>> {
        store_for_model(
            &request.spec,
            &request.cfg,
            &request.options,
            &request.effects.cache,
        )
    }

    pub(crate) fn store_for_model(
        spec: &Path,
        cfg: &Path,
        options: &warpspec_interp::Options,
        cache: &crate::request::Cache,
    ) -> Result<Option<Store>> {
        Ok(Store::for_model_unpinned(spec, cfg, options, cache)?)
    }
}

#[cfg(test)]
mod tests;
