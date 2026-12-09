//! Trimming the managed areas of the cache's layout to the cap
//!
//! A session that wrote to the cache trims the layout (`v1/`) when it ends, holding its
//! `cache.lock` exclusively ([`crate::cache::Cache`]). Every process that opens the layout
//! holds that lock shared, and no release without it opens the layout, so no process is using
//! any entry: the trim first removes other versions' entries (older `runtime/`, `bundled/`,
//! `targets/`, a `target/`, other-build `code/*.wscode`) and partial files their dead writers
//! left, then the least recently used managed entries across all areas until total managed size
//! is at or below the cap, removing first any entry that alone exceeds the cap ([`Rank`]).
//! Locks, `tmp/`, `spill/`, foreign files, the active runtime/bundled version, and the entries
//! the session used are never evicted, and nothing outside the layout, such as `nvrtc/` or what
//! releases before it wrote, is looked at
//!
//! A cargo build directory the session compiled in (`targets/<hash>/`, `target-oxide/<arch>/`)
//! does not count toward the cap in that session's trim. A normal one is larger than the default
//! cap by itself, so counting it would remove every other compiled runner on each build and
//! leave nothing to reuse. The next session that does not build there counts it, and removes
//! it first when it alone exceeds the cap

use std::collections::BTreeSet;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use crate::cache::{self, ActiveVersions, Area, FileKind, LEGACY_TARGET, Retention};

/// What one trim removed
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Evicted {
    /// Stale-version directories and abandoned partial files removed
    pub stale: u64,
    /// Managed entries removed least recently used first to fit the cap
    pub lru: u64,
    pub freed_bytes: u64,
}

/// Apparent size, file count and newest file modification time of a cache entry
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EntryMetrics {
    pub bytes: u64,
    pub files: u64,
    pub modified: Option<SystemTime>,
}

/// Measures `path` without following symlinks, saturating byte and file counts
pub fn measure_entry(path: &Path) -> EntryMetrics {
    let mut metrics = EntryMetrics::default();
    walk(path, &mut metrics);
    // an entry with no files has only its directory's modification time
    if metrics.modified.is_none() {
        metrics.modified = std::fs::symlink_metadata(path)
            .and_then(|m| m.modified())
            .ok();
    }
    metrics
}

fn walk(path: &Path, metrics: &mut EntryMetrics) {
    let Ok(meta) = std::fs::symlink_metadata(path) else {
        return;
    };
    if meta.is_dir() {
        if let Ok(rd) = std::fs::read_dir(path) {
            for child in rd.flatten() {
                walk(&child.path(), metrics);
            }
        }
        return;
    }
    metrics.files = metrics.files.saturating_add(1);
    metrics.bytes = metrics.bytes.saturating_add(meta.len());
    if let Ok(m) = meta.modified() {
        metrics.modified = Some(metrics.modified.map_or(m, |old| old.max(m)));
    }
}

/// Trims the layout at `root` to `cap` bytes, keeping the entries under `protected`. The caller
/// holds the layout's `cache.lock` exclusively, which no process using it can share
pub fn trim(root: &Path, cap: u64, protected: &BTreeSet<PathBuf>) -> Evicted {
    trim_at(root, cap, protected, &ActiveVersions::current())
}

/// One child of a managed area's top-level directory, which counts toward the unified cap
/// whatever its [`Retention`]
#[derive(Clone, Debug)]
pub struct ManagedEntry {
    pub top: &'static str,
    pub area: Area,
    pub retention: Retention,
    pub path: PathBuf,
    pub metrics: EntryMetrics,
}

/// Every entry of a managed area of the layout at `root`: the one definition of managed bytes
/// that `cache status`, trimming and `cache prune` all hold to the cap. Active
/// `runtime/`/`bundled/` trees and protected entries count here even though nothing removes
/// them; symlinked area directories, locks and foreign files do not.
///
/// Best-effort for automatic background eviction ([`trim_at`]): unreadable areas are skipped so
/// a check never fails on an unrelated cache permission error. Manual `cache prune` calls
/// [`try_managed_entries`] so read errors fail instead of reporting an empty cache
pub fn managed_entries(root: &Path, versions: &ActiveVersions) -> Vec<ManagedEntry> {
    scan_managed_entries(root, versions, false).unwrap_or_default()
}

/// Like [`managed_entries`], surfacing real I/O errors such as `PermissionDenied` on `root` or
/// any managed area directory instead of presenting an incomplete scan as complete
pub fn try_managed_entries(
    root: &Path,
    versions: &ActiveVersions,
) -> std::io::Result<Vec<ManagedEntry>> {
    scan_managed_entries(root, versions, true)
}

fn scan_managed_entries(
    root: &Path,
    versions: &ActiveVersions,
    strict: bool,
) -> std::io::Result<Vec<ManagedEntry>> {
    if strict {
        match std::fs::read_dir(root) {
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
            Err(e) => return Err(e),
        }
    }
    let mut out = Vec::new();
    for &top in cache::MANAGED_TOP_DIRS {
        let dir = root.join(top);
        let dir_meta = match std::fs::symlink_metadata(&dir) {
            Ok(m) => m,
            Err(e) if e.kind() == ErrorKind::NotFound || !strict => continue,
            Err(e) => return Err(e),
        };
        // never follow a symlink standing in for a cache area directory
        if !dir_meta.is_dir() {
            continue;
        }
        // a legacy shared cargo `target/` is classified and removed as one atomic unit so its
        // marker is never dropped while its build artifacts remain
        if top == LEGACY_TARGET {
            if strict {
                match std::fs::read_dir(&dir) {
                    Ok(_) => {}
                    Err(e) if e.kind() == ErrorKind::NotFound => continue,
                    Err(e) => return Err(e),
                }
            }
            if cache::is_legacy_target(root, &dir) {
                out.push(ManagedEntry {
                    top,
                    area: Area::Build,
                    retention: cache::classify_retention(top, LEGACY_TARGET, versions),
                    metrics: measure_entry(&dir),
                    path: dir,
                });
            }
            continue;
        }
        let entries = match std::fs::read_dir(&dir) {
            Ok(rd) => rd,
            Err(e) if e.kind() == ErrorKind::NotFound || !strict => continue,
            Err(e) => return Err(e),
        };
        for child in entries {
            let child = match child {
                Ok(c) => c,
                Err(e) if e.kind() == ErrorKind::NotFound || !strict => continue,
                Err(e) => return Err(e),
            };
            let ft = match child.file_type() {
                Ok(ft) => ft,
                Err(e) if e.kind() == ErrorKind::NotFound || !strict => continue,
                Err(e) => return Err(e),
            };
            let kind = FileKind::of(ft);
            let name = child.file_name().to_string_lossy().into_owned();
            let path = child.path();
            let area = cache::child_area(top, &name, kind, &path);
            if !area.is_managed() {
                continue;
            }
            out.push(ManagedEntry {
                top,
                area,
                retention: cache::classify_retention(top, &name, versions),
                metrics: measure_entry(&path),
                path,
            });
        }
    }
    Ok(out)
}

/// Total bytes of `entries`, saturating
pub fn total_bytes(entries: &[ManagedEntry]) -> u64 {
    entries
        .iter()
        .fold(0u64, |acc, e| acc.saturating_add(e.metrics.bytes))
}

/// Where an entry stands in the order a trim to a cap and `cache prune --max-bytes` remove
/// entries in, first to last; within a rank, least recently used first
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rank {
    /// Another version's entry or a dead writer's partial file, which nothing will read
    Stale,
    /// An entry larger than the cap by itself, which can never fit beside anything, so removing
    /// it first spares entries that do fit, such as compiled runners beside a cargo build
    /// directory larger than the cap
    Oversize,
    /// Any other prunable entry
    Lru,
}

impl Rank {
    /// The rank of a prunable entry of `bytes` under `cap`, None for one never removed
    pub fn of(retention: Retention, bytes: u64, cap: u64) -> Option<Self> {
        match retention {
            Retention::StaleVersion => Some(Self::Stale),
            Retention::Lru if bytes > cap => Some(Self::Oversize),
            Retention::Lru => Some(Self::Lru),
            Retention::NeverEvict | Retention::ActiveVersion => None,
        }
    }
}

/// Sorts `items` into the order a trim to `cap` removes them in: by [`Rank`], then least
/// recently used, then by path. `key` gives each item's rank, modification time and path
pub fn sort_for_eviction<T>(
    items: &mut [T],
    key: impl Fn(&T) -> (Rank, Option<SystemTime>, &Path),
) {
    items.sort_by(|a, b| key(a).cmp(&key(b)));
}

/// Core trim with injectable `versions` for deterministic testing
pub(crate) fn trim_at(
    root: &Path,
    cap: u64,
    protected: &BTreeSet<PathBuf>,
    versions: &ActiveVersions,
) -> Evicted {
    let mut out = Evicted::default();

    let protected_roots: BTreeSet<PathBuf> = protected
        .iter()
        .map(|p| cache::entry_root(root, p).unwrap_or_else(|| p.clone()))
        .collect();

    let mut counted: u64 = 0;
    let mut removable: Vec<(Rank, ManagedEntry)> = Vec::new();
    for e in managed_entries(root, versions) {
        if protected_roots.contains(&e.path) {
            // the build directory this session compiled in stays outside the cap until a
            // session that does not use it trims, so it never crowds out the runners
            if e.area != Area::Build {
                counted = counted.saturating_add(e.metrics.bytes);
            }
            continue;
        }
        counted = counted.saturating_add(e.metrics.bytes);
        if let Some(rank) = Rank::of(e.retention, e.metrics.bytes, cap) {
            removable.push((rank, e));
        }
    }
    sort_for_eviction(&mut removable, |(rank, e)| {
        (*rank, e.metrics.modified, e.path.as_path())
    });

    // stale entries always go; the rest go in order until what is left fits the cap, and a cap
    // of 0 keeps none of them
    for (rank, e) in removable {
        if rank != Rank::Stale && cap > 0 && counted <= cap {
            break;
        }
        if remove_entry_safe(&e.path) == Removal::Gone {
            counted = counted.saturating_sub(e.metrics.bytes);
            if rank == Rank::Stale {
                out.stale = out.stale.saturating_add(1);
            } else {
                out.lru = out.lru.saturating_add(1);
            }
            out.freed_bytes = out.freed_bytes.saturating_add(e.metrics.bytes);
        }
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Removal {
    Gone,
    Kept,
}

/// Removes a regular file or real directory without following symlinks, treating `NotFound` as
/// already removed
fn remove_entry_safe(path: &Path) -> Removal {
    let meta = match std::fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == ErrorKind::NotFound => return Removal::Gone,
        Err(_) => return Removal::Kept,
    };
    if meta.is_symlink() {
        return Removal::Kept;
    }
    let res = if meta.is_dir() {
        std::fs::remove_dir_all(path)
    } else if meta.is_file() {
        std::fs::remove_file(path)
    } else {
        return Removal::Kept;
    };
    match res {
        Ok(()) => Removal::Gone,
        Err(e) if e.kind() == ErrorKind::NotFound => Removal::Gone,
        Err(_) => Removal::Kept,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};
    use std::time::{Duration, SystemTime};

    use super::{Evicted, trim_at};
    use crate::cache::{self, ActiveVersions};

    const HASH: &str = "0123456789abcdef";
    const OTHER_HASH: &str = "fedcba9876543210";
    const VERSIONS: ActiveVersions = ActiveVersions {
        runtime_hash: HASH,
        code_build: None,
    };

    /// Sets the modification time of every file under `path` to `ago` before now
    fn age(path: &Path, ago: Duration) {
        if path.is_dir() {
            for e in std::fs::read_dir(path).unwrap() {
                age(&e.unwrap().path(), ago);
            }
        } else {
            std::fs::File::options()
                .write(true)
                .open(path)
                .unwrap()
                .set_modified(SystemTime::now() - ago)
                .unwrap();
        }
    }

    /// A stamped `models/<key>/` holding a runner of `bytes` bytes, last used `ago` before now
    fn model(root: &Path, key: char, bytes: usize, ago: Duration) -> PathBuf {
        let key = key.to_string().repeat(20);
        let dir = root.join(cache::MODELS).join(&key);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(cache::MODEL_MARKER),
            cache::model_marker_text(&key),
        )
        .unwrap();
        std::fs::write(dir.join("runner"), vec![0u8; bytes]).unwrap();
        age(&dir, ago);
        dir
    }

    /// A stamped cargo build directory `targets/<hash>/` holding a runner of `bytes` bytes, last
    /// used `ago` before now
    fn target(root: &Path, hash: &str, bytes: usize, ago: Duration) -> PathBuf {
        let dir = root.join(cache::TARGETS).join(hash);
        std::fs::create_dir_all(dir.join("release")).unwrap();
        std::fs::write(
            dir.join(cache::TARGET_MARKER),
            cache::target_marker_text("host", hash),
        )
        .unwrap();
        std::fs::write(
            dir.join("CACHEDIR.TAG"),
            "Signature: 8a477f597d28d172789f06886806bc55\n",
        )
        .unwrap();
        std::fs::write(dir.join("release").join("warpspec-host"), vec![0u8; bytes]).unwrap();
        age(&dir, ago);
        dir
    }

    fn trim(root: &Path, cap: u64, protected: &[&Path]) -> Evicted {
        let protected: BTreeSet<PathBuf> = protected.iter().map(|p| p.to_path_buf()).collect();
        trim_at(root, cap, &protected, &VERSIONS)
    }

    const MIN: Duration = Duration::from_secs(60);

    /// The build directory a session compiled in is larger than the cap by itself, as a real
    /// one is under the default cap, and still leaves the runners that fit the cap in place
    #[test]
    fn a_protected_build_directory_over_the_cap_crowds_out_no_runner() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path();
        let a = model(root, 'a', 300, 3 * MIN);
        let b = model(root, 'b', 300, MIN);
        let build = target(root, HASH, 5000, MIN);

        let out = trim(root, 1000, &[&b, &build]);
        assert_eq!(out, Evicted::default());
        assert!(a.is_dir() && b.is_dir() && build.is_dir());
    }

    /// A build directory no session in hand uses that alone exceeds the cap goes first, even
    /// when it is the most recently used entry, sparing the older runners that fit
    #[test]
    fn an_unprotected_build_directory_over_the_cap_goes_before_runners_that_fit() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path();
        let a = model(root, 'a', 300, 3 * MIN);
        let b = model(root, 'b', 300, 2 * MIN);
        let c = model(root, 'c', 300, Duration::ZERO);
        let build = target(root, HASH, 5000, Duration::ZERO);

        // each runner and its stamp come to under 400 bytes
        let out = trim(root, 1200, &[&c]);
        assert_eq!((out.stale, out.lru), (0, 1), "{out:?}");
        assert!(!build.exists());
        assert!(a.is_dir() && b.is_dir() && c.is_dir());

        // past the oversize entries, the least recently used go until the rest fit
        let out = trim(root, 800, &[&c]);
        assert_eq!((out.stale, out.lru), (0, 1), "{out:?}");
        assert!(!a.exists() && b.is_dir() && c.is_dir());
    }

    /// Other runtimes' build directories go whatever the cap, and the session's own stays
    #[test]
    fn stale_build_directories_go_whatever_the_cap() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path();
        let stale = target(root, OTHER_HASH, 400, Duration::ZERO);
        let stale_too = target(root, "00000000000000aa", 400, Duration::ZERO);
        let build = target(root, HASH, 5000, MIN);
        let a = model(root, 'a', 300, MIN);

        let out = trim(root, u64::MAX, &[&build]);
        assert_eq!((out.stale, out.lru), (2, 0), "{out:?}");
        assert!(!stale.exists() && !stale_too.exists());
        assert!(build.is_dir() && a.is_dir());
    }

    /// A cap of 0 keeps only what the session used, its build directory included
    #[test]
    fn a_zero_cap_removes_every_unprotected_entry() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path();
        let a = model(root, 'a', 300, MIN);
        let b = model(root, 'b', 300, MIN);
        let build = target(root, HASH, 5000, MIN);

        let out = trim(root, 0, &[&b, &build]);
        assert_eq!((out.stale, out.lru), (0, 1), "{out:?}");
        assert!(!a.exists() && b.is_dir() && build.is_dir());

        let out = trim(root, 0, &[]);
        assert_eq!((out.stale, out.lru), (0, 2), "{out:?}");
        assert!(!b.exists() && !build.exists());
    }
}
