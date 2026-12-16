//! The on-disk cache. Everything a check keeps lives in the lock-coordinated layout `v1/`
//! ([`LAYOUT_DIR`]) under the cache directory, except the downloaded NVRTC, `nvrtc/`, which sits
//! beside it. In the layout, `runtime/<hash>/` holds the embedded host sources, written when a runner
//! is first built with rustc, `bundled/<hash>/` the generator's bundled modules, `models/<key>/`
//! one generated model and its compiled runner, `inputs/<key>.json` what the generator wrote
//! for one set of inputs and whether tier 0 disputed it, `digests/` the SHA-256 of the generator executable the input keys
//! cover, and `targets/<hash>/` the cargo build directory every runner built from runtime
//! `<hash>` shares, where the host library compiles once and a new model recompiles only the
//! runner binary. `code/` holds the native code Cranelift compiled for each model
//! (`zero_rustc::code_cache`), `ptx/` and `cuda/` compiled GPU kernels, `target-oxide/`
//! cuda-oxide's build directory, `nvrtc/` the NVRTC `--install-nvrtc` downloads,
//! `spill/` a search's spilled states and `tmp/` scratch space.
//!
//! Every process that opens the layout holds its `cache.lock` shared, so `cache.lock` held
//! exclusively proves that no process is using anything in it. Releases before the layout
//! (0.2 and earlier) wrote the same areas directly under the cache directory, take no
//! `cache.lock`, and read a warm tree without a lock or a timestamp update, so nothing can
//! prove one of them is not reading an entry there. Those legacy entries are never trimmed
//! or pruned. A check that wrote to the cache sweeps them after its trim
//! ([`crate::cache_cmd::sweep_legacy`]): it removes only an entry unchanged for
//! [`LEGACY_GRACE`], and only while it holds every lock such a release builds or installs under
//! ([`legacy_maintenance`]); `warpspec cache clean` removes them at once, when asked. No release
//! before the layout opens anything under `v1/`, so a trim there never races one of them
//!
//! All managed cache areas of the layout (`models/`, `inputs/`, `code/`, `targets/`,
//! `target-oxide/`, `target/`, `runtime/`, `bundled/`, `ptx/`, `cuda/`, `digests/`) are kept
//! within a unified budget (`DEFAULT_MAX` = 128 MiB, configurable via `WARPSPEC_CACHE_MAX` or
//! `--cache-max`). A session that wrote to them trims them when it ends, only while no other
//! process holds the layout's `cache.lock` ([`Cache`], [`evict`]). Downloaded `nvrtc/`, lock
//! files, scratch and spill directories, entries the session used, legacy entries and foreign
//! files are never evicted, and a build directory the session compiled in does not count toward
//! its cap. Every writer replaces only a file in the format warpspec writes there
//! ([`FileFormat`]), the rule maintenance keeps foreign files by

pub mod evict;

use std::collections::BTreeSet;
use std::fs::File;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};

use color_eyre::eyre::{Result, WrapErr, eyre};
use sha2::{Digest, Sha256};
use warpspec_cachefile::{CacheDir, ExistingLock, Replace};

use warpspec_trace::gen_meta::RunnerFeatures;

use crate::generator::Generated;
use crate::zero_rustc::code_cache::{self, CodeCache, CodeEntry};

/// How long nothing under a legacy entry (one a release before the layout wrote) must have
/// changed before the end of a check removes it. Those releases read a warm tree without a lock
/// or a timestamp update, so only a week without a write suggests none of them still uses it;
/// `cache clean --legacy` ignores it
pub const LEGACY_GRACE: Duration = Duration::from_secs(7 * 86_400);

/// Environment variable configuring the total managed cache cap (bytes with optional K, M, G, T
/// suffix, `0`, or `unlimited`)
pub const ENV_MAX: &str = "WARPSPEC_CACHE_MAX";

/// Default total managed cache cap: 128 MiB
pub const DEFAULT_MAX: u64 = 128 << 20;

/// How old a `.partial-<pid>` file in `code/` must be before a write tidying `code/` to
/// `WARPSPEC_CODE_CACHE_MAX` treats it as abandoned, since that write holds the layout only
/// shared. A trim or `cache prune` holds it exclusively, so every partial file it finds is dead
pub const PARTIAL_AGE: Duration = Duration::from_secs(3600);

/// Configured size cap for a cache area or the whole managed cache
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheLimit {
    /// Keep managed entries at or below this many bytes (`0` evicts everything except protected
    /// and active entries; for `WARPSPEC_CODE_CACHE_MAX`, `0` disables `code/`)
    Bytes(u64),
    /// Do not auto-evict by total size (`unlimited`)
    Unlimited,
}

impl CacheLimit {
    /// The default unified cap: 128 MiB
    pub const DEFAULT: Self = Self::Bytes(DEFAULT_MAX);
}

/// Parsed cache size policy for a session, resolved once at the CLI boundary
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachePolicy {
    /// Unified cap across all managed areas (`--cache-max` / `WARPSPEC_CACHE_MAX`)
    pub total: CacheLimit,
    /// Optional separate budget for `code/` (`WARPSPEC_CODE_CACHE_MAX`); `None` when unset
    pub code: Option<CacheLimit>,
}

impl CachePolicy {
    #[cfg(test)]
    pub const fn default_policy() -> Self {
        Self {
            total: CacheLimit::DEFAULT,
            code: None,
        }
    }

    /// Resolves the policy from an optional CLI `--cache-max` flag and the environment
    pub fn resolve(total_flag: Option<CacheLimit>) -> std::result::Result<Self, String> {
        Ok(Self {
            total: Self::resolve_total(total_flag)?,
            code: Self::resolve_code()?,
        })
    }

    /// Resolves the unified cap from an optional CLI flag, else `WARPSPEC_CACHE_MAX`, else
    /// [`CacheLimit::DEFAULT`]
    pub fn resolve_total(
        total_flag: Option<CacheLimit>,
    ) -> std::result::Result<CacheLimit, String> {
        if let Some(limit) = total_flag {
            return Ok(limit);
        }
        match read_env_limit(ENV_MAX)? {
            Some(limit) => Ok(limit),
            None => Ok(CacheLimit::DEFAULT),
        }
    }

    /// Resolves the optional `WARPSPEC_CODE_CACHE_MAX` sub-budget
    pub fn resolve_code() -> std::result::Result<Option<CacheLimit>, String> {
        read_env_limit(code_cache::ENV_MAX)
    }

    /// Effective byte budget for `code/` when bounded, `None` when unlimited
    pub fn effective_code_bytes(self) -> Option<u64> {
        match (self.total, self.code) {
            (_, Some(CacheLimit::Bytes(0))) => Some(0),
            (CacheLimit::Bytes(t), Some(CacheLimit::Bytes(c))) => Some(t.min(c)),
            (CacheLimit::Bytes(t), None | Some(CacheLimit::Unlimited)) => Some(t),
            (CacheLimit::Unlimited, Some(CacheLimit::Bytes(c))) => Some(c),
            (CacheLimit::Unlimited, None | Some(CacheLimit::Unlimited)) => None,
        }
    }
}

fn read_env_limit(name: &str) -> std::result::Result<Option<CacheLimit>, String> {
    let Some(raw) = std::env::var_os(name) else {
        return Ok(None);
    };
    let text = raw
        .to_str()
        .ok_or_else(|| format!("{name} is not valid UTF-8"))?;
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    parse_limit(trimmed)
        .map(Some)
        .map_err(|e| format!("{name}={text}: {e}"))
}

/// Parses a byte count such as `500000000`, `128M`, `2G` or `1TiB` (powers of 1024, with
/// optional `iB` or `B` suffix and optional `_` digit separators)
pub fn parse_bytes(s: &str) -> std::result::Result<u64, String> {
    let t = s.trim();
    let digits = t
        .find(|c: char| !c.is_ascii_digit() && c != '_')
        .unwrap_or(t.len());
    let (num, unit) = t.split_at(digits);
    let clean = num.replace('_', "");
    let n: u64 = clean
        .parse()
        .map_err(|_| format!("{s:?} is not a byte count such as 128M, 2G or 500000000"))?;
    let shift = match unit.trim().to_ascii_uppercase().as_str() {
        "" | "B" => 0,
        "K" | "KB" | "KIB" => 10,
        "M" | "MB" | "MIB" => 20,
        "G" | "GB" | "GIB" => 30,
        "T" | "TB" | "TIB" => 40,
        _ => return Err(format!("{s:?} has an unknown unit; use K, M, G or T")),
    };
    n.checked_mul(1u64 << shift)
        .ok_or_else(|| format!("{s:?} is too large"))
}

/// Parses a cache size limit: a byte count ([`parse_bytes`]) or `unlimited`
pub fn parse_limit(s: &str) -> std::result::Result<CacheLimit, String> {
    let t = s.trim();
    if t.eq_ignore_ascii_case("unlimited") {
        return Ok(CacheLimit::Unlimited);
    }
    parse_bytes(t)
        .map(CacheLimit::Bytes)
        .map_err(|_| format!("{s:?} is not a byte count (such as 128M, 2G, 0) or `unlimited`"))
}

/// Whether a session keeps what it builds in the managed cache areas
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheUse {
    /// Reuses and stores models, records and compiled code, and trims the cache to its cap when
    /// the session ends after writing to it
    Reuse,
    /// `--no-cache`: builds the model in scratch space; shared dependencies it installs (the
    /// bundled modules, runtime sources and runner build directory) stay cached, and the session
    /// never evicts anything
    Bypass,
}

/// What the end of a session does to the cache: trim the layout to its cap and sweep expired
/// legacy entries ([`crate::cache_cmd::sweep_legacy`])
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Upkeep {
    /// Never trims or sweeps: a bypass session, or a cache this process does not hold
    Never,
    /// Does nothing, as the session has written nothing yet
    Clean,
    /// Wrote to a managed area, so trims to the cap (unless it is unlimited) and sweeps expired
    /// legacy entries when the session ends
    Pending,
}

/// The cache directory, its lock-coordinated layout and the session one process holds on it
///
/// Every process that opens the layout holds its `cache.lock` shared, and none of them takes
/// a finer lock that would tell a reader apart, so the only proof that no other process is
/// reading an entry is `cache.lock` held exclusively. Eviction therefore runs at the end of a
/// session that wrote to the cache, once all its clones are dropped: it trades its shared hold
/// for an exclusive one without waiting, and trims only when it gets it
#[derive(Clone, Debug)]
pub struct Cache {
    /// The cache directory, `--cache-dir` or its default, which holds `nvrtc/` and the layout
    pub base: PathBuf,
    /// The layout, `<base>/v1`, which holds every managed area, scratch and spill
    pub root: PathBuf,
    session: Arc<Session>,
}

#[derive(Debug)]
struct Session {
    /// The cache directory, where releases before the layout wrote
    base: PathBuf,
    root: PathBuf,
    policy: CachePolicy,
    /// The shared hold on `cache.lock`, None for a cache built for a test
    in_use: Option<File>,
    /// Canonical entry roots this session read or wrote, which its own trim keeps
    active: Mutex<BTreeSet<PathBuf>>,
    upkeep: Mutex<Upkeep>,
}

impl Drop for Session {
    fn drop(&mut self) {
        let upkeep = *self.upkeep.get_mut().unwrap_or_else(|p| p.into_inner());
        let (Upkeep::Pending, Some(lock)) = (upkeep, &self.in_use) else {
            return;
        };
        // a shared hold cannot become exclusive in place, so it is released first; any process
        // that takes the layout in between, a check or `cache clean`, makes the exclusive try
        // fail and the trim is left to a later session. No release without `cache.lock` opens
        // the layout, so the exclusive hold covers every process that could read an entry
        if lock.unlock().is_err() || lock.try_lock().is_err() {
            return;
        }
        if let CacheLimit::Bytes(cap) = self.policy.total {
            let active = std::mem::take(self.active.get_mut().unwrap_or_else(|p| p.into_inner()));
            evict::trim(&self.root, cap, &active);
        }
        // the legacy sweep runs only after a trim pass, so no more often than one, but under
        // its own locks, so checks starting now need not wait for it
        let _ = lock.unlock();
        let _ = crate::cache_cmd::sweep_legacy(&self.base, SystemTime::now(), LEGACY_GRACE);
    }
}

/// A cache file a lookup read without side effects, refreshed in the least recently used order
/// and protected only once the run that read it is selected ([`Cache::adopt`])
#[derive(Debug)]
pub struct CacheHit {
    path: PathBuf,
    file: File,
}

/// A generator digest known before the generator runs, and the memo it was read from
#[derive(Debug)]
pub struct KnownDigest {
    pub digest: String,
    /// The `digests/` memo, None where the platform hashes the executable instead (`MEMO`)
    pub memo: Option<CacheHit>,
}

impl Cache {
    /// The layout under `--cache-dir`, else `$WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec` or
    /// the platform's default (`default_root`), created when missing, with cache policy from the
    /// environment
    pub fn locate(flag: Option<&Path>) -> Result<Self> {
        Self::locate_with(flag, None, CacheUse::Reuse)
    }

    /// Like [`Self::locate`], applying an optional `--cache-max` override and `use_`
    pub fn locate_with(
        flag: Option<&Path>,
        max: Option<CacheLimit>,
        use_: CacheUse,
    ) -> Result<Self> {
        let policy = CachePolicy::resolve(max).map_err(|e| eyre!("{e}"))?;
        let base = Self::resolve(flag)?;
        // a symlink or file standing in for the layout is foreign, never followed
        warpspec_cachefile::ensure_real_dir_under(&base, Path::new(LAYOUT_DIR)).wrap_err_with(
            || format!("create cache directory {}", base.join(LAYOUT_DIR).display()),
        )?;
        let root = base.join(LAYOUT_DIR);
        let lock = warpspec_cachefile::open_or_create_lock_under(
            &base,
            &Path::new(LAYOUT_DIR).join(IN_USE_LOCK),
        )
        .wrap_err_with(|| format!("open {}", root.join(IN_USE_LOCK).display()))?;
        lock.lock_shared()
            .wrap_err_with(|| format!("lock {}", root.join(IN_USE_LOCK).display()))?;
        let upkeep = match use_ {
            CacheUse::Bypass => Upkeep::Never,
            CacheUse::Reuse => Upkeep::Clean,
        };
        Ok(Self::with_session(base, root, policy, Some(lock), upkeep))
    }

    fn with_session(
        base: PathBuf,
        root: PathBuf,
        policy: CachePolicy,
        in_use: Option<File>,
        upkeep: Upkeep,
    ) -> Self {
        Self {
            session: Arc::new(Session {
                base: base.clone(),
                root: root.clone(),
                policy,
                in_use,
                active: Mutex::new(BTreeSet::new()),
                upkeep: Mutex::new(upkeep),
            }),
            base,
            root,
        }
    }

    /// A cache whose layout is `root` itself, holding no lock and never trimming
    #[cfg(test)]
    pub fn for_test(root: PathBuf) -> Self {
        Self::with_session(
            root.clone(),
            root,
            CachePolicy::default_policy(),
            None,
            Upkeep::Never,
        )
    }

    /// The cache's size policy
    pub fn policy(&self) -> CachePolicy {
        self.session.policy
    }

    /// Marks the cache entry containing `path` as used by this session, so its own trim keeps it
    pub fn protect(&self, path: &Path) {
        if let Some(root) = entry_root(&self.root, path) {
            self.session
                .active
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .insert(root);
        }
    }

    /// Records that this session wrote to a managed area, so it trims the cache to its cap and
    /// sweeps expired legacy entries when it ends; a no-op for a bypass session
    pub fn note_write(&self) {
        let mut upkeep = self
            .session
            .upkeep
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        if *upkeep == Upkeep::Clean {
            *upkeep = Upkeep::Pending;
        }
    }

    /// Refreshes and protects a file a side-effect-free lookup read, now that the run that read
    /// it is the one the check uses
    pub fn adopt(&self, hit: &CacheHit) {
        warpspec_cachefile::touch_if_stale(&hit.file);
        self.protect(&hit.path);
    }

    /// The Cranelift code cache of this session
    pub fn code_cache(&self) -> CodeCache {
        CodeCache::of_session(self.clone())
    }

    /// The absolute cache directory `locate` uses, the layout's parent, without creating it,
    /// for the commands that only inspect or empty the cache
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

    /// Root-anchored directory handle for `models/<key>/`, for safe reads and writes
    pub fn model_cache_dir(&self, key: &str) -> CacheDir {
        CacheDir::under(&self.root, Path::new(MODELS).join(key))
    }

    /// Root-anchored directory handle for `models/<key>/zero/<lowered[..20]>/`
    pub fn model_zero_cache_dir(&self, key: &str, lowered: &str) -> CacheDir {
        CacheDir::under(
            &self.root,
            Path::new(MODELS)
                .join(key)
                .join("zero")
                .join(lowered_dir_key(lowered)),
        )
    }

    /// Root-anchored directory handle for `path` when it sits beneath this cache's layout root,
    /// else anchored at `path` itself
    pub fn dir_for(&self, path: &Path) -> CacheDir {
        match path.strip_prefix(&self.root) {
            Ok(rel) if !rel.as_os_str().is_empty() => CacheDir::under(&self.root, rel),
            _ => CacheDir::root(path),
        }
    }

    /// Root-anchored directory handle for `ptx/` (kernels warpspec-ptx wrote)
    pub fn ptx_cache_dir(&self) -> CacheDir {
        CacheDir::under(&self.root, PTX)
    }

    /// Root-anchored directory handle for `cuda/` (kernels NVRTC compiled)
    pub fn cuda_cache_dir(&self) -> CacheDir {
        CacheDir::under(&self.root, CUDA)
    }

    /// Where a search spills states it cannot hold in memory
    pub fn spill_dir(&self) -> PathBuf {
        self.root.join(SPILL)
    }

    /// Where a search may spill states under the layout, or `None` when `v1/` or `v1/spill` is a
    /// symlink or non-directory (foreign, never followed)
    pub fn verified_spill_dir(&self) -> Option<PathBuf> {
        let check = if self.root != self.base {
            warpspec_cachefile::verify_real_dir_under(
                &self.base,
                &Path::new(LAYOUT_DIR).join(SPILL),
            )
        } else {
            warpspec_cachefile::verify_real_dir_under(&self.root, Path::new(SPILL))
        };
        match check {
            Ok(()) => Some(self.spill_dir()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                // `spill/` is absent, which is fine as long as the layout itself is still a real
                // directory (not replaced by a symlink)
                if self.root != self.base
                    && warpspec_cachefile::verify_real_dir_under(&self.base, Path::new(LAYOUT_DIR))
                        .is_err()
                {
                    return None;
                }
                Some(self.spill_dir())
            }
            Err(_) => None,
        }
    }

    /// cuda-oxide's cargo target directory for `arch`
    pub fn oxide_target_dir(&self, arch: &str) -> PathBuf {
        self.root.join(OXIDE_TARGETS).join(arch)
    }

    /// The generation recorded for the generator inputs `key` (`generator::input_key`), read
    /// without side effects: [`Self::adopt`] refreshes the record once the run is selected.
    /// Uses [`parse_inputs_record`], the single parser [`FileFormat::Inputs`] also checks, so a
    /// foreign JSON file at that path is neither treated as a hit nor replaced
    pub fn recorded(&self, key: &str) -> Option<(Generated, CacheHit)> {
        let (record, hit) = self.inputs_record(key)?;
        Some((record.generated, hit))
    }

    /// The record of the generator inputs `key`, read without side effects
    fn inputs_record(&self, key: &str) -> Option<(InputsRecord, CacheHit)> {
        let rel = Path::new(INPUTS).join(format!("{key}.json"));
        let mut file = warpspec_cachefile::open_regular_under(&self.root, &rel).ok()?;
        let text = read_small(&mut file, MAX_INPUTS_BYTES)?;
        let parsed = parse_inputs_record(&text)?;
        Some((
            parsed,
            CacheHit {
                path: self.root.join(rel),
                file,
            },
        ))
    }

    /// Whether [`Self::dispute`] marked the record of the generator inputs `key`
    pub fn disputed(&self, key: &str) -> bool {
        self.inputs_record(key).is_some_and(|(r, _)| r.disputed)
    }

    /// Marks the record of the generator inputs `key` disputed: a cold check's compiled
    /// verdict on them disagreed with tier 0, so a later default check runs tier 0 again rather
    /// than trust the compiled model as warm. The mark lives in the record, so evicting one
    /// evicts the other, and [`Self::record`] keeps it
    pub fn dispute(&self, key: &str) -> Result<()> {
        match self.inputs_record(key) {
            Some((r, _)) if !r.disputed => self.write_inputs(key, &r.generated, true),
            // with no record a later check is cold, and runs tier 0 again anyway
            _ => Ok(()),
        }
    }

    /// Records `generated` as what the generator wrote for the inputs `key` inside a versioned
    /// warpspec envelope (`warpspec-inputs-v1`), keeping a foreign file at that name
    /// ([`FileFormat::Inputs`]) and failing instead. A dispute already recorded for `key` is
    /// kept, as a run on an explicit backend settles nothing tier 0 disputed
    pub fn record(&self, key: &str, generated: &Generated) -> Result<()> {
        let disputed = self.disputed(key);
        self.write_inputs(key, generated, disputed)
    }

    fn write_inputs(&self, key: &str, generated: &Generated, disputed: bool) -> Result<()> {
        let name = format!("{key}.json");
        let rel = Path::new(INPUTS).join(&name);
        let path = self.root.join(&rel);
        let owns = FileFormat::Inputs.replace(&name);
        let bytes = encode_inputs_record(generated, disputed)?;
        warpspec_cachefile::write_atomic_under(&self.root, &rel, &bytes, Replace::Owned(&owns))
            .wrap_err_with(|| format!("write {}", path.display()))?;
        self.protect(&path);
        self.note_write();
        Ok(())
    }

    /// Lowercase hex SHA-256 of the executable at `path` before the program runs, without side
    /// effects: remembered by an earlier digest of the file as it is now, which takes no reading
    /// of the file, or, where this platform remembers none (`MEMO`), hashed now, so a lookup
    /// keyed on it still finds what earlier checks recorded. [`Self::adopt`] refreshes the memo
    pub fn known_exe_digest(&self, path: &Path) -> Option<KnownDigest> {
        self.known_digest(path, MEMO)
    }

    fn known_digest(&self, path: &Path, memo: bool) -> Option<KnownDigest> {
        if !memo {
            return self.compute_digest(path, false).map(|d| KnownDigest {
                digest: d.digest,
                memo: None,
            });
        }
        let id = file_identity(path)?;
        let base = &id[..32];
        let rel = Path::new(DIGESTS).join(base);
        let mut file = warpspec_cachefile::open_regular_under(&self.root, &rel).ok()?;
        let bytes = read_small(&mut file, MAX_DIGEST_BYTES)?;
        let text = std::str::from_utf8(&bytes).ok()?;
        let rec = parse_digest_record(base, text)?;
        (rec.id == id).then(|| KnownDigest {
            digest: rec.digest,
            memo: Some(CacheHit {
                path: self.root.join(rel),
                file,
            }),
        })
    }

    /// Computes the executable's digest without writing to `digests/`, so a speculative run can
    /// return it in memory and publish only if selected
    pub fn compute_exe_digest(&self, path: &Path) -> Option<ComputedDigest> {
        self.compute_digest(path, MEMO)
    }

    fn compute_digest(&self, path: &Path, memo: bool) -> Option<ComputedDigest> {
        let id = memo.then(|| file_identity(path)).flatten();
        let bytes = std::fs::read(path).ok()?;
        if bytes.starts_with(b"#!") {
            return None;
        }
        let digest = hash_bytes(&bytes);
        // the file may have changed while it was read, so the memo is kept only when its
        // identity is still the one read before
        let memo_id = id.filter(|id| file_identity(path).as_deref() == Some(id.as_str()));
        Some(ComputedDigest { digest, memo_id })
    }

    /// Writes a previously computed digest memo to `digests/` with [`DIGEST_HEADER`], returning
    /// true when a file was written; a foreign file at that name ([`FileFormat::Digest`]) is
    /// kept and nothing written
    pub fn publish_exe_digest(&self, computed: &ComputedDigest) -> bool {
        let Some(id) = &computed.memo_id else {
            return false;
        };
        let base = &id[..32];
        let rel = Path::new(DIGESTS).join(base);
        let memo_path = self.root.join(&rel);
        let owns = FileFormat::Digest.replace(base);
        let body = format!("{DIGEST_HEADER}{id}\n{}\n", computed.digest);
        if warpspec_cachefile::write_atomic_under(
            &self.root,
            &rel,
            body.as_bytes(),
            Replace::Owned(&owns),
        )
        .is_ok()
        {
            self.protect(&memo_path);
            self.note_write();
            true
        } else {
            false
        }
    }

    /// Lowercase hex SHA-256 of the executable at `path`, or `None` when it cannot be read or
    /// is a script (`#!`), whose bytes say nothing about the program it runs. Hashing a
    /// generator of several megabytes took longer than the rest of a warm check, so the digest
    /// is remembered under `digests/` by the file's identity (`file_identity`), which any write
    /// to the file changes
    #[cfg(test)]
    pub fn exe_digest(&self, path: &Path) -> Option<String> {
        self.digest(path, MEMO)
    }

    #[cfg(test)]
    fn digest(&self, path: &Path, memo: bool) -> Option<String> {
        if memo && let Some(known) = self.known_digest(path, true) {
            if let Some(hit) = &known.memo {
                self.adopt(hit);
            }
            return Some(known.digest);
        }
        let computed = self.compute_digest(path, memo)?;
        self.publish_exe_digest(&computed);
        Some(computed.digest)
    }

    /// The cargo target directory the runners built from runtime `hash` share. Another
    /// warpspec's runtime gets its own, so it never builds over this one's host library
    #[cfg(test)]
    pub fn target_dir(&self, hash: &str) -> PathBuf {
        self.root.join(TARGETS).join(hash)
    }

    /// Creates or verifies warpspec's own cargo target directory `targets/<hash>/`, stamping it
    /// with [`TARGET_MARKER`] when newly created and refusing any pre-existing directory that
    /// lacks a matching marker (so foreign directories are never claimed or overwritten)
    pub fn prepare_host_target_dir(&self, hash: &str) -> Result<PathBuf> {
        self.prepare_target_dir(TARGETS, hash, "host")
    }

    /// Creates or verifies warpspec's own cuda-oxide target directory `target-oxide/<arch>/`,
    /// stamping it with [`TARGET_MARKER`] when newly created and refusing any pre-existing
    /// directory that lacks a matching marker
    pub fn prepare_oxide_target_dir(&self, arch: &str) -> Result<PathBuf> {
        self.prepare_target_dir(OXIDE_TARGETS, arch, "oxide")
    }

    fn prepare_target_dir(&self, top: &str, key: &str, kind: &str) -> Result<PathBuf> {
        let rel = Path::new(top).join(key);
        let path = self.root.join(&rel);
        let created = warpspec_cachefile::create_real_dir_under(&self.root, &rel)
            .wrap_err_with(|| format!("create build directory {}", path.display()))?;
        if created {
            let marker = target_marker_text(kind, key);
            // this call created the directory, so nothing else can stand at its stamp
            warpspec_cachefile::write_atomic_under(
                &self.root,
                &rel.join(TARGET_MARKER),
                marker.as_bytes(),
                Replace::Any,
            )
            .wrap_err_with(|| format!("mark build directory {}", path.display()))?;
        } else if !has_target_marker(&path, kind, key) {
            return Err(eyre!(
                "refusing to build into foreign directory {}: missing warpspec target marker ({TARGET_MARKER})",
                path.display()
            ));
        } else {
            let owned = match kind {
                "host" => is_cargo_host_target(&path, Some(key)),
                "oxide" => is_oxide_target(&path, Some(key)),
                _ => false,
            };
            if !owned {
                return Err(eyre!(
                    "refusing to build into contaminated or symlinked build directory {}: contains unexpected or symlinked entries; move the directory aside to let warpspec rebuild it",
                    path.display()
                ));
            }
        }
        Ok(path)
    }

    /// A fresh directory under `tmp/` for one invocation's scratch files, stamped with
    /// [`SCRATCH_MARKER`] so `cache clean` can tell it from a directory a user made there, and
    /// removed when the returned guard drops. Something that renames scratch work into place
    /// renames a subdirectory of it, never the stamped directory itself. Always creates a brand
    /// new directory and never adopts an existing one
    pub fn scratch(&self, tag: &str) -> Result<Scratch> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        for _ in 0..64 {
            let nanos = SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let name = format!(
                "{tag}-{}-{nanos}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            );
            let rel = Path::new(TMP).join(&name);
            let dir = self.root.join(&rel);
            let created = warpspec_cachefile::create_real_dir_under(&self.root, &rel)
                .wrap_err_with(|| format!("create {}", dir.display()))?;
            if !created {
                continue;
            }
            let scratch = Scratch(dir);
            // this call created the directory, so nothing else can stand at its stamp
            warpspec_cachefile::write_atomic_under(
                &self.root,
                &rel.join(SCRATCH_MARKER),
                scratch_marker_text(&name).as_bytes(),
                Replace::Any,
            )
            .wrap_err_with(|| format!("stamp {}", scratch.path().display()))?;
            return Ok(scratch);
        }
        Err(eyre!(
            "create scratch directory under {}: too many collisions",
            self.root.join(TMP).display()
        ))
    }

    /// Ensures the model directory `dir` (`models/<key>/`, anchored under this cache's layout)
    /// exists as a warpspec-owned directory carrying [`MODEL_MARKER`] for `key`.
    ///
    /// Never adopts or writes [`MODEL_MARKER`] into a pre-existing directory that lacks it, and
    /// refuses any symlink or non-directory at `models/` or `models/<key>`. A missing directory
    /// is staged under `tmp/` with its stamp already written and renamed into place atomically,
    /// so an unstamped `models/<key>/` never appears on disk. A directory is read for its stamp
    /// only after it is seen to exist: a concurrent check creating the same key can rename its
    /// stamped directory into place between any two reads here, and a stamp read before that
    /// would take its directory for a foreign one
    pub fn prepare_model_dir(&self, dir: &CacheDir) -> std::io::Result<()> {
        let key = dir
            .rel()
            .file_name()
            .and_then(|k| k.to_str())
            .filter(|k| is_model_key(k))
            .ok_or_else(|| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("{} is not a model directory", dir.path().display()),
                )
            })?;
        if dir.cache_root() != self.root || dir.rel() != Path::new(MODELS).join(key) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("{} is not under this cache's models/", dir.path().display()),
            ));
        }
        let text = model_marker_text(key);
        // the warm path: a stamped directory, read once
        if has_marker_in(dir, MODEL_MARKER, &text) {
            return Ok(());
        }
        warpspec_cachefile::ensure_real_dir_under(&self.root, Path::new(MODELS))?;
        let target = dir.path();
        let foreign = || {
            std::io::Error::new(
                std::io::ErrorKind::AlreadyExists,
                format!(
                    "refusing to use foreign model directory {}: missing warpspec model marker ({MODEL_MARKER})",
                    target.display()
                ),
            )
        };
        match std::fs::symlink_metadata(&target) {
            Ok(meta) if !meta.is_dir() => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!(
                        "refusing to use foreign model path {}: not a real directory",
                        target.display()
                    ),
                ));
            }
            // seen to exist, so a stamp read now is final: warpspec's directories appear only
            // by rename with their stamp inside
            Ok(_) if has_marker_in(dir, MODEL_MARKER, &text) => return Ok(()),
            Ok(_) => return Err(foreign()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        let stage = self
            .scratch("model")
            .map_err(|e| std::io::Error::other(format!("{e:#}")))?;
        let tree = stage.path().join("tree");
        std::fs::create_dir(&tree)?;
        std::fs::write(tree.join(MODEL_MARKER), text.as_bytes())?;
        warpspec_cachefile::verify_real_dir_under(&self.root, Path::new(MODELS))?;
        match std::fs::rename(&tree, &target) {
            Ok(()) => Ok(()),
            // another check renamed its stamped directory in first, or something else stands
            // there; seen to exist first, as above
            Err(err) => match std::fs::symlink_metadata(&target) {
                Ok(meta) if meta.is_dir() && has_marker_in(dir, MODEL_MARKER, &text) => Ok(()),
                Ok(_) => Err(foreign()),
                Err(_) => Err(err),
            },
        }
    }

    /// Holds the lock for runtime `hash` until dropped, serializing writes and stale-tree
    /// replacement for that runtime directory across processes and versions
    pub fn runtime_lock(&self, hash: &str) -> Result<File> {
        let name = runtime_lock_name(hash);
        let path = self.root.join(&name);
        let file = warpspec_cachefile::open_or_create_lock_under(&self.root, Path::new(&name))
            .wrap_err_with(|| format!("open {}", path.display()))?;
        file.lock()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(file)
    }

    /// Holds the build lock until dropped. Runner builds share `targets/<hash>/`, and each copies
    /// the binary cargo writes at one fixed path out of it, so they take turns
    pub fn build_lock(&self, on_wait: impl FnOnce()) -> Result<File> {
        let path = self.root.join(BUILD_LOCK);
        let file = warpspec_cachefile::open_or_create_lock_under(&self.root, Path::new(BUILD_LOCK))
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

/// Normalizes any path inside the cache to its top-level entry root (`<root>/<top>/<child>`)
pub fn entry_root(root: &Path, path: &Path) -> Option<PathBuf> {
    let rel = path.strip_prefix(root).ok()?;
    let mut comps = rel.components();
    let top = comps.next()?;
    let child = comps.next()?;
    match (top, child) {
        (Component::Normal(t), Component::Normal(c)) => Some(root.join(t).join(c)),
        _ => None,
    }
}

/// An executable's SHA-256 digest and its memo identity, computed without writing to the
/// cache so a speculative run can return it in memory and publish only if selected
#[derive(Clone, Debug)]
pub struct ComputedDigest {
    pub digest: String,
    memo_id: Option<String>,
}

pub fn runtime_lock_name(hash: &str) -> String {
    format!("{RUNTIME_LOCK_PREFIX}{hash}{LOCK_SUFFIX}")
}

/// Ownership marker file warpspec writes inside `v1/targets/<hash>/` and
/// `v1/target-oxide/<arch>/` when it creates a build directory
pub const TARGET_MARKER: &str = ".warpspec-target";

/// Exact contents of [`TARGET_MARKER`] for a build directory of `kind` (`host` or `oxide`)
/// and `key` (`<hash>` or `<arch>`)
pub fn target_marker_text(kind: &str, key: &str) -> String {
    format!("warpspec-{kind}-target\n{key}\n")
}

/// Ownership stamp warpspec writes inside `v1/models/<key>/` before anything else goes there, so
/// a directory a user made under `models/`, whatever it holds, is never counted or deleted
pub const MODEL_MARKER: &str = ".warpspec-model";

/// What a write into a `models/<key>/` directory replaces: any regular file, since the
/// directory's [`MODEL_MARKER`] proves warpspec owns every file of the names it writes there
pub const MODEL_FILE: Replace<'static> = Replace::Any;

/// Exact contents of [`MODEL_MARKER`] in `models/<key>/`
pub fn model_marker_text(key: &str) -> String {
    format!("warpspec-model\n{key}\n")
}

/// Ownership stamp [`Cache::scratch`] writes inside each `v1/tmp/<name>/` it makes
pub const SCRATCH_MARKER: &str = ".warpspec-scratch";

/// Exact contents of [`SCRATCH_MARKER`] in `tmp/<name>/`
pub fn scratch_marker_text(name: &str) -> String {
    format!("warpspec-scratch\n{name}\n")
}

/// Whether the root-anchored model directory `dir` (`models/<key>/`) carries warpspec's
/// [`MODEL_MARKER`] for `key`
pub fn has_model_marker(dir: &CacheDir, key: &str) -> bool {
    is_model_key(key) && has_marker_in(dir, MODEL_MARKER, &model_marker_text(key))
}

pub const MODELS: &str = "models";
pub const CODE: &str = "code";
pub const INPUTS: &str = "inputs";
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
/// The lock-coordinated layout under the cache directory. Releases before it wrote the same
/// areas directly under the cache directory and take no `cache.lock`, so they never open it
pub const LAYOUT_DIR: &str = "v1";
/// Every process that opens the layout holds this shared, and `warpspec cache clean`, `prune`
/// and the trim at the end of a session hold it exclusively, so they never delete what a
/// running check is using. Unreleased builds before the layout held one directly under the
/// cache directory, which `cache clean` takes too before it removes legacy entries
pub const IN_USE_LOCK: &str = "cache.lock";
/// The lock `nvrtc_install::lock` takes, inside `nvrtc/`
pub const NVRTC_INSTALL_LOCK: &str = "install.lock";
const RUNTIME_LOCK_PREFIX: &str = "runtime-";
/// The runtime locks, `runtime-<hash>.lock`, as reports name them together
pub const RUNTIME_LOCKS: &str = "runtime-*.lock";
pub(crate) const LOCK_SUFFIX: &str = ".lock";

/// Top-level directories owned by managed (auto-evicted) cache areas
pub const MANAGED_TOP_DIRS: &[&str] = &[
    MODELS,
    INPUTS,
    CODE,
    TARGETS,
    OXIDE_TARGETS,
    LEGACY_TARGET,
    RUNTIME,
    BUNDLED,
    PTX,
    CUDA,
    DIGESTS,
];

/// Every top-level directory the cache writes, by the area it belongs to
const AREA_DIRS: &[(&str, Area)] = &[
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
    (DIGESTS, Area::Digests),
    (NVRTC, Area::Nvrtc),
    (TMP, Area::Scratch),
    (SPILL, Area::Scratch),
];

/// What an entry of the cache holds
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Area {
    /// Generated models with their compiled runners, Metal archives and lowerings, and the
    /// generator records that point at them
    Models,
    /// Native code Cranelift compiled for models, `.wscode` files
    Code,
    /// Cargo build directories for rustc-built runners and cuda-oxide kernels
    Build,
    /// The embedded host sources and the generator's bundled modules
    Runtime,
    /// GPU kernels compiled as PTX or with NVRTC
    Kernels,
    /// Remembered SHA-256 digests of generator executables
    Digests,
    /// NVRTC downloaded from NVIDIA (never auto-evicted or pruned)
    Nvrtc,
    /// Active per-run scratch space and spilled search states (never auto-evicted or pruned)
    Scratch,
    /// The lock files concurrent processes coordinate through, which nothing deletes
    Locks,
    /// Anything warpspec does not write, which nothing deletes
    Other,
}

impl Area {
    pub const ALL: [Self; 10] = [
        Self::Models,
        Self::Code,
        Self::Build,
        Self::Runtime,
        Self::Kernels,
        Self::Digests,
        Self::Nvrtc,
        Self::Scratch,
        Self::Locks,
        Self::Other,
    ];

    /// Whether this area counts toward the unified cache cap and is subject to the trim after a
    /// check and `warpspec cache prune`
    pub fn is_managed(self) -> bool {
        matches!(
            self,
            Self::Models | Self::Code | Self::Build | Self::Runtime | Self::Kernels | Self::Digests
        )
    }

    /// The area whose top-level directory is `name`, if any
    pub fn of_dir(name: &str) -> Option<Self> {
        AREA_DIRS.iter().find(|(n, _)| *n == name).map(|(_, a)| *a)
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
        AREA_DIRS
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
            Self::Digests => "digests",
            Self::Nvrtc => "nvrtc",
            Self::Scratch => "scratch",
            Self::Locks => "locks",
            Self::Other => "other",
        }
    }
}

/// Non-following file kind of a directory entry, excluding symlinks and special files
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileKind {
    File,
    Dir,
    /// Symlink, FIFO, socket, or device node — never owned or deleted by warpspec
    Special,
}

impl FileKind {
    pub fn of(ft: std::fs::FileType) -> Self {
        if ft.is_symlink() {
            Self::Special
        } else if ft.is_dir() {
            Self::Dir
        } else if ft.is_file() {
            Self::File
        } else {
            Self::Special
        }
    }
}

/// Active version tags for the currently running `warpspec` binary
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ActiveVersions {
    /// Embedded runtime/bundled/target hash (`runtime::hash()`)
    pub runtime_hash: &'static str,
    /// Active Cranelift `.wscode` build tag, `None` when Cranelift has no host target
    pub code_build: Option<&'static str>,
}

impl ActiveVersions {
    pub fn current() -> Self {
        Self {
            runtime_hash: crate::runtime::hash(),
            code_build: code_cache::current_build_tag(),
        }
    }
}

/// How auto-eviction and `warpspec cache prune` treat a managed entry of the layout, which they
/// see only while holding its `cache.lock` exclusively, when no process is writing or reading
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retention {
    /// Never evicted or pruned: a `code/` file of no build this binary can name
    NeverEvict,
    /// Belongs to another binary or ABI version, or is a partial file a dead writer left;
    /// evicted first
    StaleVersion,
    /// Active version's shared `runtime/<hash>/` or `bundled/<hash>/`; counted in managed size
    /// and kept while this version runs
    ActiveVersion,
    /// Regular managed entry evicted least recently used first once total exceeds the cap
    Lru,
}

impl Retention {
    /// Whether `warpspec cache prune` may remove this entry
    pub fn is_prunable(self) -> bool {
        matches!(self, Self::StaleVersion | Self::Lru)
    }
}

/// Who wrote the area directory an entry sits in, which decides what proves warpspec wrote it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Provenance {
    /// The layout `v1/`, which only this release's code writes: every directory entry carries
    /// warpspec's ownership stamp ([`MODEL_MARKER`], [`SCRATCH_MARKER`], [`TARGET_MARKER`] or
    /// `.complete`) and every file entry holds content in the format warpspec writes there
    Layout,
    /// Directly under the cache directory, where releases before the layout wrote without
    /// stamps; only `cache clean` and the legacy sweep after a check remove these
    Legacy,
}

/// The area of `name`, a child of the top-level directory `top` at `path` inside the layout
/// (`v1/`): `top`'s own only when its name, file kind, warpspec ownership stamp and contents
/// are provably ones warpspec writes there, `Locks` for a lock, and `Other` for anything else
/// (including symlinks, special files, an unstamped directory, a file whose content is not in
/// warpspec's format, or a directory holding any foreign file, symlink or `.tla` module), so
/// `clean`, `prune` and auto-eviction never count or delete anything warpspec did not write
pub fn child_area(top: &str, name: &str, kind: FileKind, path: &Path) -> Area {
    child_area_of(Provenance::Layout, top, name, kind, path)
}

/// Like [`child_area`], for legacy entries written directly under the cache directory by releases
/// before the `v1/` layout, which wrote no ownership stamps. Legacy entries are never
/// auto-evicted or pruned; only `cache clean` and the legacy sweep after a check remove them
pub fn legacy_child_area(top: &str, name: &str, kind: FileKind, path: &Path) -> Area {
    child_area_of(Provenance::Legacy, top, name, kind, path)
}

fn child_area_of(
    provenance: Provenance,
    top: &str,
    name: &str,
    kind: FileKind,
    path: &Path,
) -> Area {
    if kind == FileKind::Special {
        return Area::Other;
    }
    let Some(area) = Area::of_dir(top) else {
        return Area::Other;
    };
    let is_dir = kind == FileKind::Dir;
    let is_file = kind == FileKind::File;
    let stamped = provenance == Provenance::Layout;
    // a file entry of the layout must hold what warpspec writes there; legacy files are known
    // by name alone, as releases before the layout may have written other formats
    let content = |format: FileFormat| !stamped || format.owns_path(name, path);
    let ours = match top {
        MODELS => is_dir && is_model_key(name) && is_model_dir(path, stamped.then_some(name)),
        INPUTS => is_file && is_inputs_file(name) && content(FileFormat::Inputs),
        DIGESTS => {
            let (base, _) = split_partial(name);
            is_file && is_hex(base, 32) && content(FileFormat::Digest)
        }
        CODE if is_file && name == code_cache::LOCK => return Area::Locks,
        CODE => is_file && code_cache::is_cache_file(name) && content(FileFormat::Code),
        TARGETS => {
            is_dir && is_hex(name, 16) && is_cargo_host_target(path, stamped.then_some(name))
        }
        RUNTIME => {
            is_dir
                && is_hex(name, 16)
                && crate::runtime::is_owned_tree(
                    crate::runtime::TreeKind::Runtime,
                    name,
                    path,
                    provenance,
                )
        }
        BUNDLED => {
            is_dir
                && is_hex(name, 16)
                && crate::runtime::is_owned_tree(
                    crate::runtime::TreeKind::Bundled,
                    name,
                    path,
                    provenance,
                )
        }
        OXIDE_TARGETS => {
            is_dir
                && name.strip_prefix("sm_").is_some_and(is_digits)
                && is_oxide_target(path, stamped.then_some(name))
        }
        // legacy `target/` is classified atomically as one tree by `is_legacy_target`, never
        // child-by-child, so its marker cannot be separated from its build artifacts
        LEGACY_TARGET => false,
        PTX | CUDA => is_file && is_kernel_file(name) && content(FileFormat::Kernel),
        NVRTC if is_file && name == NVRTC_INSTALL_LOCK => return Area::Locks,
        NVRTC => is_dir && is_nvrtc_entry(name, path),
        TMP => is_dir && is_scratch_dir(name) && is_scratch_tree(name, path, stamped),
        SPILL => is_dir && is_spill_dir(name) && is_spill_tree(path),
        _ => false,
    };
    if ours { area } else { Area::Other }
}

/// Classifies the retention of a verified managed entry `top`/`name` of the layout. A trim and
/// `cache prune` hold the layout exclusively, so another version's entry or a partial file is
/// in no process's use whatever its age
pub fn classify_retention(top: &str, name: &str, versions: &ActiveVersions) -> Retention {
    match top {
        INPUTS | DIGESTS if split_partial(name).1 => Retention::StaleVersion,
        PTX | CUDA if is_kernel_tmp(name) => Retention::StaleVersion,
        CODE => match code_cache::classify_entry(name, versions.code_build) {
            Some(CodeEntry::Partial | CodeEntry::StaleBuild) => Retention::StaleVersion,
            Some(CodeEntry::Current) => Retention::Lru,
            None => Retention::NeverEvict,
        },
        RUNTIME | BUNDLED if name == versions.runtime_hash => Retention::ActiveVersion,
        RUNTIME | BUNDLED | LEGACY_TARGET => Retention::StaleVersion,
        TARGETS if name != versions.runtime_hash => Retention::StaleVersion,
        _ => Retention::Lru,
    }
}

/// Whether `target_dir` (`<root>/target`) is provably, as a whole, the shared cargo target
/// directory runners were built in before `targets/<hash>/`: everything in it has the place and
/// shape cargo gives a release build of warpspec's `warpspec-host` (or legacy `tla-gpu-host`), and one of its artifacts is
/// there. Eviction, `cache prune` and `cache clean --target` remove the tree as one unit, so
/// anything else in it makes the whole tree foreign (`Area::Other`) and kept:
///
/// - a `Cargo.toml` beside it (a Rust project's own `target/`), or no `CACHEDIR.TAG`
/// - a symlink or special file anywhere in the tree
/// - a top-level, target-triple or profile child cargo does not write there, such as `debug/`,
///   a user's file, or a module (`Limits.tla`) a check could load with `--lib`
/// - a non-empty `tmp/`, or a file or directory under `deps/`, `build/`, `.fingerprint/`,
///   `incremental/` or `examples/` that is neither named like a crate's build output nor
///   scratch an interrupted compile left there (`BuildLeftover`)
/// - a TLA+ module (`.tla`) at any depth
pub fn is_legacy_target(root: &Path, target_dir: &Path) -> bool {
    if !matches!(
        std::fs::symlink_metadata(root.join("Cargo.toml")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound
    ) {
        return false;
    }
    is_cargo_host_target(target_dir, None)
}

/// Reads [`TARGET_MARKER`] directly under `dir` (never following a symlink) and checks that it
/// equals [`target_marker_text(kind, key)`]
fn has_target_marker(dir: &Path, kind: &str, key: &str) -> bool {
    has_marker(dir, TARGET_MARKER, &target_marker_text(kind, key))
}

/// Reads the ownership stamp `file` directly under `dir` (never following a symlink) and checks
/// that it is exactly `text`
fn has_marker(dir: &Path, file: &str, text: &str) -> bool {
    let Ok(mut file) = warpspec_cachefile::open_regular_under(dir, Path::new(file)) else {
        return false;
    };
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if meta.len() > 128 {
        return false;
    }
    let mut read = String::new();
    file.read_to_string(&mut read).is_ok() && read == text
}

/// Reads the ownership stamp `file` inside `dir` (traversing from `dir.cache_root()` without
/// following symlinks) and checks that it is exactly `text`
fn has_marker_in(dir: &CacheDir, file: &str, text: &str) -> bool {
    let Ok(mut f) = dir.open_regular(file) else {
        return false;
    };
    let Ok(meta) = f.metadata() else {
        return false;
    };
    if meta.len() > 128 {
        return false;
    }
    let mut read = String::new();
    f.read_to_string(&mut read).is_ok() && read == text
}

/// Whether `target_dir` is provably a cargo target directory for warpspec's `warpspec-host` (or legacy `tla-gpu-host`)
/// release build, with no foreign files, symlinks, special files or `.tla` modules at any depth.
/// When `expected_hash` is `Some` (every `v1/targets/<hash>/` directory), warpspec's own
/// [`TARGET_MARKER`] must also be present and match `expected_hash`
fn is_cargo_host_target(target_dir: &Path, expected_hash: Option<&str>) -> bool {
    let marked = expected_hash.is_some();
    if let Some(hash) = expected_hash {
        if !has_target_marker(target_dir, "host", hash) {
            return false;
        }
    } else if warpspec_cachefile::open_regular_under(target_dir, Path::new("CACHEDIR.TAG")).is_err()
    {
        return false;
    }
    let mut host = false;
    let owned = each_child(target_dir, |kind, name, path| match (kind, name) {
        (FileKind::File, TARGET_MARKER) => marked,
        (FileKind::File, "CACHEDIR.TAG" | ".rustc_info.json") => true,
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::Dir, "tmp") => is_empty_dir(path),
        (FileKind::Dir, "release") => is_host_profile(path, &mut host),
        (FileKind::Dir, triple) if is_target_triple(triple) => {
            let mut release = false;
            each_child(path, |kind, name, path| match (kind, name) {
                (FileKind::File, lock) if is_cargo_lock(lock) => true,
                (FileKind::Dir, "release") => {
                    release = true;
                    is_host_profile(path, &mut host)
                }
                _ => false,
            }) && release
        }
        _ => false,
    });
    owned && (marked || host)
}

/// Whether `target_dir` is provably a `cargo oxide build` target directory for warpspec's
/// `warpspec-kernels` (or legacy `tla-gpu-kernels`) crate, with no foreign files, symlinks, special files or `.tla` modules.
/// When `expected_arch` is `Some` (every `v1/target-oxide/<arch>/` directory), warpspec's own
/// [`TARGET_MARKER`] must also be present and match `expected_arch`
fn is_oxide_target(target_dir: &Path, expected_arch: Option<&str>) -> bool {
    let marked = expected_arch.is_some();
    if let Some(arch) = expected_arch {
        if !has_target_marker(target_dir, "oxide", arch) {
            return false;
        }
    } else if warpspec_cachefile::open_regular_under(target_dir, Path::new("CACHEDIR.TAG")).is_err()
    {
        return false;
    }
    let mut kernels = false;
    let owned = each_child(target_dir, |kind, name, path| match (kind, name) {
        (FileKind::File, TARGET_MARKER) => marked,
        (FileKind::File, "CACHEDIR.TAG" | ".rustc_info.json") => true,
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::Dir, "tmp") => is_empty_dir(path),
        (FileKind::Dir, "release") => is_oxide_profile(path, &mut kernels),
        (FileKind::Dir, triple) if is_target_triple(triple) => {
            let mut release = false;
            each_child(path, |kind, name, path| match (kind, name) {
                (FileKind::File, lock) if is_cargo_lock(lock) => true,
                (FileKind::Dir, "release") => {
                    release = true;
                    is_oxide_profile(path, &mut kernels)
                }
                _ => false,
            }) && release
        }
        _ => false,
    });
    owned && (marked || kernels)
}

/// Calls `owned` on each child of `dir` with its non-following kind, name and path, and whether
/// all of them are owned; false for a child that is not UTF-8 or cannot be read, and for a
/// symlink or special file, which nothing owns
fn each_child(dir: &Path, mut owned: impl FnMut(FileKind, &str, &Path) -> bool) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for item in entries {
        let Ok(item) = item else {
            return false;
        };
        let Ok(ft) = item.file_type() else {
            return false;
        };
        let kind = FileKind::of(ft);
        let name = item.file_name();
        let Some(name) = name.to_str() else {
            return false;
        };
        if kind == FileKind::Special || !owned(kind, name, &item.path()) {
            return false;
        }
    }
    true
}

/// A release profile directory of a `warpspec-host` (or legacy `tla-gpu-host`) build: cargo's lock files, the host's own
/// artifacts, and cargo's per-crate directories, noting in `host` when a host artifact is there
fn is_host_profile(release: &Path, host: &mut bool) -> bool {
    each_child(release, |kind, name, path| match (kind, name) {
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::File, artifact) if is_host_artifact(artifact) => {
            *host = true;
            true
        }
        (FileKind::Dir, ".fingerprint") => each_child(path, |kind, name, path| {
            if kind == FileKind::Dir && is_host_crate_dir(name) {
                *host = true;
            }
            kind == FileKind::Dir && is_crate_output(name) && is_fingerprint_dir(path)
        }),
        (FileKind::Dir, "build") => each_child(path, |kind, name, path| {
            if kind == FileKind::Dir && is_host_crate_dir(name) {
                *host = true;
            }
            kind == FileKind::Dir && is_crate_output(name) && is_build_script_dir(path)
        }),
        (FileKind::Dir, "incremental") => each_child(path, |kind, name, path| {
            if kind == FileKind::Dir && is_host_crate_dir(name) {
                *host = true;
            }
            kind == FileKind::Dir && is_crate_output(name) && is_incremental_dir(path)
        }),
        (FileKind::Dir, "deps" | "examples") => each_child(path, |kind, name, path| {
            if kind == FileKind::File && is_host_dep_artifact(name) {
                *host = true;
            }
            (kind == FileKind::File && is_crate_artifact(name))
                || is_build_leftover(kind, name, path, is_crate_artifact)
        }),
        _ => false,
    })
}

/// A release profile directory of a `warpspec-kernels` (or legacy `tla-gpu-kernels`) `cargo oxide` build
fn is_oxide_profile(release: &Path, kernels: &mut bool) -> bool {
    each_child(release, |kind, name, path| match (kind, name) {
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::File, artifact) if is_oxide_artifact(artifact) => {
            *kernels = true;
            true
        }
        (FileKind::Dir, ".fingerprint") => each_child(path, |kind, name, path| {
            if kind == FileKind::Dir && is_oxide_crate_dir(name) {
                *kernels = true;
            }
            kind == FileKind::Dir && is_crate_output(name) && is_fingerprint_dir(path)
        }),
        (FileKind::Dir, "build") => each_child(path, |kind, name, path| {
            if kind == FileKind::Dir && is_oxide_crate_dir(name) {
                *kernels = true;
            }
            kind == FileKind::Dir && is_crate_output(name) && is_build_script_dir(path)
        }),
        (FileKind::Dir, "incremental") => each_child(path, |kind, name, path| {
            if kind == FileKind::Dir && is_oxide_crate_dir(name) {
                *kernels = true;
            }
            kind == FileKind::Dir && is_crate_output(name) && is_incremental_dir(path)
        }),
        (FileKind::Dir, "deps" | "examples") => each_child(path, |kind, name, path| {
            if kind == FileKind::File && is_oxide_dep_artifact(name) {
                *kernels = true;
            }
            (kind == FileKind::File && is_oxide_crate_artifact(name))
                || is_build_leftover(kind, name, path, is_oxide_crate_artifact)
        }),
        _ => false,
    })
}

/// Cargo's `.fingerprint/<crate>/` directory: only flat fingerprint metadata files, never foreign
/// files or subdirectories
fn is_fingerprint_dir(dir: &Path) -> bool {
    each_child(dir, |kind, name, _| {
        kind == FileKind::File && is_fingerprint_file(name)
    })
}

fn is_fingerprint_file(name: &str) -> bool {
    if name == "invoked.timestamp" {
        return true;
    }
    let stem = name.strip_suffix(".json").unwrap_or(name);
    [
        "dep-",
        "lib-",
        "bin-",
        "output-",
        "build-script-",
        "run-build-script-",
        "custom-build-",
        "test-",
        "doc-",
        "bench-",
        "example-",
    ]
    .iter()
    .any(|prefix| stem.starts_with(prefix))
        && is_crate_output(stem)
}

/// Cargo's `incremental/<crate>/` directory: session lock files and `s-*/` incremental cache dirs
fn is_incremental_dir(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match kind {
        FileKind::File => name.starts_with("s-") && name.ends_with(".lock"),
        FileKind::Dir => {
            name.starts_with("s-")
                && each_child(path, |kind, name, _| {
                    kind == FileKind::File
                        && (matches!(
                            name,
                            "dep-graph.bin" | "query-cache.bin" | "work-products.bin"
                        ) || name.ends_with(".o")
                            || name.ends_with(".bin")
                            || name.ends_with(".rmeta")
                            || name.ends_with(".bc")
                            || name.ends_with(".lock"))
                })
        }
        FileKind::Special => false,
    })
}

/// Cargo's `build/<crate>/` directory: compiled build-script binaries, cargo's build-script run
/// metadata, `out/` generated code/objects, or Cargo's `<16-hex>/` build-dir hash subdirectory
/// (which holds `out/`, `fingerprint/`, and `run/`)
fn is_build_script_dir(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, "invoked.timestamp" | "output" | "root-output" | "stderr" | "stdout") => {
            true
        }
        (FileKind::File, f)
            if (f.starts_with("build-script-") || f.starts_with("build_script_"))
                && is_crate_artifact(f) =>
        {
            true
        }
        (FileKind::Dir, "out") => is_build_out_dir(path),
        (FileKind::Dir, "fingerprint") => is_fingerprint_dir(path),
        (FileKind::Dir, "run") => each_child(path, |kind, name, _| {
            kind == FileKind::File
                && matches!(
                    name,
                    "invoked.timestamp" | "output" | "root-output" | "stderr" | "stdout"
                )
        }),
        (FileKind::Dir, h) if is_hex(h, 16) => is_build_script_dir(path),
        _ => false,
    })
}

/// Generated files inside a crate's `build/<crate>/out/` directory (such as `serde`'s
/// `private.rs`, `eyre`'s `probe.rs` or `proc-macro2`'s `probe/`): rejects foreign text, notes or
/// `.tla` modules
fn is_build_out_dir(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match kind {
        _ if is_build_leftover(kind, name, path, is_build_out_file) => true,
        FileKind::File => is_build_out_file(name),
        FileKind::Dir => is_crate_output(name) && is_build_out_dir(path),
        FileKind::Special => false,
    })
}

/// Scratch rustc, LLVM or the linker writes beside a crate's output (in a unit's `out/` under
/// cargo 1.100, in `deps/` before) and removes once the step that made it finishes. A build cut
/// short (Ctrl-C, a timeout, a killed check) keeps it, and the next build writes its own beside
/// it, overwriting any of the same name
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BuildLeftover {
    /// A codegen unit's object, `<crate>[-<hash>].<cgu>.<disambiguator>.rcgu.o`
    CodegenObject,
    /// A file written in place of the artifact `<artifact>`: LLVM's
    /// `<artifact>.temp-stream-XXXXXX` and `<artifact>.temp-archive-XXXXXXX.a`, lld's
    /// `<artifact>.tmpXXXXXXX`, or mold's `.<artifact>.<pid>`
    PartialArtifact,
    /// rustc's metadata scratch directory, `rmetaXXXXXX/`
    MetadataDir,
    /// rustc's linker scratch directory, `rustcXXXXXX/`
    LinkerDir,
    /// rustc's archive scratch directory, `.tmpXXXXXX.temp-archive/`
    ArchiveDir,
}

impl BuildLeftover {
    /// The leftover named `name` of kind `kind`, where `artifact` tells the artifacts that
    /// directory holds, which a partial file must be named after
    fn parse(kind: FileKind, name: &str, artifact: impl Fn(&str) -> bool) -> Option<Self> {
        match kind {
            FileKind::File if is_codegen_object(name) => Some(Self::CodegenObject),
            FileKind::File => partial_artifact(name)
                .filter(|a| artifact(a) || is_codegen_object(a))
                .map(|_| Self::PartialArtifact),
            FileKind::Dir if is_random_suffix(name.strip_prefix("rmeta"), 6) => {
                Some(Self::MetadataDir)
            }
            FileKind::Dir if is_random_suffix(name.strip_prefix("rustc"), 6) => {
                Some(Self::LinkerDir)
            }
            FileKind::Dir => {
                let random = name
                    .strip_prefix(".tmp")
                    .and_then(|n| n.strip_suffix(".temp-archive"));
                is_random_suffix(random, 6).then_some(Self::ArchiveDir)
            }
            FileKind::Special => None,
        }
    }

    /// Whether the leftover at `path` holds only what rustc writes in it, with no symlink or
    /// special file
    fn holds_only_its_own(self, path: &Path) -> bool {
        match self {
            Self::CodegenObject | Self::PartialArtifact => true,
            Self::MetadataDir => each_child(path, |kind, name, _| {
                kind == FileKind::File && matches!(name, "full.rmeta" | "lib.rmeta")
            }),
            Self::LinkerDir => each_child(path, |kind, name, path| match kind {
                FileKind::File => is_linker_scratch_file(name),
                FileKind::Dir => {
                    name == "raw-dylibs"
                        && each_child(path, |kind, name, _| {
                            kind == FileKind::File && is_crate_artifact(name)
                        })
                }
                FileKind::Special => false,
            }),
            Self::ArchiveDir => each_child(path, |kind, name, _| {
                kind == FileKind::File && name == "tmp.a"
            }),
        }
    }
}

/// Whether `name` of kind `kind` at `path` is a [`BuildLeftover`] of a directory whose
/// artifacts `artifact` tells
fn is_build_leftover(
    kind: FileKind,
    name: &str,
    path: &Path,
    artifact: impl Fn(&str) -> bool,
) -> bool {
    BuildLeftover::parse(kind, name, artifact).is_some_and(|l| l.holds_only_its_own(path))
}

/// `<crate>[-<hash>].<cgu>.<disambiguator>.rcgu.o`, the object rustc writes for one codegen unit
fn is_codegen_object(name: &str) -> bool {
    name.strip_suffix(".rcgu.o").is_some_and(|stem| {
        let mut parts = stem.split('.');
        parts.clone().count() >= 2 && parts.all(is_crate_output)
    })
}

/// The artifact a partially written file stands in for: `<artifact>` of LLVM's
/// `<artifact>.temp-stream-XXXXXX` and `<artifact>.temp-archive-XXXXXXX.a`, lld's
/// `<artifact>.tmpXXXXXXX`, or mold's `.<artifact>.<pid>`
fn partial_artifact(name: &str) -> Option<&str> {
    if let Some((artifact, random)) = name.rsplit_once(".temp-stream-")
        && is_random_suffix(Some(random), 6)
    {
        return Some(artifact);
    }
    if let Some((artifact, random)) = name
        .strip_suffix(".a")
        .and_then(|n| n.rsplit_once(".temp-archive-"))
        && is_random_suffix(Some(random), 7)
    {
        return Some(artifact);
    }
    if let Some((artifact, random)) = name.rsplit_once(".tmp")
        && is_random_suffix(Some(random), 7)
    {
        return Some(artifact);
    }
    let (artifact, pid) = name.strip_prefix('.')?.rsplit_once('.')?;
    is_digits(pid).then_some(artifact)
}

/// Whether `random` is the `len` letters and digits a temporary file name template fills in
fn is_random_suffix(random: Option<&str>, len: usize) -> bool {
    random.is_some_and(|r| r.len() == len && r.bytes().all(|b| b.is_ascii_alphanumeric()))
}

/// A file rustc writes in its linker scratch directory: the rlib's metadata object
/// (`lib.rmeta`) and its link list (`lib.rmeta-link`), the exported symbols object
/// (`symbols.o`), or a long command line (`linker-arguments`)
fn is_linker_scratch_file(name: &str) -> bool {
    name == "linker-arguments"
        || name.split_once('.').is_some_and(|(stem, ext)| {
            is_crate_output(stem)
                && matches!(ext, "o" | "rmeta" | "rmeta-link" | "def" | "a" | "lib")
        })
}

fn is_build_out_file(name: &str) -> bool {
    let (stem, ext) = name.split_once('.').unwrap_or((name, ""));
    is_crate_output(stem)
        && (ext.is_empty()
            || matches!(
                ext,
                "rs" | "c"
                    | "h"
                    | "def"
                    | "rlib"
                    | "rmeta"
                    | "d"
                    | "so"
                    | "dylib"
                    | "dll"
                    | "lib"
                    | "pdb"
                    | "exp"
                    | "a"
                    | "o"
                    | "exe"
                    | "dwp"
                    | "dll.lib"
                    | "dll.exp"
                    | "bc"
                    | "ll"
                    | "ptx"
            ))
}

fn is_host_crate_dir(name: &str) -> bool {
    matches!(name, "warpspec-host" | "tla-gpu-host")
        || (name.starts_with("warpspec-host-") && name != "warpspec-host-")
        || (name.starts_with("warpspec_host-") && name != "warpspec_host-")
        || (name.starts_with("tla-gpu-host-") && name != "tla-gpu-host-")
        || (name.starts_with("tla_gpu_host-") && name != "tla_gpu_host-")
}

fn is_host_dep_artifact(name: &str) -> bool {
    name.starts_with("libwarpspec_host")
        || name.starts_with("warpspec_host")
        || name.starts_with("warpspec-host")
        || name.starts_with("libtla_gpu_host")
        || name.starts_with("tla_gpu_host")
        || name.starts_with("tla-gpu-host")
}

fn is_oxide_crate_dir(name: &str) -> bool {
    matches!(name, "warpspec-kernels" | "tla-gpu-kernels")
        || (name.starts_with("warpspec-kernels-") && name != "warpspec-kernels-")
        || (name.starts_with("warpspec_kernels-") && name != "warpspec_kernels-")
        || (name.starts_with("tla-gpu-kernels-") && name != "tla-gpu-kernels-")
        || (name.starts_with("tla_gpu_kernels-") && name != "tla_gpu_kernels-")
}

fn is_oxide_dep_artifact(name: &str) -> bool {
    name.starts_with("libwarpspec_kernels")
        || name.starts_with("warpspec_kernels")
        || name.starts_with("warpspec-kernels")
        || name.starts_with("libtla_gpu_kernels")
        || name.starts_with("tla_gpu_kernels")
        || name.starts_with("tla-gpu-kernels")
}

/// The release artifacts cargo uplifts for `warpspec-kernels` (and legacy `tla-gpu-kernels`) under `cargo oxide build`
fn is_oxide_artifact(name: &str) -> bool {
    matches!(
        name,
        "libwarpspec_kernels.rlib"
            | "libwarpspec_kernels.d"
            | "libwarpspec_kernels.a"
            | "warpspec_kernels.ptx"
            | "warpspec_kernels.bc"
            | "warpspec_kernels.ll"
            | "warpspec-kernels.d"
            | "libtla_gpu_kernels.rlib"
            | "libtla_gpu_kernels.d"
            | "libtla_gpu_kernels.a"
            | "tla_gpu_kernels.ptx"
            | "tla_gpu_kernels.bc"
            | "tla_gpu_kernels.ll"
            | "tla-gpu-kernels.d"
    )
}

fn is_oxide_crate_artifact(name: &str) -> bool {
    is_crate_artifact(name)
        || name
            .split_once('.')
            .is_some_and(|(stem, ext)| is_crate_output(stem) && matches!(ext, "bc" | "ll" | "ptx"))
}

/// The release artifacts cargo uplifts for `warpspec-host` (and legacy `tla-gpu-host`): its binary, library and dep-info
fn is_host_artifact(name: &str) -> bool {
    matches!(
        name,
        "warpspec-host"
            | "warpspec-host.exe"
            | "warpspec-host.d"
            | "warpspec-host.pdb"
            | "warpspec_host.pdb"
            | "libwarpspec_host.rlib"
            | "libwarpspec_host.d"
            | "tla-gpu-host"
            | "tla-gpu-host.exe"
            | "tla-gpu-host.d"
            | "tla-gpu-host.pdb"
            | "tla_gpu_host.pdb"
            | "libtla_gpu_host.rlib"
            | "libtla_gpu_host.d"
    )
}

/// The lock files cargo keeps in a target or profile directory
fn is_cargo_lock(name: &str) -> bool {
    matches!(
        name,
        ".cargo-lock" | ".cargo-artifact-lock" | ".cargo-build-lock"
    )
}

/// A per-crate directory name cargo writes, such as `serde-1a2b3c4d5e6f7a8b` or `serde`
fn is_crate_output(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

/// A compiled crate file cargo writes under `deps/` or `examples/`, such as
/// `libserde-1a2b3c4d5e6f7a8b.rlib`, or an executable with no extension
fn is_crate_artifact(name: &str) -> bool {
    let (stem, ext) = name.split_once('.').unwrap_or((name, ""));
    is_crate_output(stem)
        && (ext.is_empty()
            || matches!(
                ext,
                "rlib"
                    | "rmeta"
                    | "d"
                    | "so"
                    | "dylib"
                    | "dll"
                    | "lib"
                    | "pdb"
                    | "exp"
                    | "a"
                    | "o"
                    | "exe"
                    | "dwp"
                    | "dll.lib"
                    | "dll.exp"
            ))
}

/// Whether `dir` is a real directory with nothing in it
fn is_empty_dir(dir: &Path) -> bool {
    std::fs::read_dir(dir).is_ok_and(|mut entries| entries.next().is_none())
}

/// Whether `dir` holds only real directories and `.rs` regular files (used only for pre-`v1/`
/// legacy 0.2 `runtime/<other_hash>/` trees whose manifest did not exist yet)
fn only_rs_files(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match kind {
        FileKind::Dir => only_rs_files(path),
        FileKind::File => name.ends_with(".rs"),
        FileKind::Special => false,
    })
}

/// Whether `dir` is `gen/` holding only `modules/` with warpspec's known bundled `.tla` modules
fn is_bundled_gen_dir(dir: &Path, require_module: bool) -> bool {
    let mut has_module = false;
    let ok = each_child(dir, |kind, name, path| {
        kind == FileKind::Dir
            && name == "modules"
            && each_child(path, |kind, name, _| {
                if kind == FileKind::File && crate::runtime::is_bundled_module(name) {
                    has_module = true;
                    true
                } else {
                    false
                }
            })
    });
    ok && (!require_module || has_module)
}

/// Structural check for a pre-`v1/` legacy 0.2 `runtime/<other_hash>/` tree whose `.complete`
/// predates `warpspec-tree-v1` manifests
pub(crate) fn is_legacy_02_runtime_tree(dir: &Path) -> bool {
    let mut has_host_manifest = false;
    let owned = each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, ".complete") => true,
        (FileKind::Dir, "host") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml") => {
                has_host_manifest = true;
                true
            }
            (FileKind::File, "Cargo.lock") => true,
            (FileKind::Dir, "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "intern") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml") => true,
            (FileKind::Dir, "benches" | "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "model") => only_rs_files(path),
        (FileKind::Dir, "gen") => is_bundled_gen_dir(path, false),
        _ => false,
    });
    owned && has_host_manifest
}

/// Structural check for a pre-`v1/` legacy 0.2 `bundled/<other_hash>/` tree whose `.complete`
/// predates `warpspec-tree-v1` manifests
pub(crate) fn is_legacy_02_bundled_tree(dir: &Path) -> bool {
    let mut has_gen = false;
    let owned = each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, ".complete") => true,
        (FileKind::Dir, "gen") => {
            has_gen = true;
            is_bundled_gen_dir(path, true)
        }
        _ => false,
    });
    owned && has_gen
}

/// Whether `dir` is provably a `models/<key>/` directory warpspec wrote, with no foreign files,
/// symlinks, special files or `.tla` modules at any depth. With `stamp` (every layout model,
/// `Some(key)`), it must carry warpspec's [`MODEL_MARKER`] for `key`, which proves it whatever
/// files it holds yet; a legacy one must hold at least one model file
fn is_model_dir(dir: &Path, stamp: Option<&str>) -> bool {
    if let Some(key) = stamp
        && !has_marker(dir, MODEL_MARKER, &model_marker_text(key))
    {
        return false;
    }
    let mut has_any = stamp.is_some();
    let owned = each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, MODEL_MARKER) => stamp.is_some(),
        (
            FileKind::File,
            "model.rs" | "source.txt" | "models.rs" | "runner" | "runner.exe" | "runner.pdb",
        ) => {
            has_any = true;
            true
        }
        (FileKind::File, f) if is_model_partial_file(f) || is_metal_archive_file(f) => {
            has_any = true;
            true
        }
        (FileKind::Dir, "zero") => {
            has_any = true;
            is_zero_dir(path)
        }
        (FileKind::Dir, "gpu-src") => {
            has_any = true;
            crate::runtime::is_owned_gpu_src_tree(path, stamp.is_some())
        }
        (FileKind::Dir, "ptx-out") => {
            has_any = true;
            is_oxide_ptx_dir(path)
        }
        _ => false,
    });
    owned && has_any
}

fn is_model_partial_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    is_partial
        && matches!(
            base,
            "model" | "model.rs" | "models.rs" | "source" | "source.txt" | "runner" | "runner.exe"
        )
}

/// `<16 hex>-<24 hex>.metalarchive` or `<16 hex>-<24 hex>.metalarchive.partial-<pid>-<seq>`
fn is_metal_archive_file(name: &str) -> bool {
    let base = match name.split_once(".partial-") {
        Some((b, tail)) => match tail.split_once('-') {
            Some((pid, seq)) if is_digits(pid) && is_digits(seq) => b,
            _ => return false,
        },
        None => name,
    };
    base.strip_suffix(".metalarchive")
        .and_then(|s| s.split_once('-'))
        .is_some_and(|(env, prog)| is_hex(env, 16) && is_hex(prog, 24))
}

fn is_zero_dir(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| {
        kind == FileKind::Dir
            && !name.is_empty()
            && name.len() <= 64
            && name
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && each_child(path, |kind, name, _| {
                kind == FileKind::File && is_zero_file(name)
            })
    })
}

fn is_zero_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    if is_partial {
        return matches!(base, "model" | "model.lir" | "model.json" | "model.c");
    }
    matches!(
        name,
        "model.lir"
            | "model.json"
            | "model.c"
            | "model.so"
            | "model.dylib"
            | "model.dll"
            | "model.lib"
            | "model.exp"
            | "model.pdb"
            | "model.o"
            | "model.obj"
    )
}

/// Whether `name` is an `inputs/` cache file (`<64-hex>.json`, or its partial write)
fn is_inputs_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    if is_partial {
        is_hex(base, 64) || base.strip_suffix(".json").is_some_and(|k| is_hex(k, 64))
    } else {
        name.strip_suffix(".json").is_some_and(|k| is_hex(k, 64))
    }
}

/// Whether `dir` is a `ptx-out/` directory holding only real `.ptx` files whose leading bytes
/// carry compiled PTX directives (`.version` and `.target sm_`), with no symlinks or foreign
/// files; shared by `gpu_build` and cache maintenance so a user's `.ptx` file is never deleted
pub(crate) fn is_oxide_ptx_dir(dir: &Path) -> bool {
    std::fs::symlink_metadata(dir).is_ok_and(|m| !m.is_symlink() && m.is_dir())
        && each_child(dir, |kind, name, _| {
            kind == FileKind::File && is_oxide_ptx_file(dir, name)
        })
}

fn is_oxide_ptx_file(dir: &Path, name: &str) -> bool {
    if !name.ends_with(".ptx") {
        return false;
    }
    let Ok(mut file) = warpspec_cachefile::open_regular_under(dir, Path::new(name)) else {
        return false;
    };
    let Some(bytes) = read_head(&mut file, warpspec_cuda::compile::KERNEL_HEAD) else {
        return false;
    };
    let text = match std::str::from_utf8(&bytes) {
        Ok(t) => t,
        Err(e) => match std::str::from_utf8(&bytes[..e.valid_up_to()]) {
            Ok(t) => t,
            Err(_) => return false,
        },
    };
    let mut has_version = false;
    let mut has_target = false;
    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with(".version") {
            has_version = true;
        } else if trimmed.starts_with(".target sm_") {
            has_target = true;
        }
    }
    has_version && has_target
}

/// Whether `dir` is a `tmp/<scratch>` tree holding only files warpspec's scratch tag writes,
/// with no symlinks, special files or foreign files. When `stamped` (every layout scratch
/// directory), it must also carry the [`SCRATCH_MARKER`] [`Cache::scratch`] wrote for `name`
fn is_scratch_tree(name: &str, dir: &Path, stamped: bool) -> bool {
    if stamped && !has_marker(dir, SCRATCH_MARKER, &scratch_marker_text(name)) {
        return false;
    }
    let Some(tag) = scratch_tag(name) else {
        return false;
    };
    each_child(dir, |kind, child_name, path| {
        if kind == FileKind::File && child_name == SCRATCH_MARKER {
            return stamped;
        }
        match tag {
            "gen" => {
                kind == FileKind::File
                    && matches!(
                        child_name,
                        "model.rs"
                            | "model.metal"
                            | "model.cu"
                            | "model.lir"
                            | "model.gpu.lir"
                            | "model.json"
                            | "gpu.json"
                            | "io.json"
                    )
            }
            "alias" => {
                kind == FileKind::File && matches!(child_name, "states.json" | "aliased.json")
            }
            "explain" => {
                kind == FileKind::File && matches!(child_name, "state.json" | "explained.json")
            }
            "postcondition" => {
                kind == FileKind::File && matches!(child_name, "run.json" | "checked.json")
            }
            "model" => {
                kind == FileKind::Dir
                    && child_name == "tree"
                    && each_child(path, |k, n, _| k == FileKind::File && n == MODEL_MARKER)
            }
            "runtime" | "runtime-stale" => {
                kind == FileKind::Dir && child_name == "tree" && is_staged_embedded_tree(path)
            }
            "clib" => {
                kind == FileKind::File
                    && matches!(
                        child_name,
                        "probe.c"
                            | "probe"
                            | "probe.exe"
                            | "probe.o"
                            | "probe.obj"
                            | "probe.pdb"
                            | "lib.so"
                            | "lib.dylib"
                            | "lib.dll"
                            | "model.c"
                            | "model.so"
                            | "model.dylib"
                            | "model.dll"
                            | "model.o"
                            | "model.obj"
                            | "model.pdb"
                            | "model.lib"
                            | "model.exp"
                    )
            }
            _ => false,
        }
    })
}

/// Whether `dir` is a partial or complete embedded tree staged under `tmp/runtime-*` or
/// `tmp/runtime-stale-*`: only `.complete`, `abi/`, `host/`, `intern/`, `value/`, `store/`,
/// `tableau/`, `gen/modules/` and the `model/` of releases before warpspec-store, with
/// warpspec's known file shapes and no symlinks or foreign files
fn is_staged_embedded_tree(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, ".complete") => true,
        (FileKind::Dir, "abi") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml" | "build.rs") => true,
            (FileKind::Dir, "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "host") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml" | "Cargo.lock" | "build.rs") => true,
            (FileKind::Dir, "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "intern") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml" | "build.rs") => true,
            (FileKind::Dir, "benches" | "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "store" | "tableau" | "value") => {
            each_child(path, |kind, name, path| match (kind, name) {
                (FileKind::File, "Cargo.toml" | "build.rs") => true,
                (FileKind::Dir, "src") => only_rs_files(path),
                _ => false,
            })
        }
        (FileKind::Dir, "model") => only_rs_files(path),
        (FileKind::Dir, "gen") => is_bundled_gen_dir(path, false),
        _ => false,
    })
}

/// Whether `name` is a spill file a search writes (`<n>.bin` or `live-<n>.bin`)
pub(crate) fn is_spill_file(name: &str) -> bool {
    name.strip_suffix(".bin")
        .map(|n| n.strip_prefix("live-").unwrap_or(n))
        .is_some_and(is_digits)
}

/// Whether `dir` is a spill directory a search left: every spill tier unlinks each file it
/// creates at once, so one holds nothing but files a killed search created and had not yet
/// unlinked, named `<n>.bin` (the model and Metal tiers) or `live-<n>.bin` (liveness)
pub(crate) fn is_spill_tree(dir: &Path) -> bool {
    each_child(dir, |kind, name, _| {
        kind == FileKind::File && is_spill_file(name)
    })
}

/// Ownership stamp an NVRTC install writes first inside its staging directory
/// `nvrtc/.<version>-<pid>-<nanos>/`, so one it left behind can be told from a user's
pub const NVRTC_STAGING_MARKER: &str = ".warpspec-nvrtc-staging";

/// Exact contents of [`NVRTC_STAGING_MARKER`] in the staging directory `name`
pub fn nvrtc_staging_marker_text(name: &str) -> String {
    format!("warpspec-nvrtc-staging\n{name}\n")
}

/// What a directory under `nvrtc/` is by its name alone
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NvrtcEntry<'a> {
    /// The install `<version>-<platform>`, at its own name or set aside by a later install as
    /// `.<version>-<platform>.replaced`
    Install(&'a str),
    /// An install's staging directory, `.<version>-<pid>-<nanos>`
    Staging,
}

impl<'a> NvrtcEntry<'a> {
    fn of(name: &'a str) -> Option<Self> {
        if !is_nvrtc_dir(name) {
            return None;
        }
        Some(match name.strip_prefix('.') {
            None => Self::Install(name),
            Some(hidden) => match hidden.strip_suffix(".replaced") {
                Some(install) => Self::Install(install),
                None => Self::Staging,
            },
        })
    }
}

/// Whether `dir`, named `name` under `nvrtc/`, is provably what an install leaves there: an
/// install or the copy one set aside, whose manifest names the install and lists exactly what
/// it holds ([`is_nvrtc_tree`]), or an install's stamped staging directory holding the
/// downloaded archive and the members it unpacked
fn is_nvrtc_entry(name: &str, dir: &Path) -> bool {
    match NvrtcEntry::of(name) {
        None => false,
        Some(NvrtcEntry::Install(install)) => is_nvrtc_tree(dir, install),
        Some(NvrtcEntry::Staging) => {
            has_marker(dir, NVRTC_STAGING_MARKER, &nvrtc_staging_marker_text(name))
                && each_child(dir, |kind, name, path| match (kind, name) {
                    (FileKind::File, NVRTC_STAGING_MARKER | "nvrtc.tar.xz" | "nvrtc.zip") => true,
                    (FileKind::Dir, "unpacked") => each_child(path, |kind, _, path| {
                        kind == FileKind::Dir && nvrtc_unpacked_ok(path)
                    }),
                    _ => false,
                })
        }
    }
}

/// Whether `dir` is the NVRTC install `install` warpspec wrote (`runtime::is_owned_nvrtc_tree`):
/// its `.warpspec-nvrtc` manifest names `install` and lists every file by length and SHA-256
/// and every SONAME link by target, and it holds nothing else. An install from a release that
/// wrote no manifest, a directory a user made, or an install with a foreign, edited or added
/// file or link is `other`, never removed or replaced
pub(crate) fn is_nvrtc_tree(dir: &Path, install: &str) -> bool {
    crate::runtime::is_owned_nvrtc_tree(dir, install)
}

/// Whether `dir`, inside an install's stamped staging directory, holds only what an install
/// unpacks: NVIDIA's `LICENSE` and the NVRTC libraries under `lib/`, `bin/` or `bin/x64/`, with
/// the relative SONAME symlinks NVIDIA's Linux archives carry pointing at a sibling library,
/// and the manifest the install writes before its rename
fn nvrtc_unpacked_ok(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, "LICENSE" | crate::runtime::NVRTC_MANIFEST) => true,
        (FileKind::Dir, "lib") => nvrtc_lib_dir_ok(path, false),
        (FileKind::Dir, "bin") => nvrtc_lib_dir_ok(path, true),
        _ => false,
    })
}

/// A library directory of an NVRTC install: NVRTC libraries, links from one to a sibling
/// library, and, in `bin/` (`x64_parent`), the `x64/` directory CUDA 13's Windows archives use
fn nvrtc_lib_dir_ok(dir: &Path, x64_parent: bool) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for item in entries {
        let Ok(item) = item else {
            return false;
        };
        let Ok(ft) = item.file_type() else {
            return false;
        };
        let name = item.file_name();
        let Some(name) = name.to_str() else {
            return false;
        };
        let ok = if ft.is_symlink() {
            crate::nvrtc_install::is_library_name(name)
                && std::fs::read_link(item.path()).is_ok_and(|target| {
                    target.to_str().is_some_and(|t| {
                        !t.contains(['/', '\\']) && crate::nvrtc_install::is_library_name(t)
                    })
                })
        } else if ft.is_dir() {
            x64_parent && name == "x64" && nvrtc_lib_dir_ok(&item.path(), false)
        } else {
            ft.is_file() && crate::nvrtc_install::is_library_name(name)
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Version tag stamped into every `v1/inputs/<key>.json` record warpspec writes
pub const INPUTS_FORMAT: &str = "warpspec-inputs-v1";

/// Exact leading bytes of every `v1/inputs/<key>.json` file serialized by [`encode_inputs_record`]
const INPUTS_HEAD: &[u8] = br#"{"warpspec_cache":"warpspec-inputs-v1","generated":{"#;

/// Maximum byte size of a cached `inputs/<key>.json` record
const MAX_INPUTS_BYTES: u64 = 64 << 20;

/// Header line stamped onto every `v1/digests/<id[..32]>` memo warpspec writes
pub const DIGEST_HEADER: &str = "warpspec-digest-v1\n";

/// Maximum byte size of a cached `digests/<id[..32]>` memo (`header + 64 + \n + 64 + \n`)
const MAX_DIGEST_BYTES: u64 = DIGEST_HEADER.len() as u64 + 130;

#[derive(serde::Serialize)]
struct InputsEnvelopeRef<'a> {
    warpspec_cache: &'static str,
    generated: &'a Generated,
    // after `generated`, so every record starts with `INPUTS_HEAD`
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    disputed: bool,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct InputsEnvelope<R> {
    warpspec_cache: String,
    generated: Generated<R>,
    #[serde(default)]
    disputed: bool,
}

/// A parsed `v1/inputs/<key>.json` record
struct InputsRecord<R = RunnerFeatures> {
    generated: Generated<R>,
    /// Whether tier 0 disputed the compiled verdict on these inputs ([`Cache::dispute`])
    disputed: bool,
}

fn encode_inputs_record(generated: &Generated, disputed: bool) -> serde_json::Result<Vec<u8>> {
    serde_json::to_vec(&InputsEnvelopeRef {
        warpspec_cache: INPUTS_FORMAT,
        generated,
        disputed,
    })
}

/// Directory name under `models/<key>/zero/` for a lowering hash: at most 20 bytes, always
/// ending on a UTF-8 character boundary so malformed input never panics
pub fn lowered_dir_key(lowered: &str) -> &str {
    let mut end = lowered.len().min(20);
    while !lowered.is_char_boundary(end) {
        end -= 1;
    }
    &lowered[..end]
}

/// Single typed parser for `v1/inputs/<key>.json`, shared by [`Cache::recorded`] and
/// [`FileFormat::Inputs`]: rejects foreign JSON objects and malformed records alike
fn parse_inputs_record<R: serde::de::DeserializeOwned>(bytes: &[u8]) -> Option<InputsRecord<R>> {
    let env: InputsEnvelope<R> = serde_json::from_slice(bytes).ok()?;
    let lowered_ok = env
        .generated
        .lowered
        .as_deref()
        .is_none_or(|h| is_hex(h, 64));
    (env.warpspec_cache == INPUTS_FORMAT && is_hex(&env.generated.digest, 64) && lowered_ok)
        .then_some(InputsRecord {
            generated: env.generated,
            disputed: env.disputed,
        })
}

/// Parsed warpspec executable digest memo from `v1/digests/<base>`
struct DigestRecord {
    id: String,
    digest: String,
}

/// Single typed parser for `v1/digests/<base>`, shared by [`Cache::known_digest`] and
/// [`FileFormat::Digest`]
fn parse_digest_record(base: &str, text: &str) -> Option<DigestRecord> {
    let rest = text.strip_prefix(DIGEST_HEADER)?;
    let rest = rest.strip_suffix('\n').unwrap_or(rest);
    let (id, digest) = rest.split_once('\n')?;
    (is_hex(id, 64) && id.starts_with(base) && is_hex(digest, 64)).then(|| DigestRecord {
        id: id.to_string(),
        digest: digest.to_string(),
    })
}

/// The format of a file entry warpspec writes in a managed area of the layout: the one rule that
/// proves such a file is its own. Maintenance (`cache status`, `clean`, `prune` and the trim)
/// counts and removes only a file in it, and a writer replaces only one ([`Self::replace`]),
/// so a file another tool left at a cache-shaped name — even valid JSON, PTX or ELF — is neither
/// overwritten nor deleted
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileFormat {
    /// `inputs/<key>.json`: versioned `warpspec-inputs-v1` envelope [`Cache::record`] writes
    Inputs,
    /// `digests/<id[..32]>`: `warpspec-digest-v1\n<id>\n<digest>\n` [`Cache::publish_exe_digest`]
    /// writes
    Digest,
    /// `code/*.wscode`: starts with the `.wscode` magic
    Code,
    /// `ptx/<key>.ptx` and `cuda/<key>.{ptx,cubin}`: [`warpspec_cuda::compile::is_kernel_head`]
    Kernel,
}

impl FileFormat {
    /// Whether the regular file `path`, opened without following a symlink, holds this format;
    /// `name` is its file name, a partial write's suffix included
    fn owns_path(self, name: &str, path: &Path) -> bool {
        let (Some(dir), Some(leaf)) = (path.parent(), path.file_name()) else {
            return false;
        };
        warpspec_cachefile::open_regular_under(dir, Path::new(leaf))
            .is_ok_and(|mut file| self.owns(name, &mut file))
    }

    /// Whether the open `file` named `name` holds this format. A partial write (`.partial-<pid>`
    /// or a kernel's `.<pid>.tmp`) need only start as a whole file does
    pub fn owns(self, name: &str, file: &mut File) -> bool {
        let (base, partial) = split_partial(name);
        let partial = partial || is_kernel_tmp(name);
        match self {
            Self::Inputs => owns_inputs(file, partial),
            Self::Digest => owns_digest(base, file, partial),
            Self::Code => {
                let magic = warpspec_cranelift::wscode::MAGIC;
                read_head(file, magic.len() as u64).is_some_and(|b| starts_as(&b, magic, partial))
            }
            Self::Kernel => read_head(file, warpspec_cuda::compile::KERNEL_HEAD).is_some_and(|h| {
                warpspec_cuda::compile::is_kernel_head(base.contains(".cubin"), &h, partial)
            }),
        }
    }

    /// The rule a write to `name` replaces an existing file by: only one this format owns
    pub fn replace(self, name: &str) -> impl Fn(&mut File) -> bool + '_ {
        move |file| self.owns(name, file)
    }
}

/// The first `limit` bytes of `file`, or None when it cannot be read
fn read_head(file: &mut File, limit: u64) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    file.take(limit).read_to_end(&mut out).ok()?;
    Some(out)
}

/// The whole of `file` when it is at most `limit` bytes
fn read_small(file: &mut File, limit: u64) -> Option<Vec<u8>> {
    let bytes = read_head(file, limit + 1)?;
    (bytes.len() as u64 <= limit).then_some(bytes)
}

/// Whether a file a writer may have stopped in the middle of, `partial`, starts as `full` does:
/// empty, or `head`'s first bytes, where a finished file must start with all of `head`
fn starts_as(bytes: &[u8], head: &[u8], partial: bool) -> bool {
    if partial {
        let n = bytes.len().min(head.len());
        bytes[..n] == head[..n]
    } else {
        bytes.starts_with(head)
    }
}

/// [`FileFormat::Inputs`]: complete files must parse through [`parse_inputs_record`]; partial
/// writes must begin with [`INPUTS_HEAD`]
fn owns_inputs(file: &mut File, partial: bool) -> bool {
    if partial {
        return read_head(file, INPUTS_HEAD.len() as u64)
            .is_some_and(|b| starts_as(&b, INPUTS_HEAD, true));
    }
    // earlier v1 records predate runner metadata; only maintenance can accept those
    read_small(file, MAX_INPUTS_BYTES)
        .is_some_and(|b| parse_inputs_record::<Option<RunnerFeatures>>(&b).is_some())
}

/// [`FileFormat::Digest`] of `digests/<base>`: complete files must parse through
/// [`parse_digest_record`]; partial writes must begin with [`DIGEST_HEADER`] followed by a valid
/// prefix of `<id>\n<digest>\n`
fn owns_digest(base: &str, file: &mut File, partial: bool) -> bool {
    let Some(bytes) = read_small(file, MAX_DIGEST_BYTES) else {
        return false;
    };
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return false;
    };
    if !partial {
        return parse_digest_record(base, text).is_some();
    }
    if text.len() <= DIGEST_HEADER.len() {
        return DIGEST_HEADER.starts_with(text);
    }
    let Some(rest) = text.strip_prefix(DIGEST_HEADER) else {
        return false;
    };
    let rest = rest.strip_suffix('\n').unwrap_or(rest);
    match rest.split_once('\n') {
        Some((id, digest)) => {
            is_hex(id, 64)
                && id.starts_with(base)
                && digest.len() <= 64
                && is_hex(digest, digest.len())
        }
        None => {
            let n = rest.len().min(base.len());
            rest.len() <= 64 && rest[..n] == base[..n] && is_hex(rest, rest.len())
        }
    }
}

/// `warpspec-spill-<pid>-<nanos>`, or `warpspec-spill-<pid>-<nanos>-<seq>` as the liveness tier
/// names its own
pub(crate) fn is_spill_dir(name: &str) -> bool {
    name.strip_prefix("warpspec-spill-")
        .is_some_and(|r| matches!(r.split('-').count(), 2 | 3) && r.split('-').all(is_digits))
}

fn is_target_triple(name: &str) -> bool {
    name.contains('-')
        && !name.starts_with('-')
        && !name.ends_with('-')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

/// Splits `<base>.partial-<pid>` or `<base>.partial-<pid>-<seq>` into `(base, true)`, or
/// `(name, false)` otherwise
fn split_partial(name: &str) -> (&str, bool) {
    match name.split_once(".partial-") {
        Some((base, tail)) if is_partial_tail(tail) => (base, true),
        _ => (name, false),
    }
}

fn is_partial_tail(tail: &str) -> bool {
    match tail.split_once('-') {
        Some((pid, seq)) => is_digits(pid) && is_digits(seq),
        None => is_digits(tail),
    }
}

/// Whether `name` is a model key, the name of a `models/<key>/` directory
pub(crate) fn is_model_key(name: &str) -> bool {
    is_hex(name, 20)
}

pub(crate) fn is_hex(s: &str, len: usize) -> bool {
    s.len() == len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// `<key>.ptx` or `<key>.cubin`, or one being written (`<key>.<ext>.<pid>.tmp` or
/// `<key>.<ext>.partial-<pid>[-<seq>]`)
fn is_kernel_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    let Some((key, rest)) = base.split_once('.') else {
        return false;
    };
    let ext_ok = |e: &str| e == "ptx" || e == "cubin";
    if is_partial {
        return is_hex(key, 20) && ext_ok(rest);
    }
    is_hex(key, 20)
        && match rest.split_once('.') {
            None => ext_ok(rest),
            Some((ext, tail)) => ext_ok(ext) && tail.strip_suffix(".tmp").is_some_and(is_digits),
        }
}

fn is_kernel_tmp(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    if is_partial {
        return base
            .split_once('.')
            .is_some_and(|(key, ext)| is_hex(key, 20) && (ext == "ptx" || ext == "cubin"));
    }
    let Some((key, rest)) = name.split_once('.') else {
        return false;
    };
    is_hex(key, 20)
        && rest.split_once('.').is_some_and(|(ext, tail)| {
            (ext == "ptx" || ext == "cubin") && tail.strip_suffix(".tmp").is_some_and(is_digits)
        })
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

/// The known tag of a `Cache::scratch` directory (`<tag>-<pid>-<nanos>-<seq>`), or None for
/// any other name (including unrelated user directories under `tmp/`)
fn scratch_tag(name: &str) -> Option<&str> {
    let mut parts = name.rsplitn(4, '-');
    let numbers = (&mut parts).take(3).all(is_digits);
    if !numbers {
        return None;
    }
    let tag = parts.next()?;
    matches!(
        tag,
        "gen"
            | "model"
            | "runtime"
            | "runtime-stale"
            | "alias"
            | "explain"
            | "postcondition"
            | "clib"
    )
    .then_some(tag)
}

/// A `Cache::scratch` directory, `<tag>-<pid>-<nanos>-<seq>`, with one of warpspec's known
/// scratch tags (including `clib` from releases before the C backend was removed)
pub(crate) fn is_scratch_dir(name: &str) -> bool {
    scratch_tag(name).is_some()
}

fn is_runtime_lock_name(name: &str) -> bool {
    name.strip_prefix(RUNTIME_LOCK_PREFIX)
        .and_then(|n| n.strip_suffix(LOCK_SUFFIX))
        .is_some_and(|h| is_hex(h, 16))
}

/// Tries to take, exclusively and without waiting, every existing lock file releases before the
/// layout coordinate through directly under the cache directory `base` (`build.lock`,
/// `runtime-<hash>.lock`, `code/write.lock`). Returns `Ok(None)` if any is held right now, or
/// `Ok(Some(locks))` holding them until dropped. A symlink, non-directory or special file at a
/// lock or its parent, such as a symlinked `code/`, is foreign and holds no lock, so it is
/// skipped without opening anything behind it
fn try_acquire_legacy_locks(base: &Path) -> std::io::Result<Option<Vec<File>>> {
    let mut rels: Vec<PathBuf> = vec![
        PathBuf::from(BUILD_LOCK),
        Path::new(CODE).join(code_cache::LOCK),
    ];
    if let Ok(entries) = std::fs::read_dir(base) {
        for item in entries.flatten() {
            if let Ok(ft) = item.file_type()
                && FileKind::of(ft) == FileKind::File
                && let Some(name) = item.file_name().to_str()
                && is_runtime_lock_name(name)
            {
                rels.push(PathBuf::from(name));
            }
        }
    }
    let mut held = Vec::new();
    for rel in rels {
        let file = match warpspec_cachefile::open_existing_lock_under(base, &rel)? {
            ExistingLock::Opened(f) => f,
            ExistingLock::Absent | ExistingLock::Foreign => continue,
        };
        match file.try_lock() {
            Ok(()) => held.push(file),
            Err(std::fs::TryLockError::WouldBlock) => return Ok(None),
            Err(std::fs::TryLockError::Error(e)) => return Err(e),
        }
    }
    Ok(Some(held))
}

/// Proof that this process holds the layout's `cache.lock` exclusively, so no process is using
/// anything in the layout or `nvrtc/` beside it until this is dropped. Only [`layout_maintenance`]
/// makes one, and `cache clean` and `cache prune` read or delete under `v1/` only through it
#[derive(Debug)]
pub struct LayoutHold {
    layout: PathBuf,
    _lock: File,
}

impl LayoutHold {
    /// The layout this hold covers, `<cache>/v1`
    pub fn layout(&self) -> &Path {
        &self.layout
    }
}

/// Who may delete from the layout now
#[derive(Debug)]
pub enum LayoutMaintenance {
    /// No process is using the layout, and none can open it until the hold is dropped
    Held(LayoutHold),
    /// A process holds the layout's `cache.lock`, so nothing in it may be deleted
    Busy,
    /// No layout directory exists under the cache directory yet. Nothing under `v1/` may be
    /// read for deletion, as a process could create the layout and start using it at any moment
    Absent,
    /// A symlink, file or special entry stands in place of the layout directory; foreign and
    /// never followed or modified
    Foreign,
}

/// Takes the layout's `cache.lock` exclusively without waiting, for deleting from the layout
/// under the cache directory `base`. The layout and every component to its lock are traversed
/// without following symlinks, and the layout is never created: when it is absent or foreign,
/// the caller deletes nothing in it, while real I/O errors such as `PermissionDenied` are
/// returned
pub fn layout_maintenance(base: &Path) -> std::io::Result<LayoutMaintenance> {
    let layout = Path::new(LAYOUT_DIR);
    match warpspec_cachefile::probe_real_dir_under(base, layout)? {
        warpspec_cachefile::ExistingDir::Real => {}
        warpspec_cachefile::ExistingDir::Absent => return Ok(LayoutMaintenance::Absent),
        warpspec_cachefile::ExistingDir::Foreign => return Ok(LayoutMaintenance::Foreign),
    }
    match try_exclusive(base, &layout.join(IN_USE_LOCK))? {
        Some(lock) => Ok(LayoutMaintenance::Held(LayoutHold {
            layout: base.join(LAYOUT_DIR),
            _lock: lock,
        })),
        None => Ok(LayoutMaintenance::Busy),
    }
}

/// Creates the layout under the cache directory `base` as a check would, so `cache clean` can
/// take its lock before removing `nvrtc/`, which the layout's lock covers
pub fn create_layout(base: &Path) -> std::io::Result<()> {
    warpspec_cachefile::ensure_real_dir_under(base, Path::new(LAYOUT_DIR))
}

/// Who may delete what releases before the layout wrote now
pub enum Maintenance {
    /// No process that takes these locks is using what they cover, and none can start until
    /// this is dropped
    Held(Vec<File>),
    /// A process holds one of the locks, so nothing they cover may be deleted
    Busy,
}

/// Takes, without waiting, every lock a process before the layout could hold on the cache
/// directory `base`: the `cache.lock` unreleased builds held there and the existing legacy locks
/// ([`try_acquire_legacy_locks`]), for `cache clean` and the legacy sweep deleting legacy
/// entries. Releases 0.2 and earlier read a warm tree under no lock at all, which no lock can
/// exclude, so the sweep also leaves an entry alone until it has gone [`LEGACY_GRACE`] unchanged
pub fn legacy_maintenance(base: &Path) -> std::io::Result<Maintenance> {
    let Some(file) = try_exclusive(base, Path::new(IN_USE_LOCK))? else {
        return Ok(Maintenance::Busy);
    };
    let Some(mut locks) = try_acquire_legacy_locks(base)? else {
        return Ok(Maintenance::Busy);
    };
    locks.push(file);
    Ok(Maintenance::Held(locks))
}

/// Opens (creating) the regular lock file at `rel` beneath `root` without following symlinks and
/// takes it exclusively without waiting, None while another process holds it
fn try_exclusive(root: &Path, rel: &Path) -> std::io::Result<Option<File>> {
    let file = warpspec_cachefile::open_or_create_lock_under(root, rel)?;
    match file.try_lock() {
        Ok(()) => Ok(Some(file)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(None),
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
pub(crate) fn hash_bytes(bytes: &[u8]) -> String {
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
        .duration_since(SystemTime::UNIX_EPOCH)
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

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{Cache, CacheLimit, DEFAULT_MAX, MODEL_MARKER, parse_bytes, parse_limit};

    #[test]
    fn legacy_inputs_are_owned_but_never_reused() {
        use crate::cache_cmd::{CleanSelection, Root, clean};

        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().join(super::LAYOUT_DIR));
        let key = "ab".repeat(32);
        let path = cache.root.join(super::INPUTS).join(format!("{key}.json"));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        let legacy = serde_json::json!({
            "warpspec_cache": super::INPUTS_FORMAT,
            "generated": {"digest": "cd".repeat(32), "notes": [], "summary": null}
        });
        std::fs::write(&path, legacy.to_string()).unwrap();
        assert!(cache.recorded(&key).is_none());
        clean(
            &Root::Dir(dir.path().to_owned()),
            &CleanSelection::default().plan(),
        )
        .unwrap();
        assert!(!path.exists());
    }

    /// A dispute lives in the inputs record: a later record of the same inputs keeps it, and
    /// the disputed record is still one warpspec owns, so maintenance evicts it with its model
    #[test]
    fn a_disputed_record_keeps_its_dispute_and_its_owner() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().join("cache"));
        let key = "ab".repeat(32);
        let generated: crate::generator::Generated = serde_json::from_value(serde_json::json!({
            "runner": {"one_worker":null,"invariant_failed":true},
            "digest": "cd".repeat(32),
            "notes": [],
            "summary": null,
        }))
        .unwrap();
        // nothing to dispute before a record
        cache.dispute(&key).unwrap();
        assert!(!cache.disputed(&key));
        assert!(cache.recorded(&key).is_none());
        cache.record(&key, &generated).unwrap();
        assert!(!cache.disputed(&key));
        let (first, _) = cache.recorded(&key).unwrap();
        assert_eq!(first.digest, generated.digest);
        cache.dispute(&key).unwrap();
        assert!(cache.disputed(&key));
        let (again, _) = cache.recorded(&key).unwrap();
        assert_eq!(again, first);
        cache.record(&key, &generated).unwrap();
        assert!(cache.disputed(&key));
        let name = format!("{key}.json");
        let path = cache.root.join(super::INPUTS).join(&name);
        assert!(super::FileFormat::Inputs.owns_path(&name, &path));
        let text = std::fs::read(&path).unwrap();
        assert!(
            text.starts_with(super::INPUTS_HEAD),
            "{}",
            String::from_utf8_lossy(&text)
        );
    }

    /// Checks racing to create one new model directory all get it, stamped, whichever renames
    /// its directory in first, while a directory standing there unstamped is refused by every
    /// one of them and left as it was
    #[test]
    fn racing_creators_of_one_model_directory_all_take_the_winner_s() {
        use std::sync::{Arc, Barrier};
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().join("cache"));
        const WORKERS: usize = 8;
        const KEYS: usize = 150;
        let barrier = Arc::new(Barrier::new(WORKERS));
        let workers: Vec<_> = (0..WORKERS)
            .map(|_| {
                let cache = cache.clone();
                let barrier = Arc::clone(&barrier);
                std::thread::spawn(move || {
                    let mut refused = Vec::new();
                    for n in 0..KEYS {
                        let key = format!("{n:020x}");
                        barrier.wait();
                        if let Err(e) = cache.prepare_model_dir(&cache.model_cache_dir(&key)) {
                            refused.push(format!("{key}: {e}"));
                        }
                    }
                    refused
                })
            })
            .collect();
        let refused: Vec<String> = workers
            .into_iter()
            .flat_map(|w| w.join().unwrap())
            .collect();
        assert_eq!(refused, Vec::<String>::new());
        for n in 0..KEYS {
            let key = format!("{n:020x}");
            assert_eq!(
                std::fs::read_to_string(cache.model_dir(&key).join(MODEL_MARKER)).unwrap(),
                super::model_marker_text(&key)
            );
        }
        // every stage was renamed into place or removed
        let tmp = cache.root.join(super::TMP);
        assert_eq!(std::fs::read_dir(&tmp).unwrap().count(), 0);

        let foreign = "ffffffffffffffffffff";
        let notes = cache.model_dir(foreign).join("notes.txt");
        std::fs::create_dir_all(notes.parent().unwrap()).unwrap();
        std::fs::write(&notes, "mine\n").unwrap();
        let workers: Vec<_> = (0..WORKERS)
            .map(|_| {
                let cache = cache.clone();
                std::thread::spawn(move || {
                    cache
                        .prepare_model_dir(&cache.model_cache_dir(foreign))
                        .unwrap_err()
                        .to_string()
                })
            })
            .collect();
        for w in workers {
            let err = w.join().unwrap();
            assert!(err.contains("missing warpspec model marker"), "{err}");
        }
        assert_eq!(std::fs::read_to_string(&notes).unwrap(), "mine\n");
        let names: Vec<_> = std::fs::read_dir(cache.model_dir(foreign))
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(names, ["notes.txt"]);
    }

    /// The digest is remembered for the file as it is, and a rewrite of the file is hashed
    /// again; a script has none
    #[test]
    fn an_executable_s_digest_is_remembered_until_it_changes() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().join("cache"));
        let exe = dir.path().join("tla-gpu-gen");
        std::fs::write(&exe, b"generator one").unwrap();
        assert!(cache.known_digest(&exe, true).is_none());
        let one = cache.digest(&exe, true).unwrap();
        assert_eq!(
            one,
            "a738335ecd000a6b220df198f739ba0da3a23e8124749c2384fd3d1ac6fcff31"
        );
        assert_eq!(
            cache.known_digest(&exe, true).map(|k| k.digest).as_deref(),
            Some(one.as_str())
        );

        // the same length, so only the file's identity tells the two apart: its inode and
        // change time on Unix, while elsewhere only the modification time could, which a
        // coarse clock may leave unchanged
        std::fs::write(&exe, b"generator two").unwrap();
        #[cfg(unix)]
        assert!(cache.known_digest(&exe, true).is_none());
        let two = "8b955764476ffd9487a715966495f11c70277882af5f7e61df78aca27bf7fd0d";
        #[cfg(unix)]
        assert_eq!(cache.digest(&exe, true).as_deref(), Some(two));

        // with no memo, as on Windows, the digest is hashed up front, so a lookup keyed on it
        // still hits, and nothing is remembered
        let bare = Cache::for_test(dir.path().join("bare"));
        assert_eq!(
            bare.known_digest(&exe, false).map(|k| k.digest).as_deref(),
            Some(two)
        );
        assert_eq!(bare.digest(&exe, false).as_deref(), Some(two));
        assert!(!bare.root.join("digests").exists());

        let script = dir.path().join("launcher");
        std::fs::write(&script, b"#!/bin/sh\nexec tla-gpu-gen \"$@\"\n").unwrap();
        assert_eq!(cache.exe_digest(&script), None);
    }

    #[test]
    fn each_runtime_builds_in_its_own_target_dir() {
        let cache = Cache::for_test(PathBuf::from("/cache"));
        assert_eq!(cache.target_dir("0a1b"), Path::new("/cache/targets/0a1b"));
        assert_ne!(cache.target_dir("0a1b"), cache.target_dir("2c3d"));
    }

    #[test]
    fn default_cap_is_128_mib_and_limits_parse() {
        assert_eq!(DEFAULT_MAX, 128 * 1024 * 1024);
        assert_eq!(parse_limit("0"), Ok(CacheLimit::Bytes(0)));
        assert_eq!(parse_limit("128M"), Ok(CacheLimit::Bytes(128 << 20)));
        assert_eq!(parse_limit("2GiB"), Ok(CacheLimit::Bytes(2 << 30)));
        assert_eq!(parse_limit("unlimited"), Ok(CacheLimit::Unlimited));
        assert_eq!(parse_limit("UNLIMITED"), Ok(CacheLimit::Unlimited));
        assert_eq!(parse_bytes("1_024K"), Ok(1 << 20));
        assert!(parse_limit("").is_err());
        assert!(parse_limit("-1").is_err());
        assert!(parse_limit("5Q").is_err());
        assert!(parse_limit("lots").is_err());
        assert!(parse_limit("99999999999T").is_err());
    }

    /// Cargo 1.100's build directory nests each unit of `build/<crate>/` under its own
    /// `<16-hex>/` with `out/` (a library's `.rlib`, `.rmeta` and `.d`, a build script's binary
    /// or its generated code), `fingerprint/` and `run/`, all of it the runner's own; a foreign
    /// file in a nested `out/` is not
    #[test]
    fn cargo_1_100_nested_build_units_are_the_runner_s() {
        let dir = tempfile::tempdir().unwrap();
        let krate = dir.path().join("serde_core");
        // a library's unit, a build script's, and the unit running it
        let (lib, script, run) = ("53990ab79f2239db", "1f556a046c37a163", "0f394088023f3e87");
        for rel in [
            format!("{lib}/out/libserde_core-{lib}.rlib"),
            format!("{lib}/out/libserde_core-{lib}.rmeta"),
            format!("{lib}/out/serde_core-{lib}.d"),
            format!("{lib}/fingerprint/invoked.timestamp"),
            format!("{lib}/fingerprint/dep-lib-serde_core"),
            format!("{lib}/fingerprint/lib-serde_core"),
            format!("{lib}/fingerprint/lib-serde_core.json"),
            format!("{lib}/fingerprint/output-lib-serde_core"),
            format!("{script}/out/build_script_build"),
            format!("{script}/out/build_script_build.d"),
            format!("{script}/fingerprint/build-script-build-script-build"),
            format!("{script}/fingerprint/build-script-build-script-build.json"),
            format!("{script}/fingerprint/dep-build-script-build-script-build"),
            format!("{script}/fingerprint/output-build-script-build-script-build"),
            format!("{run}/out/private.rs"),
            format!("{run}/fingerprint/run-build-script-build-script-build"),
            format!("{run}/fingerprint/run-build-script-build-script-build.json"),
            format!("{run}/run/invoked.timestamp"),
            format!("{run}/run/root-output"),
            format!("{run}/run/stderr"),
            format!("{run}/run/stdout"),
        ] {
            let path = krate.join(rel);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, "x").unwrap();
        }
        assert!(super::is_build_script_dir(&krate));

        std::fs::write(krate.join(lib).join("out/notes.txt"), "mine").unwrap();
        assert!(!super::is_build_script_dir(&krate));
    }

    #[test]
    fn staged_embedded_tree_recognizes_every_runtime_package() {
        let dir = tempfile::tempdir().unwrap();
        let staged = dir.path().join("runtime-123");
        // every package the runtime tree embeds, as `install` stages it: without the kernels,
        // which only a repository build embeds
        crate::runtime::write_into(&staged).unwrap();
        let _ = std::fs::remove_dir_all(staged.join("kernels"));
        assert!(staged.join("value/src/canon.rs").is_file());
        assert!(super::is_staged_embedded_tree(&staged));
        std::fs::write(staged.join("abi/foreign.txt"), "nope").unwrap();
        assert!(!super::is_staged_embedded_tree(&staged));
    }
}
