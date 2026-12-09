//! `warpspec cache status|clean|prune`: reports, empties and trims the cache `check` fills,
//! through the layout `cache.rs` owns
//!
//! An entry is one child of an area's top-level directory (`models/<key>/`, `inputs/<key>.json`,
//! `targets/<hash>/`, `nvrtc/<release>/`, ...) or a top-level file such as a lock, either in the
//! lock-coordinated layout `v1/` ([`Layout::Current`], with `nvrtc/` beside it) or directly
//! under the cache directory, where releases before the layout wrote ([`Layout::Legacy`]). Only
//! an entry named as warpspec names it belongs to an area (`cache::child_area`); anything else,
//! such as a user's file under `models/`, a symlink, or a directory `--cache-dir` named by
//! mistake, is `other`, which `clean` and `prune` never delete, as they never delete locks or
//! `nvrtc/` (unless `--nvrtc` / `--all` is passed to `clean`). Both `clean` and `prune` take the
//! layout's in-use lock exclusively first, and refuse while any check holds it. `prune` covers
//! only the layout; `clean` also removes legacy entries once no lock an older process could hold
//! is held, as releases 0.2 and earlier read warm trees under no lock at all. A check that wrote
//! to the cache removes the legacy entries `clean --legacy` would under the same locks, but only
//! those unchanged for [`cache::LEGACY_GRACE`] ([`sweep_legacy`]).
//!
//! An entry's size is the apparent size of every file under it, without following symlinks,
//! and its time is the newest modification time of a file under it. A check writes `source.txt`
//! in the model directory it uses and refreshes its time once an hour on warm hits, so a model
//! entry's time reflects when a check last used it without churning inodes on warm hits

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::Serialize;

use crate::cache::evict::Rank;
use crate::cache::{
    self, ActiveVersions, Area, CacheLimit, CachePolicy, FileKind, LayoutHold, LayoutMaintenance,
    Maintenance, Retention,
};

pub use crate::cache::parse_bytes;

/// The cache root as the commands find it: absent, or a directory. A path that exists as
/// anything else, or a symlink to nothing, is refused when parsed
#[derive(Clone, Debug)]
pub enum Root {
    Missing(PathBuf),
    Dir(PathBuf),
}

impl Root {
    pub fn open(path: PathBuf) -> Result<Self, String> {
        match std::fs::metadata(&path) {
            Ok(m) if m.is_dir() => Ok(Self::Dir(path)),
            Ok(_) => Err(format!(
                "the cache directory {} is not a directory",
                path.display()
            )),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if std::fs::symlink_metadata(&path).is_ok() {
                    Err(format!(
                        "the cache directory {} is a symlink to nothing",
                        path.display()
                    ))
                } else {
                    Ok(Self::Missing(path))
                }
            }
            Err(e) => Err(format!("read {}: {e}", path.display())),
        }
    }

    pub fn path(&self) -> &Path {
        match self {
            Self::Missing(p) | Self::Dir(p) => p,
        }
    }

    fn exists(&self) -> bool {
        matches!(self, Self::Dir(_))
    }
}

/// `path` for a report, which a path that is not UTF-8 must not stop
fn shown(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

/// Which writers an entry of the cache belongs to
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Layout {
    /// In the lock-coordinated layout `v1/`, `nvrtc/` beside it, or foreign
    Current,
    /// Written directly under the cache directory by a release before the layout, which takes
    /// no `cache.lock`; never trimmed or pruned, removed only by `cache clean` and the legacy
    /// sweep after a check
    Legacy,
}

/// One entry of the cache
#[derive(Clone, Debug)]
pub struct Entry {
    pub area: Area,
    pub layout: Layout,
    /// The top-level name it is under, or is
    pub top: String,
    pub path: PathBuf,
    pub bytes: u64,
    pub files: u64,
    /// The newest modification time under the entry, None when none could be read
    pub modified: Option<SystemTime>,
}

/// Every entry under `root`, its layout's included, sorted by path; none when `root` is missing
pub fn scan(root: &Root) -> io::Result<Vec<Entry>> {
    scan_with(root, LayoutScan::Report)
}

/// How a scan reads the layout and `nvrtc/` beside it, which the layout's `cache.lock` covers
#[derive(Clone, Copy)]
enum LayoutScan<'a> {
    /// Reads them to report, deleting nothing (`cache status`)
    Report,
    /// Reads them for deletion under the exclusive hold, only the layout the hold covers
    Held(&'a LayoutHold),
    /// Reads them not at all: a deletion without the hold, as when there was no layout to lock,
    /// leaves them alone, since a check may create the layout and use it at any moment
    Excluded,
}

impl LayoutScan<'_> {
    /// Whether the scan reads `path`, the layout or `nvrtc/` under the cache directory
    fn reads(self, path: &Path, top: &str) -> bool {
        match self {
            Self::Report => true,
            Self::Held(hold) => top == cache::NVRTC || hold.layout() == path,
            Self::Excluded => false,
        }
    }
}

fn scan_with(root: &Root, layout: LayoutScan) -> io::Result<Vec<Entry>> {
    let Root::Dir(dir) = root else {
        return Ok(Vec::new());
    };
    let mut entries = Vec::new();
    scan_level(dir, Level::Base, layout, &mut entries)?;
    entries.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(entries)
}

/// Which directory a scan is reading: the cache directory or its layout
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    Base,
    Layout,
}

impl Level {
    /// The area whose top-level directory is `top` at this level: `nvrtc/` belongs beside the
    /// layout, and the layout directory itself is no area's
    fn area_of_dir(self, top: &str) -> Option<Area> {
        match (self, top) {
            (Self::Layout, cache::NVRTC) => None,
            _ => Area::of_dir(top),
        }
    }

    /// The layout an entry of `area` under the top-level name `top` belongs to
    fn layout(self, top: &str, area: Area) -> Layout {
        match self {
            Self::Base if top != cache::NVRTC && area != Area::Other => Layout::Legacy,
            Self::Base | Self::Layout => Layout::Current,
        }
    }
}

fn scan_level(
    dir: &Path,
    level: Level,
    layout: LayoutScan,
    entries: &mut Vec<Entry>,
) -> io::Result<()> {
    for item in std::fs::read_dir(dir)? {
        let item = item?;
        let top = item.file_name().to_string_lossy().into_owned();
        let path = item.path();
        let covered = level == Level::Base && (top == cache::LAYOUT_DIR || top == cache::NVRTC);
        if covered && !layout.reads(&path, &top) {
            continue;
        }
        // not followed: a symlink is one entry of its own
        let kind = FileKind::of(item.file_type()?);
        let push = |entries: &mut Vec<Entry>, area: Area, top: String, path: PathBuf| {
            let layout = level.layout(&top, area);
            entries.push(entry(area, layout, top, path));
        };
        match (kind, level.area_of_dir(&top)) {
            // the layout is read as the cache directory is, and only as a real directory
            (FileKind::Dir, _) if level == Level::Base && top == cache::LAYOUT_DIR => {
                match scan_level(&path, Level::Layout, layout, entries) {
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    res => res?,
                }
            }
            // legacy `target/` is classified atomically as one build unit when it carries
            // warpspec ownership evidence, else kept whole as `other`
            (FileKind::Dir, Some(_)) if top == cache::LEGACY_TARGET => {
                let area = if cache::is_legacy_target(dir, &path) {
                    Area::Build
                } else {
                    Area::Other
                };
                push(entries, area, top, path);
            }
            // an area directory holds one entry per child
            (FileKind::Dir, Some(_)) => {
                let children = match std::fs::read_dir(&path) {
                    Ok(rd) => rd,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                    Err(e) => return Err(e),
                };
                for child in children {
                    let child = match child {
                        Ok(c) => c,
                        Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(e),
                    };
                    let name = child.file_name().to_string_lossy().into_owned();
                    let child_kind = match child.file_type() {
                        Ok(ft) => FileKind::of(ft),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(e),
                    };
                    let child_path = child.path();
                    let area = match level {
                        Level::Layout => cache::child_area(&top, &name, child_kind, &child_path),
                        Level::Base => {
                            cache::legacy_child_area(&top, &name, child_kind, &child_path)
                        }
                    };
                    push(entries, area, top.clone(), child_path);
                }
            }
            (FileKind::Dir, None) => push(entries, Area::Other, top, path),
            (FileKind::File, _) => {
                let area = Area::of_file(&top);
                push(entries, area, top, path);
            }
            (FileKind::Special, _) => push(entries, Area::Other, top, path),
        }
    }
    Ok(())
}

/// The layout under the cache directory `dir` when it exists as a real, readable directory,
/// which a `prune --dry-run` reports on without holding it; real I/O errors such as
/// `PermissionDenied` are returned rather than treated as an absent layout
fn layout_dir(dir: &Path) -> io::Result<Option<PathBuf>> {
    match warpspec_cachefile::probe_real_dir_under(dir, Path::new(cache::LAYOUT_DIR))? {
        warpspec_cachefile::ExistingDir::Real => Ok(Some(dir.join(cache::LAYOUT_DIR))),
        warpspec_cachefile::ExistingDir::Absent | warpspec_cachefile::ExistingDir::Foreign => {
            Ok(None)
        }
    }
}

fn entry(area: Area, layout: Layout, top: String, path: PathBuf) -> Entry {
    let metrics = cache::evict::measure_entry(&path);
    Entry {
        area,
        layout,
        top,
        path,
        bytes: metrics.bytes,
        files: metrics.files,
        modified: metrics.modified,
    }
}

impl From<cache::evict::ManagedEntry> for Entry {
    fn from(e: cache::evict::ManagedEntry) -> Self {
        Self {
            area: e.area,
            layout: Layout::Current,
            top: e.top.to_string(),
            path: e.path,
            bytes: e.metrics.bytes,
            files: e.metrics.files,
            modified: e.metrics.modified,
        }
    }
}

/// Whether `e` is a generated model of the layout, `v1/models/<key>/`
fn is_model(e: &Entry) -> bool {
    e.layout == Layout::Current && e.area == Area::Models && e.top == cache::MODELS
}

/// A time as seconds since the epoch and in RFC 3339 UTC
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Stamp {
    pub unix: u64,
    pub utc: String,
}

impl Stamp {
    pub fn of(t: SystemTime) -> Self {
        let unix = t.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
        Self {
            unix,
            utc: utc(unix),
        }
    }
}

/// `secs` since the epoch as `YYYY-MM-DDTHH:MM:SSZ`
pub fn utc(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    // Howard Hinnant's civil_from_days
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

/// `bytes` for a person: `0 B`, `512 B`, `1.5 KiB`, `2.0 GiB`
pub fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["KiB", "MiB", "GiB", "TiB", "PiB"];
    if bytes < 1024 {
        return format!("{bytes} B");
    }
    let mut v = bytes as f64 / 1024.0;
    let mut unit = 0;
    while v >= 1024.0 && unit + 1 < UNITS.len() {
        v /= 1024.0;
        unit += 1;
    }
    format!("{v:.1} {}", UNITS[unit])
}

/// `warpspec cache prune --max-age`: whole days, as a duration that fits
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaxAge {
    pub days: u64,
    pub age: Duration,
}

pub fn parse_days(s: &str) -> Result<MaxAge, String> {
    let days: u64 = s
        .trim()
        .parse()
        .map_err(|_| format!("{s:?} is not a whole number of days"))?;
    let secs = days
        .checked_mul(86_400)
        .ok_or_else(|| format!("{s:?} days is too long"))?;
    Ok(MaxAge {
        days,
        age: Duration::from_secs(secs),
    })
}

/// Configured cap state reported by `warpspec cache status`
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum CapStatus {
    Bounded { bytes: u64 },
    Unlimited,
    Invalid { error: String },
}

impl CapStatus {
    fn from_result(res: Result<CacheLimit, String>) -> Self {
        match res {
            Ok(CacheLimit::Bytes(bytes)) => Self::Bounded { bytes },
            Ok(CacheLimit::Unlimited) => Self::Unlimited,
            Err(error) => Self::Invalid { error },
        }
    }

    fn bytes(&self) -> Option<u64> {
        match self {
            Self::Bounded { bytes } => Some(*bytes),
            Self::Unlimited | Self::Invalid { .. } => None,
        }
    }
}

#[derive(Debug, Serialize)]
pub struct AreaStatus {
    pub name: &'static str,
    /// Whether this area counts toward the managed cache cap and is subject to auto-eviction
    pub managed: bool,
    /// The top-level directories (or files) its entries are in
    pub dirs: Vec<String>,
    pub bytes: u64,
    pub files: u64,
    pub entries: u64,
}

#[derive(Debug, Serialize)]
pub struct Status {
    pub cache_dir: String,
    /// The lock-coordinated layout, `<cache_dir>/v1`, which holds every managed area
    pub layout_dir: String,
    pub exists: bool,
    pub total_bytes: u64,
    /// Bytes across all managed (auto-evictable) areas of the layout
    pub managed_bytes: u64,
    /// Bytes across non-evicted areas (`nvrtc/`, `tmp/`, `spill/`, locks, foreign files)
    pub non_evicted_bytes: u64,
    /// Bytes releases before the layout wrote directly under the cache directory, which no
    /// trim or prune removes, only `cache clean` and the legacy sweep after a check that wrote;
    /// `total_bytes` is managed, non-evicted and legacy bytes together
    pub legacy_bytes: u64,
    /// Days a legacy entry must go unchanged before the sweep after a check removes it
    pub legacy_grace_days: u64,
    /// Legacy bytes past the grace period, which the next sweep removes unless an older
    /// warpspec holds one of its locks then
    pub legacy_expired_bytes: u64,
    /// When the last legacy entry still within the grace period passes it, None when none is
    pub legacy_fresh_until: Option<Stamp>,
    /// Bytes of downloaded NVRTC (`nvrtc/`), which auto-eviction and `prune` never remove
    pub nvrtc_bytes: u64,
    pub total_files: u64,
    pub entries: u64,
    pub models: u64,
    /// Configured total managed cache cap in bytes (`WARPSPEC_CACHE_MAX`, default 128 MiB),
    /// None when set to `unlimited` or invalid
    pub max_bytes: Option<u64>,
    /// Full state of the configured total managed cache cap
    pub cap: CapStatus,
    /// Effective compiled-code budget (`code/`), None when unlimited or invalid
    pub code_max_bytes: Option<u64>,
    /// Explicit `WARPSPEC_CODE_CACHE_MAX` setting when present in the environment
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code_cap: Option<CapStatus>,
    pub oldest: Option<Stamp>,
    pub newest: Option<Stamp>,
    /// The layout's areas, with `nvrtc/` and anything foreign under the cache directory
    pub areas: Vec<AreaStatus>,
    /// The areas of what releases before the layout wrote, none of them managed
    pub legacy_areas: Vec<AreaStatus>,
}

/// What the cache at `root` holds, derived from a single measured traversal so total,
/// per-area, managed and non-evicted counters always agree within one response
pub fn status(root: &Root) -> io::Result<Status> {
    let entries = scan(root)?;
    let mut by_area: BTreeMap<Area, (u64, u64, u64, BTreeSet<String>)> = BTreeMap::new();
    let mut legacy_by_area: BTreeMap<Area, (u64, u64, u64, BTreeSet<String>)> = BTreeMap::new();
    let mut managed_bytes = 0u64;
    let mut non_evicted_bytes = 0u64;
    let mut legacy_bytes = 0u64;
    let mut legacy_expired_bytes = 0u64;
    let mut legacy_fresh_until: Option<SystemTime> = None;
    let legacy_plan = legacy_plan();
    let now = SystemTime::now();
    let mut nvrtc_bytes = 0u64;
    for e in &entries {
        let table = match e.layout {
            Layout::Current => &mut by_area,
            Layout::Legacy => &mut legacy_by_area,
        };
        let a = table.entry(e.area).or_default();
        a.0 = a.0.saturating_add(e.bytes);
        a.1 = a.1.saturating_add(e.files);
        a.2 = a.2.saturating_add(1);
        let top = if e.area == Area::Locks && e.top.starts_with("runtime-") {
            cache::RUNTIME_LOCKS.to_string()
        } else {
            e.top.clone()
        };
        a.3.insert(top);
        if e.layout == Layout::Legacy {
            legacy_bytes = legacy_bytes.saturating_add(e.bytes);
            if legacy_plan.selects(e) {
                match LegacyAge::of(e.modified, now, cache::LEGACY_GRACE) {
                    LegacyAge::Expired => {
                        legacy_expired_bytes = legacy_expired_bytes.saturating_add(e.bytes);
                    }
                    LegacyAge::FreshUntil(t) => {
                        legacy_fresh_until = Some(legacy_fresh_until.map_or(t, |u| u.max(t)));
                    }
                    LegacyAge::Unknown => {}
                }
            }
        } else if e.area.is_managed() {
            managed_bytes = managed_bytes.saturating_add(e.bytes);
        } else {
            non_evicted_bytes = non_evicted_bytes.saturating_add(e.bytes);
            if e.area == Area::Nvrtc {
                nvrtc_bytes = nvrtc_bytes.saturating_add(e.bytes);
            }
        }
    }
    let total_res = CachePolicy::resolve_total(None);
    let code_res = CachePolicy::resolve_code();
    let cap = CapStatus::from_result(total_res.clone());
    let max_bytes = cap.bytes();
    let code_cap = match &code_res {
        Ok(Some(limit)) => Some(CapStatus::from_result(Ok(*limit))),
        Ok(None) => None,
        Err(error) => Some(CapStatus::Invalid {
            error: error.clone(),
        }),
    };
    let code_max_bytes = match (total_res, code_res) {
        (Ok(total), Ok(code)) => CachePolicy { total, code }.effective_code_bytes(),
        _ => None,
    };
    let times = entries.iter().filter_map(|e| e.modified);
    let areas = |mut table: BTreeMap<Area, (u64, u64, u64, BTreeSet<String>)>, managed: bool| {
        Area::ALL
            .iter()
            .filter_map(|a| {
                let (bytes, files, entries, dirs) = table.remove(a)?;
                Some(AreaStatus {
                    name: a.name(),
                    managed: managed && a.is_managed(),
                    dirs: dirs.into_iter().collect(),
                    bytes,
                    files,
                    entries,
                })
            })
            .collect()
    };
    Ok(Status {
        cache_dir: shown(root.path()),
        layout_dir: shown(&root.path().join(cache::LAYOUT_DIR)),
        exists: root.exists(),
        total_bytes: entries
            .iter()
            .fold(0u64, |acc, e| acc.saturating_add(e.bytes)),
        managed_bytes,
        non_evicted_bytes,
        legacy_bytes,
        legacy_grace_days: cache::LEGACY_GRACE.as_secs() / 86_400,
        legacy_expired_bytes,
        legacy_fresh_until: legacy_fresh_until.map(Stamp::of),
        nvrtc_bytes,
        total_files: entries
            .iter()
            .fold(0u64, |acc, e| acc.saturating_add(e.files)),
        entries: entries.len() as u64,
        models: entries.iter().filter(|e| is_model(e)).count() as u64,
        max_bytes,
        cap,
        code_max_bytes,
        code_cap,
        oldest: times.clone().min().map(Stamp::of),
        newest: times.max().map(Stamp::of),
        areas: areas(by_area, true),
        legacy_areas: areas(legacy_by_area, false),
    })
}

pub fn print_status(s: &Status) {
    println!("cache directory: {}", s.cache_dir);
    let cap_text = match &s.cap {
        CapStatus::Bounded { bytes } => format!("{} cap ({})", human_bytes(*bytes), cache::ENV_MAX),
        CapStatus::Unlimited => format!("unlimited ({})", cache::ENV_MAX),
        CapStatus::Invalid { error } => format!("invalid ({error})"),
    };
    if !s.exists {
        println!("  (does not exist yet; `warpspec check` creates it)");
        println!("managed cache cap: {cap_text}");
        return;
    }
    println!(
        "total: {} in {} files, {} entries ({} models)",
        human_bytes(s.total_bytes),
        s.total_files,
        s.entries,
        s.models
    );
    println!("managed: {} / {cap_text}", human_bytes(s.managed_bytes));
    if let Some(code_cap) = &s.code_cap {
        let desc = match code_cap {
            CapStatus::Bounded { bytes: 0 } => "off (0)".to_string(),
            CapStatus::Bounded { bytes } => human_bytes(*bytes),
            CapStatus::Unlimited => "unlimited".to_string(),
            CapStatus::Invalid { error } => format!("invalid ({error})"),
        };
        println!(
            "compiled code cap ({}): {desc}",
            crate::zero_rustc::code_cache::ENV_MAX
        );
    }
    println!(
        "non-evicted: {} (nvrtc: {}, never evicted)",
        human_bytes(s.non_evicted_bytes),
        human_bytes(s.nvrtc_bytes)
    );
    // lock files older releases left stay after their entries go, and are not worth a line
    if s.legacy_areas.iter().any(|a| a.name != Area::Locks.name()) {
        let pending = match &s.legacy_fresh_until {
            Some(until) => format!(
                "{} unchanged that long now, the rest after {}",
                human_bytes(s.legacy_expired_bytes),
                until.utc
            ),
            None => format!(
                "{} unchanged that long now",
                human_bytes(s.legacy_expired_bytes)
            ),
        };
        println!(
            "legacy: {} written by releases before {}; a check that writes to the cache \
             removes entries unchanged for {} days while no older warpspec holds a cache lock \
             ({pending}); `warpspec cache clean --legacy` removes it now",
            human_bytes(s.legacy_bytes),
            s.layout_dir,
            s.legacy_grace_days
        );
    }
    let stamp = |t: &Option<Stamp>| t.as_ref().map_or("-", |t| t.utc.as_str()).to_string();
    println!("oldest entry: {}", stamp(&s.oldest));
    println!("newest entry: {}", stamp(&s.newest));
    for a in &s.areas {
        let tag = if a.managed {
            "managed"
        } else {
            "never evicted"
        };
        println!(
            "  {:<8} {:>10}  {:>6} entries ({}) [{tag}]",
            a.name,
            human_bytes(a.bytes),
            a.entries,
            a.dirs.join(", ")
        );
    }
    for a in &s.legacy_areas {
        println!(
            "  {:<8} {:>10}  {:>6} entries ({}) [legacy]",
            a.name,
            human_bytes(a.bytes),
            a.entries,
            a.dirs.join(", ")
        );
    }
}

/// What `warpspec cache clean` removes
#[derive(Clone, Copy, Debug, Default)]
pub struct CleanSelection {
    pub models: bool,
    pub code: bool,
    pub target: bool,
    pub nvrtc: bool,
    /// Only what releases before the layout wrote
    pub legacy: bool,
    pub all: bool,
}

/// The entries `warpspec cache clean` removes: those of `areas`, in both layouts or, with
/// `legacy_only`, only what releases before the layout wrote
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CleanPlan {
    pub areas: Vec<Area>,
    pub legacy_only: bool,
}

impl CleanPlan {
    fn selects(&self, e: &Entry) -> bool {
        self.areas.contains(&e.area) && (!self.legacy_only || e.layout == Layout::Legacy)
    }
}

impl CleanSelection {
    /// The areas, and whether only legacy entries of them are removed
    pub fn plan(self) -> CleanPlan {
        CleanPlan {
            areas: self.areas(),
            legacy_only: self.legacy,
        }
    }

    /// With `--all`, every area warpspec writes; with any of `--models`, `--code`, `--target`
    /// and `--nvrtc`, only those; with none, every area but the downloaded NVRTC. Locks and
    /// `other` entries are in none
    pub fn areas(self) -> Vec<Area> {
        let everything = [
            Area::Models,
            Area::Code,
            Area::Build,
            Area::Runtime,
            Area::Kernels,
            Area::Digests,
            Area::Nvrtc,
            Area::Scratch,
        ];
        if self.all {
            return everything.to_vec();
        }
        if self.models || self.code || self.target || self.nvrtc {
            return [
                (self.models, Area::Models),
                (self.code, Area::Code),
                (self.target, Area::Build),
                (self.nvrtc, Area::Nvrtc),
            ]
            .into_iter()
            .filter_map(|(on, a)| on.then_some(a))
            .collect();
        }
        everything
            .into_iter()
            .filter(|a| *a != Area::Nvrtc)
            .collect()
    }
}

#[derive(Debug, Serialize)]
pub struct Removed {
    pub path: String,
    pub area: &'static str,
    pub bytes: u64,
    /// When the entry was last modified (for a model, last used)
    pub last_used: Option<Stamp>,
}

impl Removed {
    fn of(e: &Entry) -> Self {
        Self {
            path: shown(&e.path),
            area: e.area.name(),
            bytes: e.bytes,
            last_used: e.modified.map(Stamp::of),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct Failed {
    pub path: String,
    pub error: String,
}

#[derive(Debug, Serialize)]
pub struct Clean {
    pub cache_dir: String,
    pub exists: bool,
    pub areas: Vec<&'static str>,
    /// Whether only what releases before the layout wrote was cleaned
    pub legacy_only: bool,
    /// Why nothing, or not every area, was cleaned: a check using the cache, an older
    /// release's build or runtime install, or an NVRTC install in progress
    pub refused: Option<String>,
    pub removed: Vec<Removed>,
    pub removed_count: u64,
    pub freed_bytes: u64,
    pub failed: Vec<Failed>,
}

impl Clean {
    pub fn complete(&self) -> bool {
        self.refused.is_none() && self.failed.is_empty()
    }
}

const BUSY: &str = "a warpspec process is using the cache; run this again once it finishes";
const LEGACY_BUSY: &str = "an older warpspec is building or installing in the cache, so what \
     releases before the layout wrote was kept; run this again once it finishes";

/// Removes the entries `plan` selects from the cache at `root`, which may be missing
///
/// Legacy entries are removed only while every lock an older process could hold is free
/// ([`cache::legacy_maintenance`]). Releases 0.2 and earlier read a warm tree under no lock,
/// so stop them before cleaning what they wrote
pub fn clean(root: &Root, plan: &CleanPlan) -> io::Result<Clean> {
    clean_with(root, plan, || {})
}

/// [`clean`], calling `locked` once it has taken, or found it cannot take, the layout's lock and
/// before it reads anything to delete, where a test runs another process's work
fn clean_with(root: &Root, plan: &CleanPlan, locked: impl FnOnce()) -> io::Result<Clean> {
    let mut out = Clean {
        cache_dir: shown(root.path()),
        exists: root.exists(),
        areas: plan.areas.iter().map(|a| a.name()).collect(),
        legacy_only: plan.legacy_only,
        refused: None,
        removed: Vec::new(),
        removed_count: 0,
        freed_bytes: 0,
        failed: Vec::new(),
    };
    let Root::Dir(dir) = root else {
        return Ok(out);
    };
    // the layout's lock covers `nvrtc/` too, which checks in the layout load, so nothing in
    // either is read for deletion without it. With no layout there is nothing in it to
    // delete, and a check could create it at any moment, so it is never scanned then; to
    // remove `nvrtc/` the layout is created as a check would create it, and locked
    let mut plan = plan.clone();
    let wants_nvrtc = !plan.legacy_only
        && plan.areas.contains(&Area::Nvrtc)
        && std::fs::symlink_metadata(dir.join(cache::NVRTC)).is_ok_and(|m| m.is_dir());
    if wants_nvrtc {
        let _ = cache::create_layout(dir);
    }
    let hold = if plan.legacy_only {
        None
    } else {
        match cache::layout_maintenance(dir)? {
            LayoutMaintenance::Held(hold) => Some(hold),
            LayoutMaintenance::Busy => {
                out.refused = Some(BUSY.to_string());
                return Ok(out);
            }
            LayoutMaintenance::Absent | LayoutMaintenance::Foreign => {
                if wants_nvrtc {
                    out.refused = Some(format!(
                        "{} is not a real directory, so nvrtc/, which its lock covers, was kept",
                        dir.join(cache::LAYOUT_DIR).display()
                    ));
                }
                None
            }
        }
    };
    locked();
    let scan = hold.as_ref().map_or(LayoutScan::Excluded, LayoutScan::Held);
    let mut _held = Vec::new();
    let entries: Vec<Entry> = scan_with(root, scan)?
        .into_iter()
        .filter(|e| plan.selects(e))
        .collect();
    let mut legacy = entries.iter().any(|e| e.layout == Layout::Legacy);
    if legacy {
        match cache::legacy_maintenance(dir)? {
            Maintenance::Held(f) => _held.push(f),
            Maintenance::Busy => {
                legacy = false;
                out.refused = Some(LEGACY_BUSY.to_string());
            }
        }
    }
    // an install renames into nvrtc/ under its own lock, which a process that did not
    // locate the cache could hold
    let mut _nvrtc = None;
    if plan.areas.contains(&Area::Nvrtc) && hold.is_some() {
        match nvrtc_lock(dir)? {
            Some(Maintenance::Busy) => {
                plan.areas.retain(|a| *a != Area::Nvrtc);
                out.refused = Some("an NVRTC install is in progress, so nvrtc/ was kept".into());
            }
            held => _nvrtc = held,
        }
    }
    // an entry of the layout or `nvrtc/` was scanned only under the hold
    let removing = |e: &Entry| {
        plan.selects(e)
            && match e.layout {
                Layout::Legacy => legacy,
                Layout::Current => hold.is_some(),
            }
    };
    for e in entries.iter().filter(|e| removing(e)) {
        remove(e, &mut out.removed, &mut out.failed);
    }
    // the area directories go too once nothing else is left in them (never removing a symlink)
    let nvrtc = hold.is_some() && plan.areas.contains(&Area::Nvrtc);
    let mut parents: Vec<(&Path, Level)> = Vec::new();
    if let Some(hold) = &hold {
        parents.push((hold.layout(), Level::Layout));
    }
    if legacy || nvrtc {
        parents.push((dir, Level::Base));
    }
    for (parent, level) in parents {
        for top in plan.areas.iter().flat_map(|a| a.dirs()) {
            let ours = match level {
                Level::Layout => top != cache::NVRTC,
                Level::Base => (top == cache::NVRTC && nvrtc) || (top != cache::NVRTC && legacy),
            };
            if ours {
                remove_if_empty_dir(&parent.join(top));
            }
        }
    }
    out.removed_count = out.removed.len() as u64;
    out.freed_bytes = out
        .removed
        .iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.bytes));
    Ok(out)
}

/// Removes `path` when it is a real directory with nothing left in it, never a symlink
fn remove_if_empty_dir(path: &Path) {
    if std::fs::symlink_metadata(path).is_ok_and(|m| m.is_dir()) {
        let _ = std::fs::remove_dir(path);
    }
}

/// Where a legacy entry stands against the grace period the automatic sweep waits out
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LegacyAge {
    /// Nothing under it has changed for the grace period, so the next sweep removes it
    Expired,
    /// Something under it changed within the grace period, so the sweep keeps it until then
    FreshUntil(SystemTime),
    /// No modification time could be read, so only `cache clean --legacy` removes it
    Unknown,
}

impl LegacyAge {
    /// The age of an entry whose newest modification time is `modified`, at `now`. A time in
    /// the future counts from itself, so a skewed clock keeps an entry rather than expire it
    pub fn of(modified: Option<SystemTime>, now: SystemTime, grace: Duration) -> Self {
        let Some(modified) = modified else {
            return Self::Unknown;
        };
        match modified.checked_add(grace) {
            Some(until) if until <= now => Self::Expired,
            Some(until) => Self::FreshUntil(until),
            None => Self::Unknown,
        }
    }
}

/// The legacy entries the automatic sweep and `cache clean --legacy` consider: every area but
/// the downloaded NVRTC, which is never legacy, and never locks or foreign entries
fn legacy_plan() -> CleanPlan {
    CleanSelection {
        legacy: true,
        ..CleanSelection::default()
    }
    .plan()
}

/// What one automatic sweep of legacy entries did. Nothing here fails a check: the sweep runs
/// after the check's result is final, and an entry it could not remove waits for a later sweep
#[derive(Debug, PartialEq, Eq)]
pub enum LegacySweep {
    /// No legacy entry had passed the grace period, so no lock was taken and nothing removed
    NothingDue,
    /// An older release (or another sweep) held one of the locks legacy entries are removed
    /// under, so nothing was removed
    Busy,
    /// Reading the cache directory or taking a lock failed, so nothing was removed
    Unreadable(io::ErrorKind),
    /// The expired entries were removed, but for `failed` of them
    Swept {
        removed: u64,
        freed_bytes: u64,
        failed: u64,
    },
}

/// Removes the legacy entries directly under the cache directory `base` that have gone `grace`
/// unchanged at `now` ([`LegacyAge::Expired`]), the same entries `cache clean --legacy` would,
/// while it holds every lock a release before the layout builds or installs under
/// ([`cache::legacy_maintenance`]). It reads nothing in the layout or `nvrtc/`, and takes no
/// lock unless an entry has expired
///
/// Ages are the newest modification time under an entry, as `cache status` and eviction use.
/// Access times are not, since warpspec's own classification reads files such as `.complete`,
/// which would keep every entry it looked at fresh
pub fn sweep_legacy(base: &Path, now: SystemTime, grace: Duration) -> LegacySweep {
    sweep_legacy_with(base, now, grace, || {})
}

/// [`sweep_legacy`], calling `locked` once it holds the legacy locks and before it scans again,
/// where a test runs another process's work
fn sweep_legacy_with(
    base: &Path,
    now: SystemTime,
    grace: Duration,
    locked: impl FnOnce(),
) -> LegacySweep {
    let root = Root::Dir(base.to_path_buf());
    let plan = legacy_plan();
    let due = |e: &Entry| {
        e.layout == Layout::Legacy
            && plan.selects(e)
            && LegacyAge::of(e.modified, now, grace) == LegacyAge::Expired
    };
    match scan_with(&root, LayoutScan::Excluded) {
        Ok(entries) if entries.iter().any(due) => {}
        Ok(_) => return LegacySweep::NothingDue,
        Err(e) => return LegacySweep::Unreadable(e.kind()),
    }
    let _held = match cache::legacy_maintenance(base) {
        Ok(Maintenance::Held(locks)) => locks,
        Ok(Maintenance::Busy) => return LegacySweep::Busy,
        Err(e) => return LegacySweep::Unreadable(e.kind()),
    };
    locked();
    // an older release may have written since the first scan, so ages are read again under
    // the locks it writes under
    let entries = match scan_with(&root, LayoutScan::Excluded) {
        Ok(entries) => entries,
        Err(e) => return LegacySweep::Unreadable(e.kind()),
    };
    let mut removed = Vec::new();
    let mut failed = Vec::new();
    for e in entries.iter().filter(|e| due(e)) {
        remove(e, &mut removed, &mut failed);
    }
    if !removed.is_empty() {
        for top in plan.areas.iter().flat_map(|a| a.dirs()) {
            if top != cache::NVRTC {
                remove_if_empty_dir(&base.join(top));
            }
        }
    }
    LegacySweep::Swept {
        removed: removed.len() as u64,
        freed_bytes: removed
            .iter()
            .fold(0u64, |acc, r| acc.saturating_add(r.bytes)),
        failed: failed.len() as u64,
    }
}

/// `nvrtc/install.lock` taken without waiting, when `nvrtc/` exists as a real directory
fn nvrtc_lock(dir: &Path) -> io::Result<Option<Maintenance>> {
    match warpspec_cachefile::probe_real_dir_under(dir, Path::new(cache::NVRTC))? {
        warpspec_cachefile::ExistingDir::Real => {}
        warpspec_cachefile::ExistingDir::Absent | warpspec_cachefile::ExistingDir::Foreign => {
            return Ok(None);
        }
    }
    let rel = Path::new(cache::NVRTC).join(cache::NVRTC_INSTALL_LOCK);
    let file = warpspec_cachefile::open_or_create_lock_under(dir, &rel)?;
    match file.try_lock() {
        Ok(()) => Ok(Some(Maintenance::Held(vec![file]))),
        Err(std::fs::TryLockError::WouldBlock) => Ok(Some(Maintenance::Busy)),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
    }
}

fn remove(e: &Entry, removed: &mut Vec<Removed>, failed: &mut Vec<Failed>) -> bool {
    debug_assert!(!matches!(e.area, Area::Locks | Area::Other));
    let res = match std::fs::symlink_metadata(&e.path) {
        Ok(m) if m.is_symlink() => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "refusing to remove a symlink",
        )),
        Ok(m) if m.is_dir() => std::fs::remove_dir_all(&e.path),
        Ok(m) if m.is_file() => std::fs::remove_file(&e.path),
        Ok(_) => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "refusing to remove a non-regular file",
        )),
        Err(err) => Err(err),
    };
    match res {
        Ok(()) => {
            removed.push(Removed::of(e));
            true
        }
        Err(err) => {
            failed.push(Failed {
                path: shown(&e.path),
                error: err.to_string(),
            });
            false
        }
    }
}

pub fn print_clean(c: &Clean) {
    if !c.exists {
        println!(
            "cache directory {} does not exist; nothing to clean",
            c.cache_dir
        );
        return;
    }
    for r in &c.removed {
        println!("removed {} ({})", r.path, human_bytes(r.bytes));
    }
    for f in &c.failed {
        eprintln!("warpspec: could not remove {}: {}", f.path, f.error);
    }
    if let Some(why) = &c.refused {
        eprintln!("warpspec: {why}");
    }
    println!(
        "cleaned {} ({}): removed {} entries, freed {}",
        c.cache_dir,
        c.areas.join(", "),
        c.removed_count,
        human_bytes(c.freed_bytes)
    );
}

/// Which managed cache entries `warpspec cache prune` keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Those used within this long
    MaxAge(MaxAge),
    /// The most recently used that fit in this many bytes together
    MaxBytes(u64),
}

#[derive(Debug, Serialize)]
pub struct Prune {
    pub cache_dir: String,
    pub dry_run: bool,
    pub max_age_days: Option<u64>,
    pub max_bytes: Option<u64>,
    /// Why nothing was pruned: a check using the cache
    pub refused: Option<String>,
    pub removed: Vec<Removed>,
    pub removed_count: u64,
    pub freed_bytes: u64,
    /// Managed entries left, the active `runtime/`/`bundled/` trees that prune never removes
    /// included
    pub remaining_count: u64,
    /// Managed bytes left, as `cache status` reports `managed_bytes`
    pub remaining_bytes: u64,
    pub failed: Vec<Failed>,
}

impl Prune {
    pub fn complete(&self) -> bool {
        self.refused.is_none() && self.failed.is_empty()
    }
}

/// Removes managed entries of the layout (`models/`, `code/`, `inputs/`, `ptx/`, `cuda/`,
/// `digests/`, `targets/`, `target-oxide/`, a `target/`, stale `runtime/` and `bundled/`) from
/// the cache at `root` until the rest fit `limit`, and, whatever the limit, other versions'
/// entries and the `.partial-*` and `.tmp` files dead writers left, never touching `nvrtc/`, active
/// `runtime/`/`bundled/`, `tmp/`, `spill/`, locks, foreign files or anything outside the layout,
/// such as what releases before it wrote; with `dry_run`, only says which
pub fn prune(root: &Root, limit: Limit, dry_run: bool, now: SystemTime) -> io::Result<Prune> {
    let (max_age_days, max_bytes) = match limit {
        Limit::MaxAge(a) => (Some(a.days), None),
        Limit::MaxBytes(b) => (None, Some(b)),
    };
    let mut out = Prune {
        cache_dir: shown(root.path()),
        dry_run,
        max_age_days,
        max_bytes,
        refused: None,
        removed: Vec::new(),
        removed_count: 0,
        freed_bytes: 0,
        remaining_count: 0,
        remaining_bytes: 0,
        failed: Vec::new(),
    };
    // a prune deletes from the layout only under its exclusive hold; a dry run deletes nothing
    let (hold, layout) = match root {
        Root::Dir(dir) if dry_run => (None, layout_dir(dir)?),
        Root::Dir(dir) => match cache::layout_maintenance(dir)? {
            LayoutMaintenance::Held(hold) => {
                let layout = hold.layout().to_path_buf();
                (Some(hold), Some(layout))
            }
            LayoutMaintenance::Busy => {
                out.refused = Some(BUSY.to_string());
                return Ok(out);
            }
            LayoutMaintenance::Absent | LayoutMaintenance::Foreign => (None, None),
        },
        Root::Missing(_) => (None, None),
    };
    let _hold = hold;
    let entries = match &layout {
        Some(layout) => cache::evict::try_managed_entries(layout, &ActiveVersions::current())?,
        None => Vec::new(),
    };
    // every managed entry counts toward the cap, as `cache status` and the trim after a check
    // count it, but only the prunable ones are ever removed
    let mut total = cache::evict::total_bytes(&entries);
    let mut candidates: Vec<(Retention, Entry)> = Vec::new();
    for e in entries {
        if e.retention.is_prunable() {
            candidates.push((e.retention, Entry::from(e)));
        } else {
            out.remaining_count = out.remaining_count.saturating_add(1);
            out.remaining_bytes = out.remaining_bytes.saturating_add(e.metrics.bytes);
        }
    }
    // for byte limits, the order a trim removes entries in ([`cache::evict::Rank`]): other
    // versions' entries first, then any that alone exceed the limit, then least recently used;
    // for age limits, least recently used first (unreadable times first)
    match limit {
        Limit::MaxBytes(max) => cache::evict::sort_for_eviction(&mut candidates, |(r, e)| {
            // every candidate is prunable, so it has a rank
            let rank = Rank::of(*r, e.bytes, max).unwrap_or(Rank::Lru);
            (rank, e.modified, e.path.as_path())
        }),
        Limit::MaxAge(_) => candidates.sort_by(|(_, a), (_, b)| {
            a.modified
                .cmp(&b.modified)
                .then_with(|| a.path.cmp(&b.path))
        }),
    }
    let cutoff = |age: Duration| now.checked_sub(age).unwrap_or(UNIX_EPOCH);
    for (retention, e) in candidates {
        // another version's entry or a dead writer's partial file goes whatever the limit, as
        // in the trim after a check: under the exclusive hold no process can be reading it
        let stale = retention == Retention::StaleVersion;
        let evict = stale
            || match limit {
                Limit::MaxAge(a) => e.modified.is_none_or(|m| m < cutoff(a.age)),
                Limit::MaxBytes(max) => total > max,
            };
        let gone = evict
            && if dry_run {
                out.removed.push(Removed::of(&e));
                true
            } else {
                remove(&e, &mut out.removed, &mut out.failed)
            };
        if gone {
            total = total.saturating_sub(e.bytes);
        } else {
            out.remaining_count = out.remaining_count.saturating_add(1);
            out.remaining_bytes = out.remaining_bytes.saturating_add(e.bytes);
        }
    }
    out.removed_count = out.removed.len() as u64;
    out.freed_bytes = out
        .removed
        .iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.bytes));
    Ok(out)
}

pub fn print_prune(p: &Prune) {
    if let Some(why) = &p.refused {
        eprintln!("warpspec: {why}");
        return;
    }
    let verb = if p.dry_run { "would remove" } else { "removed" };
    for r in &p.removed {
        let when = r.last_used.as_ref().map_or("-", |t| t.utc.as_str());
        println!(
            "{verb} {} ({}, last used {when})",
            r.path,
            human_bytes(r.bytes)
        );
    }
    for f in &p.failed {
        eprintln!("warpspec: could not remove {}: {}", f.path, f.error);
    }
    let freed = if p.dry_run { "would free" } else { "freed" };
    println!(
        "{verb} {} entries, {freed} {}; {} entries ({}) remain",
        p.removed_count,
        human_bytes(p.freed_bytes),
        p.remaining_count,
        human_bytes(p.remaining_bytes)
    );
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, SystemTime};

    use super::{
        CleanSelection, LegacyAge, LegacySweep, Root, clean_with, human_bytes, parse_bytes,
        parse_days, sweep_legacy_with, utc,
    };
    use crate::cache::{Area, LEGACY_GRACE};

    /// The legacy sweep removes only what has gone the grace period unchanged when it reads ages
    /// again under the legacy locks: an entry an older release wrote to after the first scan
    /// stays, as do fresh entries, foreign files and the locks
    #[test]
    fn the_legacy_sweep_rereads_ages_under_the_locks() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path();
        let model = |key: char| {
            let path = base.join("models").join(key.to_string().repeat(20));
            std::fs::create_dir_all(&path).unwrap();
            std::fs::write(path.join("model.rs"), "// model\n").unwrap();
            path
        };
        let (old, touched, fresh) = (model('a'), model('b'), model('c'));
        let foreign = base.join("models/notes.txt");
        std::fs::write(&foreign, "mine\n").unwrap();
        std::fs::write(base.join("build.lock"), "").unwrap();
        // everything was written just now, so a sweep a month on finds it expired, except what
        // carries a time within the grace period of then
        let now = SystemTime::now() + 30 * LEGACY_GRACE;
        let set = |path: &std::path::Path, t: SystemTime| {
            std::fs::File::options()
                .write(true)
                .open(path)
                .unwrap()
                .set_modified(t)
                .unwrap();
        };
        set(&fresh.join("model.rs"), now - Duration::from_secs(3600));
        assert_eq!(
            LegacyAge::of(Some(now - Duration::from_secs(3600)), now, LEGACY_GRACE),
            LegacyAge::FreshUntil(now - Duration::from_secs(3600) + LEGACY_GRACE)
        );
        assert_eq!(LegacyAge::of(None, now, LEGACY_GRACE), LegacyAge::Unknown);

        let out = sweep_legacy_with(base, now, LEGACY_GRACE, || {
            // an older release rebuilding this model between the sweep's two scans
            set(&touched.join("model.rs"), now);
        });
        assert_eq!(
            out,
            LegacySweep::Swept {
                removed: 1,
                freed_bytes: 9,
                failed: 0
            }
        );
        assert!(!old.exists());
        assert!(touched.join("model.rs").is_file());
        assert!(fresh.join("model.rs").is_file());
        assert!(foreign.is_file());
        assert!(base.join("build.lock").is_file());
        // with nothing left expired, a sweep takes no lock and removes nothing
        assert_eq!(
            sweep_legacy_with(base, now, LEGACY_GRACE, || panic!("locked")),
            LegacySweep::NothingDue
        );
    }

    /// A `cache clean` that started before the layout existed never reads or deletes what a check
    /// then created there and holds `cache.lock` shared over, while one that starts after refuses
    /// as the cache is in use
    #[test]
    fn a_clean_that_found_no_layout_never_deletes_one_made_after() {
        let dir = tempfile::tempdir().unwrap();
        let base = dir.path().to_path_buf();
        let key = "a".repeat(20);
        let model = base.join("v1/models").join(&key);
        let held = std::cell::RefCell::new(None);
        let plan = CleanSelection::default().plan();
        let out = clean_with(&Root::Dir(base.clone()), &plan, || {
            // what a check starting now does: create the layout, hold its lock shared, and
            // publish a stamped model
            std::fs::create_dir_all(&model).unwrap();
            let lock = std::fs::File::create(base.join("v1/cache.lock")).unwrap();
            lock.lock_shared().unwrap();
            std::fs::write(
                model.join(crate::cache::MODEL_MARKER),
                crate::cache::model_marker_text(&key),
            )
            .unwrap();
            std::fs::write(model.join("model.rs"), "// a live model\n").unwrap();
            *held.borrow_mut() = Some(lock);
        })
        .unwrap();
        assert_eq!(out.removed_count, 0, "{out:?}");
        assert!(out.failed.is_empty(), "{out:?}");
        assert!(model.join("model.rs").is_file());

        let after = clean_with(&Root::Dir(base.clone()), &plan, || {}).unwrap();
        assert_eq!(after.removed_count, 0, "{after:?}");
        assert!(after.refused.is_some(), "{after:?}");
        assert!(model.join("model.rs").is_file());

        drop(held);
        let free = clean_with(&Root::Dir(base), &plan, || {}).unwrap();
        assert_eq!(free.removed_count, 1, "{free:?}");
        assert!(!model.exists());
    }

    #[test]
    fn times_print_as_utc() {
        assert_eq!(utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(utc(951_782_400), "2000-02-29T00:00:00Z");
        assert_eq!(utc(1_796_342_399), "2026-12-03T23:59:59Z");
    }

    #[test]
    fn byte_counts_and_days_parse() {
        assert_eq!(parse_bytes("1500"), Ok(1500));
        assert_eq!(parse_bytes("2K"), Ok(2048));
        assert_eq!(parse_bytes("3MiB"), Ok(3 << 20));
        assert_eq!(parse_bytes("1g"), Ok(1 << 30));
        assert!(parse_bytes("lots").is_err());
        assert!(parse_bytes("5Q").is_err());
        assert!(parse_bytes("99999999999T").is_err());
        assert_eq!(human_bytes(512), "512 B");
        assert_eq!(human_bytes(1536), "1.5 KiB");
        assert_eq!(human_bytes(3 << 30), "3.0 GiB");
        assert_eq!(parse_days("7").map(|d| d.age.as_secs()), Ok(7 * 86_400));
        assert!(parse_days("144115188075855872").is_err());
        assert!(parse_days("-1").is_err());
    }

    #[test]
    fn clean_keeps_nvrtc_unless_asked() {
        let default = CleanSelection::default().areas();
        assert!(default.contains(&Area::Models) && default.contains(&Area::Build));
        assert!(default.contains(&Area::Digests));
        assert!(!default.contains(&Area::Nvrtc));
        let all = CleanSelection {
            all: true,
            ..Default::default()
        };
        assert!(all.areas().contains(&Area::Nvrtc));
        let only = CleanSelection {
            nvrtc: true,
            ..Default::default()
        };
        assert_eq!(only.areas(), vec![Area::Nvrtc]);
        // `--legacy` alone picks every area but nvrtc/, only where older releases wrote it
        let legacy = CleanSelection {
            legacy: true,
            ..Default::default()
        }
        .plan();
        assert!(legacy.legacy_only);
        assert_eq!(legacy.areas, default);
        let legacy_models = CleanSelection {
            legacy: true,
            models: true,
            ..Default::default()
        }
        .plan();
        assert_eq!(legacy_models.areas, vec![Area::Models]);
        assert!(!CleanSelection::default().plan().legacy_only);
    }
}
