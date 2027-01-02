//! What `warpspec cache` prints, as JSON and as text

use super::{Removed, Root, Scope, limits};
use crate::{
    cache::{
        self,
        eviction::{Area, Entry, Limit, OLD_GRACE, total_bytes},
        lease::LAYOUT,
        survey::{Found, Part, survey},
    },
    request::{
        CacheLimit,
        settings::{Setting, read_cache_limit},
    },
};
use color_eyre::eyre::Result;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

/// `path` for a report, which a path that is not UTF-8 must not stop
pub(super) fn shown(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

/// A time in seconds since the epoch and in RFC 3339 UTC
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
struct Stamp {
    unix: u64,
    utc: String,
}

impl Stamp {
    fn of(time: SystemTime) -> Self {
        let unix = time.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
        Self {
            unix,
            utc: utc(unix),
        }
    }
}

/// `secs` since the epoch as `YYYY-MM-DDTHH:MM:SSZ`
fn utc(secs: u64) -> String {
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
pub(crate) fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["KiB", "MiB", "GiB", "TiB", "PiB"];
    if bytes < 1024 {
        return format!("{bytes} B");
    }
    let mut value = bytes as f64 / 1024.0;
    let mut unit = 0;
    while value >= 1024.0 && unit + 1 < UNITS.len() {
        value /= 1024.0;
        unit += 1;
    }
    format!("{value:.1} {}", UNITS[unit])
}

/// A limit as the environment gives it
#[derive(Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
enum Cap {
    Bounded { bytes: u64 },
    Unlimited,
    Invalid { error: String },
}

impl Cap {
    fn of(limit: CacheLimit) -> Self {
        match limit {
            CacheLimit::Bytes(bytes) => Self::Bounded { bytes },
            CacheLimit::Unlimited => Self::Unlimited,
        }
    }

    /// The limit `setting` gives in the environment, none when it is unset
    fn from_environment(setting: Setting) -> Option<Self> {
        match read_cache_limit(setting, &|k| std::env::var_os(k)) {
            Ok(limit) => limit.map(Self::of),
            Err(invalid) => Some(Self::Invalid {
                error: invalid.to_string(),
            }),
        }
    }

    fn bytes(&self) -> Option<u64> {
        match self {
            Self::Bounded { bytes } => Some(*bytes),
            Self::Unlimited | Self::Invalid { .. } => None,
        }
    }

    fn text(&self) -> String {
        match self {
            Self::Bounded { bytes: 0 } => "off (0)".to_owned(),
            Self::Bounded { bytes } => human_bytes(*bytes),
            Self::Unlimited => "unlimited".to_owned(),
            Self::Invalid { error } => format!("invalid ({error})"),
        }
    }
}

fn area_name(area: Area) -> &'static str {
    match area {
        Area::Models => "models",
        Area::Code => "code",
        Area::Build => "build",
        Area::Runtime => "runtime",
        Area::Kernels => "kernels",
        Area::Digests => "digests",
        Area::Nvrtc => "nvrtc",
    }
}

fn part_name(part: Part) -> &'static str {
    match part {
        Part::Entry(area) => area_name(area),
        Part::Lock => "locks",
        Part::Other => "other",
    }
}

#[derive(Serialize)]
struct AreaStatus {
    name: &'static str,
    /// Whether the total limit counts the area, and a trim keeps it within that
    managed: bool,
    /// The directories or files its entries are in, runtime locks under one name
    dirs: BTreeSet<String>,
    bytes: u64,
    files: u64,
    entries: u64,
}

#[derive(Serialize)]
struct StatusEntry {
    area: &'static str,
    path: String,
    bytes: u64,
    files: u64,
    old: bool,
    last_used: Option<Stamp>,
}

/// What a cache holds, all of it from one traversal, so its parts add up
#[derive(Serialize)]
pub(crate) struct Status {
    cache_dir: String,
    /// `v1/` in the cache directory, which holds every managed area
    layout_dir: String,
    exists: bool,
    /// Everything in the cache directory: managed, non-evicted and legacy bytes together
    pub(crate) total_bytes: u64,
    /// Bytes of the areas the total limit counts
    managed_bytes: u64,
    /// Bytes no automatic trim removes: NVRTC, locks, what warpspec did not write and, under the
    /// default limit, the cargo build directories
    non_evicted_bytes: u64,
    /// Bytes releases before the layout wrote directly in the cache directory
    pub(crate) legacy_bytes: u64,
    /// Days nothing must have changed a legacy entry before a check that writes removes it
    legacy_grace_days: u64,
    /// Legacy bytes that have gone that long unchanged
    legacy_expired_bytes: u64,
    /// When the last of the other legacy entries will have
    legacy_fresh_until: Option<Stamp>,
    nvrtc_bytes: u64,
    total_files: u64,
    /// How many entries `entry_list` names
    entries: u64,
    models: u64,
    max_bytes: Option<u64>,
    cap: Cap,
    /// The most that code images may take, by the lower of both limits
    code_max_bytes: Option<u64>,
    /// `WARPSPEC_CODE_CACHE_MAX`, where it is set
    #[serde(skip_serializing_if = "Option::is_none")]
    code_cap: Option<Cap>,
    oldest: Option<Stamp>,
    newest: Option<Stamp>,
    areas: Vec<AreaStatus>,
    legacy_areas: Vec<AreaStatus>,
    entry_list: Vec<StatusEntry>,
}

impl Status {
    pub(crate) fn of(root: &Root) -> Result<Self> {
        let found = match root {
            Root::Dir(dir) => survey(dir)?,
            Root::Missing(_) => vec![],
        };
        let limits = limits();
        let managed = |part| matches!(part, Part::Entry(area) if limits.counts(area));
        let sum = |keep: &dyn Fn(&Found) -> bool| {
            let kept = found.iter().filter(|f| keep(f));
            kept.fold(0u64, |n, f| n.saturating_add(f.bytes))
        };
        let expires = |f: &Found| match f.part {
            Part::Entry(_) if f.old => f.used.and_then(|used| used.checked_add(OLD_GRACE)),
            Part::Entry(_) | Part::Lock | Part::Other => None,
        };
        let now = SystemTime::now();
        let cap = Cap::from_environment(Setting::CacheMax)
            .unwrap_or_else(|| Cap::of(cache::DEFAULT_LIMIT));
        let code_cap = Cap::from_environment(Setting::CodeCacheMax);
        let code_max_bytes = match (&cap, &code_cap) {
            (Cap::Invalid { .. }, _) | (_, Some(Cap::Invalid { .. })) => None,
            (total, code) => [total.bytes(), code.as_ref().and_then(Cap::bytes)]
                .into_iter()
                .flatten()
                .min(),
        };
        let used = || found.iter().filter_map(|f| f.used);
        Ok(Self {
            cache_dir: shown(root.path()),
            layout_dir: shown(&root.path().join(LAYOUT)),
            exists: root.exists(),
            total_bytes: sum(&|_| true),
            managed_bytes: sum(&|f| !f.old && managed(f.part)),
            non_evicted_bytes: sum(&|f| !f.old && !managed(f.part)),
            legacy_bytes: sum(&|f| f.old),
            legacy_grace_days: OLD_GRACE.as_secs() / 86_400,
            legacy_expired_bytes: sum(&|f| expires(f).is_some_and(|at| at <= now)),
            legacy_fresh_until: found
                .iter()
                .filter_map(expires)
                .filter(|at| *at > now)
                .max()
                .map(Stamp::of),
            nvrtc_bytes: sum(&|f| f.part == Part::Entry(Area::Nvrtc)),
            total_files: found.iter().fold(0, |n, f| n.saturating_add(f.files)),
            entries: found.len() as u64,
            models: found.iter().filter(|f| f.is_model()).count() as u64,
            max_bytes: cap.bytes(),
            cap,
            code_max_bytes,
            code_cap,
            oldest: used().min().map(Stamp::of),
            newest: used().max().map(Stamp::of),
            areas: areas(found.iter().filter(|f| !f.old), managed),
            legacy_areas: areas(found.iter().filter(|f| f.old), |_| false),
            entry_list: found
                .iter()
                .map(|f| StatusEntry {
                    area: part_name(f.part),
                    path: shown(&f.path),
                    bytes: f.bytes,
                    files: f.files,
                    old: f.old,
                    last_used: f.used.map(Stamp::of),
                })
                .collect(),
        })
    }

    pub(super) fn text(&self) -> String {
        let mut out = String::new();
        // writing to a string cannot fail
        let _ = self.write_text(&mut out);
        out
    }

    fn write_text(&self, out: &mut String) -> std::fmt::Result {
        writeln!(out, "cache directory: {}", self.cache_dir)?;
        let cap = format!("{} (WARPSPEC_CACHE_MAX)", self.cap.text());
        if !self.exists {
            writeln!(
                out,
                "  (does not exist yet; `warpspec check` creates it)\nmanaged cache cap: {cap}"
            )?;
            return Ok(());
        }
        writeln!(
            out,
            "total: {} in {} files, {} entries ({} models)",
            human_bytes(self.total_bytes),
            self.total_files,
            self.entries,
            self.models
        )?;
        writeln!(out, "managed: {} of {cap}", human_bytes(self.managed_bytes))?;
        if let Some(cap) = &self.code_cap {
            writeln!(
                out,
                "compiled code cap (WARPSPEC_CODE_CACHE_MAX): {}",
                cap.text()
            )?;
        }
        writeln!(
            out,
            "non-evicted: {} (nvrtc: {}, never evicted)",
            human_bytes(self.non_evicted_bytes),
            human_bytes(self.nvrtc_bytes)
        )?;
        // lock files older releases left stay when their entries go, and are not worth a line
        if self
            .legacy_areas
            .iter()
            .any(|a| a.name != part_name(Part::Lock))
        {
            let rest = self
                .legacy_fresh_until
                .as_ref()
                .map_or(String::new(), |t| format!(", the rest after {}", t.utc));
            writeln!(
                out,
                "legacy: {} written by releases before {}; a check that writes to the cache \
                 removes what has gone {} days unchanged while no older warpspec holds a cache \
                 lock ({} now{rest}), and `warpspec cache clean --old` removes it all now",
                human_bytes(self.legacy_bytes),
                self.layout_dir,
                self.legacy_grace_days,
                human_bytes(self.legacy_expired_bytes),
            )?;
        }
        let stamp = |t: &Option<Stamp>| t.as_ref().map_or("-".to_owned(), |t| t.utc.clone());
        writeln!(out, "oldest entry: {}", stamp(&self.oldest))?;
        writeln!(out, "newest entry: {}", stamp(&self.newest))?;
        let areas = self.areas.iter().map(|a| {
            let tag = match (a.managed, a.name) {
                (true, _) => "managed",
                // an explicit limit counts it ([`cache::Limits::counts`])
                (false, "build") => "outside the default cap",
                (false, _) => "never evicted",
            };
            (a, tag)
        });
        for (area, tag) in areas.chain(self.legacy_areas.iter().map(|a| (a, "legacy"))) {
            let dirs: Vec<_> = area.dirs.iter().map(String::as_str).collect();
            writeln!(
                out,
                "  {:<8} {:>10}  {:>6} entries ({}) [{tag}]",
                area.name,
                human_bytes(area.bytes),
                area.entries,
                dirs.join(", ")
            )?;
        }
        Ok(())
    }
}

fn areas<'f>(
    found: impl Iterator<Item = &'f Found>,
    managed: impl Fn(Part) -> bool,
) -> Vec<AreaStatus> {
    let mut areas: BTreeMap<Part, AreaStatus> = BTreeMap::new();
    for f in found {
        let area = areas.entry(f.part).or_insert_with(|| AreaStatus {
            name: part_name(f.part),
            managed: managed(f.part),
            dirs: BTreeSet::new(),
            bytes: 0,
            files: 0,
            entries: 0,
        });
        area.dirs
            .insert(if f.part == Part::Lock && f.top.starts_with("runtime-") {
                "runtime-*.lock".to_owned()
            } else {
                f.top.clone()
            });
        area.bytes = area.bytes.saturating_add(f.bytes);
        area.files = area.files.saturating_add(f.files);
        area.entries += 1;
    }
    areas.into_values().collect()
}

#[derive(Serialize)]
struct Gone {
    path: String,
    area: &'static str,
    bytes: u64,
    last_used: Stamp,
}

#[derive(Serialize)]
struct Failed {
    path: String,
    error: String,
}

/// What `clean` or `prune` removed, or would have
#[derive(Serialize)]
pub(super) struct Cleanup {
    cache_dir: String,
    exists: bool,
    dry_run: bool,
    /// The areas the command was about, and whether only entries outside the layout were
    areas: Vec<&'static str>,
    legacy_only: bool,
    max_age_days: Option<u64>,
    max_bytes: Option<u64>,
    /// Why nothing, or not all that was selected, was removed
    refused: Option<&'static str>,
    removed: Vec<Gone>,
    removed_count: u64,
    freed_bytes: u64,
    failed: Vec<Failed>,
    /// Entries a running check holds, which stay until it ends
    leased_count: u64,
    /// What is left of the entries the command was about
    remaining_count: u64,
    remaining_bytes: u64,
}

impl Cleanup {
    pub(super) fn of(root: &Root, scope: &Scope, limit: Limit, removed: Removed) -> Self {
        let (trimmed, refused) = match removed {
            Removed::InUse => (
                Default::default(),
                Some("a warpspec process is using the cache; run this again once it finishes"),
            ),
            Removed::Trimmed(trimmed) => {
                let refused = (trimmed.older_busy > 0).then_some(
                    "an older warpspec is building or installing in the cache, so what only it \
                     wrote was kept; run this again once it finishes",
                );
                (trimmed, refused)
            }
        };
        let gone = |e: &Entry| Gone {
            path: shown(&e.path),
            area: area_name(e.area),
            bytes: e.size,
            last_used: Stamp::of(e.used),
        };
        Self {
            cache_dir: shown(root.path()),
            exists: root.exists(),
            dry_run: scope.dry_run,
            areas: Area::ALL
                .into_iter()
                .filter(|area| scope.selects(*area))
                .map(area_name)
                .collect(),
            legacy_only: scope.old,
            max_age_days: match limit {
                Limit::Age(age) => Some(age.as_secs() / 86_400),
                Limit::Bytes(_) | Limit::Clean => None,
            },
            max_bytes: match limit {
                Limit::Bytes(bytes) => Some(bytes),
                Limit::Age(_) | Limit::Clean => None,
            },
            refused,
            removed_count: trimmed.removed.len() as u64,
            freed_bytes: trimmed.bytes(),
            removed: trimmed.removed.iter().map(gone).collect(),
            failed: trimmed
                .failed
                .iter()
                .map(|(entry, error)| Failed {
                    path: shown(&entry.path),
                    error: error.to_string(),
                })
                .collect(),
            leased_count: trimmed.leased as u64,
            remaining_count: trimmed.kept.len() as u64,
            remaining_bytes: total_bytes(&trimmed.kept),
        }
    }

    pub(super) fn is_complete(&self) -> bool {
        self.refused.is_none() && self.failed.is_empty()
    }

    pub(super) fn print(&self) {
        if !self.exists {
            println!(
                "The cache directory {} does not exist; nothing to remove",
                self.cache_dir
            );
            return;
        }
        for failed in &self.failed {
            eprintln!(
                "warpspec: could not remove {}: {}",
                failed.path, failed.error
            );
        }
        if let Some(why) = self.refused {
            eprintln!("warpspec: {why}");
        }
        let action = if self.dry_run {
            "Would remove"
        } else {
            "Removed"
        };
        println!(
            "{action} {} entries ({}) from {}",
            self.removed_count,
            human_bytes(self.freed_bytes),
            self.cache_dir
        );
        if self.leased_count > 0 {
            println!("Kept {} entries in use", self.leased_count);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn times_print_as_utc() {
        assert_eq!(utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(utc(951_827_696), "2000-02-29T12:34:56Z");
        assert_eq!(utc(4_102_444_799), "2099-12-31T23:59:59Z");
    }

    #[test]
    fn byte_counts_print_in_the_unit_that_fits() {
        for (bytes, text) in [
            (0, "0 B"),
            (1023, "1023 B"),
            (1536, "1.5 KiB"),
            (128 << 20, "128.0 MiB"),
            (2 << 30, "2.0 GiB"),
            (u64::MAX, "16384.0 PiB"),
        ] {
            assert_eq!(human_bytes(bytes), text);
        }
    }
}
