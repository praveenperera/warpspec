//! `warpspec cache`: what the cache holds, and removing some of it
mod report;

use crate::cache::{
    self, Limits,
    eviction::{self, Area, Entry, Limit, Removal, Scan, Trimmed},
    lease::{ExclusiveLayout, LAYOUT},
};
use crate::request::{CacheLimit, parse_bytes as bytes, settings::Setting};
use clap::{Args, Subcommand};
use color_eyre::eyre::{Result, bail, eyre};
use report::Cleanup;
pub(crate) use report::{Status, human_bytes};
use std::{
    io,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Duration,
};

#[derive(Args)]
pub(crate) struct Cache {
    /// Cache directory (defaults to WARPSPEC_CACHE_DIR or the OS cache)
    #[arg(long, global = true)]
    cache_dir: Option<PathBuf>,
    /// Output JSON
    #[arg(long, global = true)]
    json: bool,
    #[command(subcommand)]
    action: Action,
}
#[derive(Subcommand)]
enum Action {
    /// Show the cache's path, its size by area and its limits
    Status,
    /// Remove selected areas (default: all except NVRTC)
    Clean(Scope),
    /// Remove unused entries, oldest first
    Prune {
        #[command(flatten)]
        scope: Scope,
        /// Remove entries unused for more than DAYS days
        #[arg(long, value_name = "DAYS", conflicts_with = "max_bytes", value_parser = days, allow_negative_numbers = true)]
        max_age: Option<Duration>,
        /// Maximum bytes to keep, e.g. 128M or 2G
        #[arg(long, value_parser = bytes, allow_negative_numbers = true)]
        max_bytes: Option<u64>,
    },
}
#[derive(Args)]
struct Scope {
    #[arg(long)]
    models: bool,
    #[arg(long)]
    code: bool,
    #[arg(long)]
    target: bool,
    #[arg(long)]
    nvrtc: bool,
    /// Only entries from the old layout
    #[arg(long, alias = "legacy")]
    old: bool,
    #[arg(long,conflicts_with_all=["models","code","target","nvrtc","old"])]
    all: bool,
    /// Report the selection without deleting files
    #[arg(long)]
    dry_run: bool,
}
impl Scope {
    fn includes(&self, entry: &Entry, clean: bool) -> bool {
        if self.all {
            return true;
        }
        if self.old && !entry.old || entry.old && !clean && !self.old {
            return false;
        }
        self.selects(entry.area)
    }

    /// Whether the area flags name `area`, or none is given and it is not one to ask for
    fn selects(&self, area: Area) -> bool {
        if self.all {
            return true;
        }
        match area {
            Area::Nvrtc => self.nvrtc,
            _ if !(self.models || self.code || self.target || self.nvrtc) => true,
            Area::Models => self.models,
            Area::Code | Area::Kernels => self.code,
            Area::Build => self.target,
            Area::Runtime | Area::Digests => false,
        }
    }
}

/// A whole number of days
fn days(text: &str) -> Result<Duration, String> {
    let days: u64 = text
        .trim()
        .parse()
        .map_err(|_| format!("{text:?} is not a whole number of days"))?;
    days.checked_mul(86_400)
        .map(Duration::from_secs)
        .ok_or_else(|| format!("{text:?} days is too long"))
}

fn prune_limit(age: Option<Duration>, size: Option<u64>) -> Result<Limit> {
    if let Some(age) = age {
        return Ok(Limit::Age(age));
    }
    if let Some(bytes) = size {
        return Ok(Limit::Bytes(bytes));
    }
    let limit = cache::limit_set(Setting::CacheMax)
        .map_err(|e| eyre!(e.to_string()))?
        .unwrap_or(cache::DEFAULT_LIMIT);
    match limit {
        CacheLimit::Unlimited => {
            bail!("WARPSPEC_CACHE_MAX is unlimited; pass --max-bytes or --max-age to prune")
        }
        CacheLimit::Bytes(n) => Ok(Limit::Bytes(n)),
    }
}

/// The cache directory as the command finds it: absent, or a directory. Anything else there is
/// refused
pub(crate) enum Root {
    Missing(PathBuf),
    Dir(PathBuf),
}

impl Root {
    pub(crate) fn open(path: PathBuf) -> Result<Self> {
        match std::fs::metadata(&path) {
            Ok(found) if found.is_dir() => Ok(Self::Dir(path)),
            Ok(_) => bail!("the cache directory {} is not a directory", path.display()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if path.symlink_metadata().is_ok() {
                    bail!(
                        "the cache directory {} is a symlink to nothing",
                        path.display()
                    );
                }
                Ok(Self::Missing(path))
            }
            Err(e) => bail!("read {}: {e}", path.display()),
        }
    }

    pub(crate) fn path(&self) -> &Path {
        match self {
            Self::Missing(path) | Self::Dir(path) => path,
        }
    }

    pub(crate) fn exists(&self) -> bool {
        matches!(self, Self::Dir(_))
    }
}

pub(crate) fn run(args: Cache) -> ExitCode {
    let json = args.json;
    let outcome = Root::open_configured(args.cache_dir).and_then(|root| match args.action {
        Action::Status => {
            let status = Status::of(&root)?;
            if json {
                print_json(&status)?;
            } else {
                print!("{}", status.text());
            }
            Ok(true)
        }
        Action::Clean(scope) => clean(&root, scope, Limit::Clean, json),
        Action::Prune {
            scope,
            max_age,
            max_bytes,
        } => clean(&root, scope, prune_limit(max_age, max_bytes)?, json),
    });
    match outcome {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) if json => {
            println!("{}", serde_json::json!({ "error": format!("{e:#}") }));
            ExitCode::FAILURE
        }
        Err(e) => super::finish(Err(e)),
    }
}

pub(super) fn print_json(report: &impl serde::Serialize) -> Result<()> {
    println!("{}", serde_json::to_string(report)?);
    Ok(())
}

impl Root {
    fn open_configured(dir: Option<PathBuf>) -> Result<Self> {
        Self::open(cache::root(dir)?)
    }
}

/// Removes what `scope` and `limit` select and reports it. Whether all of it went
fn clean(root: &Root, scope: Scope, limit: Limit, json: bool) -> Result<bool> {
    let cleanup = Cleanup::of(root, &scope, limit, remove(root, &scope, limit)?);
    if json {
        print_json(&cleanup)?;
    } else {
        cleanup.print();
    }
    Ok(cleanup.is_complete())
}

enum Removed {
    Trimmed(Trimmed),
    /// A check is using the cache, so nothing was removed
    InUse,
}

fn remove(root: &Root, scope: &Scope, limit: Limit) -> Result<Removed> {
    // a cache that does not exist has nothing to remove, and holding it would create it
    let Root::Dir(dir) = root else {
        return Ok(Removed::Trimmed(Trimmed::default()));
    };
    remove_scanned(dir, scope, limit, || eviction::scan_for(dir, Scan::All))
}

/// Removes what `scope` and `limit` select of the entries `scan` finds in `dir`
fn remove_scanned(
    dir: &Path,
    scope: &Scope,
    limit: Limit,
    scan: impl Fn() -> io::Result<Vec<Entry>>,
) -> Result<Removed> {
    let selected = || -> Result<Vec<Entry>> {
        let mut entries = scan()?;
        entries.retain(|e| scope.includes(e, matches!(limit, Limit::Clean)));
        Ok(entries)
    };
    if scope.dry_run {
        let planned = eviction::trim(selected()?, limit, Removal::DryRun);
        return Ok(Removed::Trimmed(planned));
    }
    // without a layout there is none to hold, and nothing to remove needs none made
    let has_layout = dir.join(LAYOUT).symlink_metadata().is_ok();
    if !has_layout && selected()?.is_empty() {
        return Ok(Removed::Trimmed(Trimmed::default()));
    }
    let Some(layout) = ExclusiveLayout::try_hold(dir)? else {
        return Ok(Removed::InUse);
    };
    // what a check wrote before the hold is there to see only now
    Ok(Removed::Trimmed(eviction::trim(
        selected()?,
        limit,
        Removal::Under(&layout),
    )))
}

/// The limits in the environment, or the default ones where those cannot be read
fn limits() -> Limits {
    Limits::environment().unwrap_or_else(|_| Limits::new(None, None))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::lease::SharedLayout;
    use std::cell::RefCell;

    /// A clean that started before the layout existed neither deletes nor reports what a check
    /// then made there, and one that starts while that check runs refuses, as the cache is in use
    #[test]
    fn a_clean_that_found_no_layout_never_deletes_one_made_after() {
        let t = tempfile::tempdir().unwrap();
        let dir = t.path();
        let key = "a".repeat(20);
        let model = dir.join("v1/models").join(&key);
        let source = model.join("model.rs");
        let scope = Scope {
            models: false,
            code: false,
            target: false,
            nvrtc: false,
            old: false,
            all: false,
            dry_run: false,
        };
        let running = RefCell::new(None);
        let removed = remove_scanned(dir, &scope, Limit::Clean, || {
            let found = eviction::scan_for(dir, Scan::All)?;
            running.borrow_mut().get_or_insert_with(|| {
                let layout = SharedLayout::hold(dir).unwrap();
                std::fs::create_dir_all(&model).unwrap();
                let marker = format!("warpspec-model\n{key}\n");
                std::fs::write(model.join(".warpspec-model"), marker).unwrap();
                std::fs::write(&source, "// a live model\n").unwrap();
                layout
            });
            Ok(found)
        })
        .unwrap();
        let Removed::Trimmed(trimmed) = removed else {
            panic!("nobody used the cache yet")
        };
        assert!(trimmed.removed.is_empty(), "{:?}", trimmed.removed[0].path);
        assert!(trimmed.failed.is_empty());
        assert!(source.is_file());

        let root = Root::Dir(dir.to_owned());
        let after = remove(&root, &scope, Limit::Clean).unwrap();
        assert!(matches!(after, Removed::InUse));
        assert!(source.is_file());

        drop(running.take());
        let Removed::Trimmed(free) = remove(&root, &scope, Limit::Clean).unwrap() else {
            panic!("the check ended")
        };
        let gone: Vec<_> = free.removed.iter().map(|e| &e.path).collect();
        assert_eq!(gone, [&model]);
        assert!(!model.exists());
    }
}
