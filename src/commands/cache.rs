use crate::cache::{
    self,
    eviction::{self, Area, Limit, Removal},
    lease::ExclusiveLayout,
};
use crate::request::parse_bytes as bytes;
use clap::{Args, Subcommand};
use color_eyre::eyre::{Result, eyre};
use serde_json::json;
use std::{path::PathBuf, time::Duration};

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
    /// Show managed entries and their sizes
    Status,
    /// Remove selected areas (default: all except NVRTC)
    Clean(Scope),
    /// Remove unused entries, oldest first
    Prune {
        #[command(flatten)]
        scope: Scope,
        /// Remove entries unused for more than DAYS days
        #[arg(long, value_name = "DAYS", conflicts_with = "max_bytes")]
        max_age: Option<u64>,
        /// Maximum bytes to keep, e.g. 128M or 2G
        #[arg(long,value_parser=bytes)]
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
    fn includes(&self, entry: &eviction::Entry, clean: bool) -> bool {
        if self.all {
            return true;
        }
        if self.old && !entry.old || entry.old && !clean && !self.old {
            return false;
        }
        match entry.area {
            Area::Nvrtc => self.nvrtc,
            _ if !(self.models || self.code || self.target || self.nvrtc) => true,
            Area::Models => self.models,
            Area::Code => self.code,
            Area::Target => self.target,
        }
    }
}

fn prune_limit(age: Option<u64>, size: Option<u64>) -> Result<Limit> {
    use crate::request::CacheLimit;
    use crate::request::settings::{Setting, read_cache_limit};

    if let Some(days) = age {
        return Ok(Limit::Age(Duration::from_secs(
            days.checked_mul(86400)
                .ok_or_else(|| eyre!("age too large"))?,
        )));
    }
    if let Some(bytes) = size {
        return Ok(Limit::Bytes(bytes));
    }
    let limit = read_cache_limit(Setting::CacheMax, &|k| std::env::var_os(k))
        .map_err(|e| eyre!(e.to_string()))?
        .unwrap_or(cache::DEFAULT_LIMIT);
    Ok(Limit::Bytes(match limit {
        CacheLimit::Unlimited => u64::MAX,
        CacheLimit::Bytes(n) => n,
    }))
}

#[derive(serde::Serialize)]
struct StatusEntry {
    area: Area,
    path: PathBuf,
    bytes: u64,
    old: bool,
}

pub(crate) fn run(args: Cache) -> Result<()> {
    let root = cache::root(args.cache_dir)?;
    let (scope, limit) = match args.action {
        Action::Status => {
            let mut entries: Vec<_> = eviction::scan(&root)?
                .into_iter()
                .map(|e| StatusEntry {
                    area: e.area,
                    path: e.path,
                    bytes: e.size,
                    old: e.old,
                })
                .collect();
            if let Some((path, size)) = eviction::legacy_runner(&root)? {
                entries.push(StatusEntry {
                    area: Area::Target,
                    path,
                    bytes: size,
                    old: true,
                });
            }
            let total = entries.iter().fold(0u64, |n, e| n.saturating_add(e.bytes));
            if args.json {
                println!(
                    "{}",
                    json!({"cache_dir":root,"exists":root.exists(),"total_bytes":total,"entries":entries})
                );
            } else {
                println!("Cache: {} ({total} bytes)", root.display());
                for e in entries {
                    println!("{} bytes  {}", e.bytes, e.path.display());
                }
            }
            return Ok(());
        }
        Action::Clean(scope) => (scope, Limit::Clean),
        Action::Prune {
            scope,
            max_age,
            max_bytes,
        } => (scope, prune_limit(max_age, max_bytes)?),
    };
    // a cache that does not exist has nothing to remove, and holding it would create it
    let layout = if !scope.dry_run && root.try_exists()? {
        Some(ExclusiveLayout::try_hold(&root)?)
    } else {
        None
    };
    let removal = layout.as_ref().map_or(Removal::DryRun, Removal::Under);
    let mut entries = eviction::scan(&root)?;
    entries.retain(|e| scope.includes(e, matches!(limit, Limit::Clean)));
    let trimmed = eviction::trim(entries, limit, removal)?;
    if args.json {
        println!(
            "{}",
            json!({"cache_dir":root,"dry_run":scope.dry_run,"removed_entries":trimmed.entries,"removed_bytes":trimmed.bytes,"leased_entries":trimmed.leased})
        );
    } else {
        let action = if scope.dry_run {
            "Would remove"
        } else {
            "Removed"
        };
        println!(
            "{action} {} entries ({} bytes) from {}",
            trimmed.entries,
            trimmed.bytes,
            root.display()
        );
        if trimmed.leased > 0 {
            println!("Kept {} entries in use", trimmed.leased);
        }
    }
    Ok(())
}
