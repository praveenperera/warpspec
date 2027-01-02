//! How much a search may keep, and where: its key representation, capacities, workers and
//! spill files

<<<<<<< HEAD
use warpspec_abi::wire::graph::GraphDetail;
use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::path::PathBuf;
||||||| 3e86a7b80
use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::path::PathBuf;
=======
use std::path::{Path, PathBuf};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_store::memory::{Memory, MemorySnapshot};
use warpspec_store::spill::Config;
use crate::liveness::LiveSpill;

use color_eyre::eyre::{Report, Result, eyre};

/// The budget of a run where the system reports no memory available
const RAM_FALLBACK: u64 = 4 << 30;

/// A bucket count representable by the compact set geometry
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BucketCount(u64);

impl BucketCount {
    /// Number of buckets to allocate
    pub fn get(self) -> u64 { self.0 }
}

impl TryFrom<u64> for BucketCount {
    type Error = Report;

    fn try_from(n: u64) -> Result<Self> {
        if !(crate::cset::MIN_NB..=1 << 32).contains(&n) {
            return Err(eyre!("--compact takes {}..=2^32 buckets", crate::cset::MIN_NB));
        }
        Ok(Self(n))
    }
}

impl std::str::FromStr for BucketCount {
    type Err = Report;

    fn from_str(s: &str) -> Result<Self> { s.parse::<u64>()?.try_into() }
}

/// Visited keys for an ordered host search
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Table {
    /// Use a bitmap when the model proves that each state is its key
    #[default]
    Automatic,
    /// Use one fingerprint word
    Exact,
    /// Use both independent fingerprint words
    Wide,
    /// Keep narrow keys in fixed-size buckets
    Compact(BucketCount),
}

/// Resource limits requested for a single ordered search, independent of its verdict request.
/// [`Storage::resolve`] settles the directories and budgets
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Storage {
    /// Save or recover a level boundary of the ordered CPU search
    pub checkpoint: crate::CheckpointArgs,
    /// Key representation
    pub table: Table,
    /// Fixed capacity, per level for compact searches
    pub slots: Option<std::num::NonZeroU64>,
    /// Maximum workers for independent parent expansions
    pub workers: Option<std::num::NonZeroUsize>,
<<<<<<< HEAD
    /// Spill directory and resident index budget in bytes
    pub spill: Option<(PathBuf, u64)>,
    /// Log the steps of the search, for a state dump or action coverage
    pub graph: Option<GraphDetail>,
    /// Where the liveness pass spills when no spill directory is set, the default cache's
    /// spill directory when None
    pub live_dir: Option<PathBuf>,
    /// The memory the liveness pass may hold without [`Storage::spill`], where its command read
    /// one. A runner started on its own reads its environment
    pub live_ram: Option<u64>,
||||||| 3e86a7b80
    /// Spill directory and resident index budget in bytes
    pub spill: Option<(PathBuf, u64)>,
    /// Return the whole state graph with a finished search, for a state dump or action coverage
    pub graph: bool,
    /// Where the liveness pass spills when no spill directory is set, the default cache's
    /// spill directory when None
    pub live_dir: Option<PathBuf>,
=======
    /// The memory the search may take, and the user's spill directory if there is one
    pub memory: Memory,
    /// The bytes `WARPSPEC_LIVE_SPILL_RAM` gives a temporal graph that takes no share of the
    /// search's `--spill-ram` or `--auto-ram`
    pub live_ram: Option<u64>,
    /// The directory the command caches in, which takes the files of a search with no `--spill`
    /// (see [`spill_dir`]), under `--no-cache` too. None for the one it caches in by default
    pub cache: Option<PathBuf>,
    /// Return the whole state graph with a finished search, for a state dump or action coverage
    pub graph: bool,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

/// How the parts of one search share its memory
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Budget {
    index: u64,
    graph: u64,
    history: u64,
}

impl Budget {
    fn total(memory: MemorySnapshot) -> u64 { memory.half().unwrap_or(RAM_FALLBACK) }

    fn automatic(memory: MemorySnapshot) -> Self {
        let total = Self::total(memory);
        let history = total / 4;
        let share = (total - history) / 2;
        Self { index: share, graph: share, history }
    }

    fn explicit(total: u64) -> Self {
        Self { index: total / 2, graph: total / 4, history: total / 4 }
    }

    fn lineage(self) -> u64 { self.history / 2 }
    fn states(self) -> u64 { self.history - self.lineage() }
}

/// The budget of a temporal graph that shares none with the search beside it: three quarters of
/// the memory available, so a graph too large for this machine goes to disk rather than to the
/// OOM killer, which may take other processes with it, and no limit where the system reports none
pub(crate) fn graph_alone(memory: MemorySnapshot) -> u64 {
    match memory {
        MemorySnapshot::Available(bytes) => bytes / 4 * 3,
        MemorySnapshot::Unknown => u64::MAX,
    }
}

/// Where a run's files go when the user names no `--spill` directory: `v1/spill` in `cache`, or
/// in the directory `warpspec check` caches in by default when None. The user may have put the
/// cache on a disk, where the system's temporary directory may be memory. That one takes the
/// files only when nothing names a cache directory, or when a link or a file stands where the
/// spill directory would
///
/// Each store makes a directory of its own there when it first needs a file, and removes it
/// when the run ends
pub fn spill_dir(cache: Option<&Path>) -> PathBuf {
    let Some(cache) = cache.map(Path::to_path_buf).or_else(default_cache) else {
        return std::env::temp_dir();
    };
    let layout = cache.join("v1");
    let dir = layout.join("spill");
    let foreign = |path: &Path| std::fs::symlink_metadata(path).is_ok_and(|found| !found.is_dir());
    if foreign(&layout) || foreign(&dir) { std::env::temp_dir() } else { dir }
}

/// `$WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec`, else `~/.cache/warpspec`
/// (`%LOCALAPPDATA%\warpspec` on Windows), as `warpspec check` chooses without `--cache-dir`
fn default_cache() -> Option<PathBuf> {
    let var = |name| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    let home = || if cfg!(windows) { var("LOCALAPPDATA") } else { var("HOME").map(|d| d.join(".cache")) };
    var("WARPSPEC_CACHE_DIR").or_else(|| Some(var("XDG_CACHE_HOME").or_else(home)?.join("warpspec")))
}

/// Where the visited index, the states and the lineage go past their shares of memory
#[derive(Clone, Debug, PartialEq, Eq)]
struct Stores {
    dir: PathBuf,
    budget: Budget,
}

impl Stores {
    fn part(&self, share: fn(Budget) -> u64) -> Config {
        Config { dir: self.dir.clone(), ram: share(self.budget) }
    }
}

/// Every directory and budget of one search, settled from one memory reading
#[derive(Clone, Debug, PartialEq, Eq)]
struct Placement {
    /// None for a table of fixed size with no spill directory, which stays in memory
    stores: Option<Stores>,
    graph: LiveSpill,
    /// The bytes a bitmap search may buffer, where the run may take that path
    bitmap: Option<usize>,
}

/// A search's storage with its directories and budgets settled. The search and its temporal
/// graph read them from here and nowhere else
#[derive(Clone, Debug)]
pub struct ResolvedStorage {
    request: Storage,
    placement: Placement,
}

impl std::ops::Deref for ResolvedStorage {
    type Target = Storage;

    fn deref(&self) -> &Storage { &self.request }
}

impl ResolvedStorage {
    pub(crate) fn index_spill(&self) -> Option<Config> { self.stores(|b| b.index) }
    pub(crate) fn state_spill(&self) -> Option<Config> { self.stores(Budget::states) }
    pub(crate) fn lineage_spill(&self) -> Option<Config> { self.stores(Budget::lineage) }

    fn stores(&self, share: fn(Budget) -> u64) -> Option<Config> {
        self.placement.stores.as_ref().map(|stores| stores.part(share))
    }

    /// Where the temporal graph goes, and the bytes it may keep in memory
    pub(crate) fn live_spill(&self) -> &LiveSpill { &self.placement.graph }

    /// The bytes the lock-free bitmap search may buffer, None where the request keeps the
    /// search off that path
    pub(crate) fn bitmap_buffers(&self) -> Option<usize> { self.placement.bitmap }
}

impl Storage {
    /// This request, or why its memory policy does not fit its table
    pub fn admit(self) -> Result<Self> {
        self.place(MemorySnapshot::Unknown)?;
        Ok(self)
    }

    /// Settles the run's directories and budgets from one reading of the memory available now. A
    /// `--spill` directory that cannot be made ends the run here, not once it is full
    pub fn resolve(self) -> Result<ResolvedStorage> {
        if let Memory::Spill { dir, .. } = &self.memory {
            std::fs::create_dir_all(dir).map_err(|e| eyre!("--spill {}: {e}", dir.display()))?;
        }
        self.resolve_with(MemorySnapshot::capture())
    }

    pub(crate) fn resolve_with(self, memory: MemorySnapshot) -> Result<ResolvedStorage> {
        self.checkpoint.validate()?;
        let placement = self.place(memory)?;
        Ok(ResolvedStorage { request: self, placement })
    }

    fn place(&self, memory: MemorySnapshot) -> Result<Placement> {
        enum Capacity { Growing, Slots, Buckets }
        let capacity = match (self.table, self.slots) {
            (Table::Compact(_), _) => Capacity::Buckets,
            (Table::Automatic | Table::Exact | Table::Wide, Some(_)) => Capacity::Slots,
            (Table::Automatic | Table::Exact | Table::Wide, None) => Capacity::Growing,
        };
        // the index, the states, the lineage log and the temporal graph all go here
        let dir = match &self.memory {
            Memory::Spill { dir, ram: _ } => dir.clone(),
            Memory::Automatic | Memory::AutoRam(_) => spill_dir(self.cache.as_deref()),
        };
        let alone = || self.live_ram.unwrap_or_else(|| graph_alone(memory));
        let stores = |budget| Some(Stores { dir: dir.clone(), budget });
        let graph = |ram| LiveSpill { dir: dir.clone(), ram };
        let shared = |total| {
            let budget = Budget::explicit(total);
            (stores(budget), graph(budget.graph))
        };
        let (stores, graph) = match (&self.memory, capacity) {
            (Memory::Automatic, Capacity::Growing) => {
                let budget = Budget::automatic(memory);
                let bitmap = self.frontier.is_none().then(|| usize::try_from(budget.states()).unwrap_or(usize::MAX));
                return Ok(Placement {
                    stores: stores(budget),
                    graph: graph(self.live_ram.unwrap_or(budget.graph)),
                    bitmap,
                });
            }
            (Memory::Automatic, Capacity::Slots | Capacity::Buckets) => (None, graph(alone())),
            (Memory::AutoRam(total), Capacity::Growing) => shared(*total),
            (Memory::AutoRam(_), Capacity::Slots | Capacity::Buckets) => {
                return Err(eyre!("automatic memory requires a growing table"));
            }
            (Memory::Spill { dir: _, ram }, Capacity::Growing | Capacity::Slots) => {
                shared(ram.unwrap_or_else(|| Budget::total(memory)))
            }
            (Memory::Spill { dir: _, ram }, Capacity::Buckets) => {
                let budget = Budget::explicit(ram.unwrap_or_else(|| Budget::total(memory)));
                (stores(budget), graph(alone()))
            }
        };
        Ok(Placement { stores, graph, bitmap: None })
    }

    /// Pass this search's policy to an isolated generated runner
    pub fn configure(&self, cmd: &mut std::process::Command) {
        if let Some(d) = &self.checkpoint.checkpoint {
            cmd.arg("--checkpoint").arg(d);
        }
        if let Some(d) = &self.checkpoint.recover {
            cmd.arg("--recover").arg(d);
        }
        if let Some(s) = self.checkpoint.checkpoint_interval {
            cmd.arg("--checkpoint-interval").arg(s.to_string());
        }
        match self.table {
            Table::Automatic => {}
            Table::Exact => { cmd.arg("--no-dense-bitmap"); }
            Table::Wide => { cmd.arg("--fp128"); }
            Table::Compact(n) => { cmd.arg("--compact").arg(n.get().to_string()); }
        }
        if let Some(n) = self.slots { cmd.arg("--slots").arg(n.to_string()); }
        if let Some(n) = self.workers { cmd.arg("--workers").arg(n.to_string()); }
        match &self.memory {
            Memory::Automatic => {}
            Memory::AutoRam(ram) => { cmd.arg("--auto-ram").arg(ram.to_string()); }
            Memory::Spill { dir, ram } => {
                cmd.arg("--spill").arg(dir);
                if let Some(ram) = ram { cmd.arg("--spill-ram").arg(ram.to_string()); }
            }
        }
<<<<<<< HEAD
        if let Some(detail) = self.graph { cmd.arg("--graph").arg(detail.name()); }
        if let Some(d) = &self.live_dir { cmd.arg("--live-spill-dir").arg(d); }
        if let Some(ram) = self.live_ram { cmd.env(crate::liveness::SPILL_RAM_ENV, ram.to_string()); }
    }

    fn partition(&self, share: fn(Budget) -> u64) -> Option<Config> {
        match &self.spill {
            Some((dir, bytes)) => Some(Config { dir: dir.clone(), ram: share(Budget::explicit(*bytes)) }),
            None => self.automatic().map(|budget| Config {
                dir: std::env::temp_dir(), ram: share(budget),
            }),
        }
    }

    pub(crate) fn index_spill(&self) -> Option<Config> { self.partition(|b| b.index) }
    pub(crate) fn state_spill(&self) -> Option<Config> { self.partition(Budget::states) }
    pub(crate) fn lineage_spill(&self) -> Option<Config> { self.partition(Budget::lineage) }

    pub(crate) fn live_spill(&self) -> Result<LiveSpill> {
        self.live_with(crate::liveness::environment_ram)
    }

    /// The liveness pass's budget, where `environment` gives the one a runner started on its
    /// own was asked for
    fn live_with(&self, environment: impl FnOnce() -> Result<Option<u64>>) -> Result<LiveSpill> {
        if !matches!(self.table, Table::Compact(_)) && let Some((dir, bytes)) = &self.spill {
            return Ok(LiveSpill { dir: dir.clone(), ram: Budget::explicit(*bytes).graph });
        }
        let asked = match self.live_ram {
            Some(ram) => Some(ram),
            None => environment()?,
        };
        let ram = asked.or_else(|| self.automatic().map(|budget| budget.graph));
        Ok(LiveSpill::within(self.live_dir.clone(), ram))
||||||| 3e86a7b80
        if self.graph { cmd.arg("--graph"); }
        if let Some(d) = &self.live_dir { cmd.arg("--live-spill-dir").arg(d); }
    }

    fn partition(&self, share: fn(Budget) -> u64) -> Option<Config> {
        match &self.spill {
            Some((dir, bytes)) => Some(Config { dir: dir.clone(), ram: share(Budget::explicit(*bytes)) }),
            None => self.automatic().map(|budget| Config {
                dir: std::env::temp_dir(), ram: share(budget),
            }),
        }
    }

    pub(crate) fn index_spill(&self) -> Option<Config> { self.partition(|b| b.index) }
    pub(crate) fn state_spill(&self) -> Option<Config> { self.partition(Budget::states) }
    pub(crate) fn lineage_spill(&self) -> Option<Config> { self.partition(Budget::lineage) }

    pub(crate) fn live_spill(&self) -> Result<LiveSpill> {
        self.live_with(|| std::env::var("WARPSPEC_LIVE_SPILL_RAM"))
    }

    fn live_with(&self, override_ram: impl FnOnce() -> Result<String, std::env::VarError>) -> Result<LiveSpill> {
        if !matches!(self.table, Table::Compact(_)) && let Some((dir, bytes)) = &self.spill {
            return Ok(LiveSpill { dir: dir.clone(), ram: Budget::explicit(*bytes).graph });
        }
        let Some(budget) = self.automatic() else {
            return LiveSpill::auto(self.live_dir.clone());
        };
        let ram = match override_ram() {
            Ok(text) => crate::spill::parse_bytes(&text).map_err(|e| eyre!("WARPSPEC_LIVE_SPILL_RAM: {e}"))?,
            Err(std::env::VarError::NotPresent) => budget.graph,
            Err(e) => return Err(eyre!("WARPSPEC_LIVE_SPILL_RAM: {e}")),
        };
        Ok(LiveSpill { dir: self.live_dir.clone().unwrap_or_else(crate::liveness::default_spill_root), ram })
=======
        if let Some(ram) = self.live_ram { cmd.arg("--live-spill-ram").arg(ram.to_string()); }
        if let Some(dir) = &self.cache { cmd.arg("--cache-dir").arg(dir); }
        if self.graph { cmd.arg("--graph"); }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }

    pub(crate) fn child(args: impl IntoIterator<Item = std::ffi::OsString>) -> Result<ResolvedStorage> {
        Self::from_args(args)?.resolve()
    }

    /// The request [`Self::configure`] passed
    fn from_args(args: impl IntoIterator<Item = std::ffi::OsString>) -> Result<Self> {
        use clap::Parser;
        use std::num::{NonZeroU64, NonZeroUsize};
        #[derive(Parser)]
        struct Args {
            #[command(flatten)]
            checkpoint: crate::CheckpointArgs,
            #[arg(long, conflicts_with_all = ["compact", "no_dense_bitmap"])]
            fp128: bool,
            #[arg(long, conflicts_with = "compact")]
            no_dense_bitmap: bool,
            #[arg(long)]
            compact: Option<BucketCount>,
            #[arg(long)]
            slots: Option<NonZeroU64>,
            #[arg(long)]
            workers: Option<NonZeroUsize>,
            #[arg(long)]
            spill: Option<PathBuf>,
            #[arg(long, requires = "spill")]
            spill_ram: Option<u64>,
            #[arg(long, conflicts_with = "spill")]
            auto_ram: Option<u64>,
            #[arg(long)]
            live_spill_ram: Option<u64>,
            #[arg(long)]
            cache_dir: Option<PathBuf>,
            #[arg(long)]
<<<<<<< HEAD
            graph: Option<GraphDetail>,
            #[arg(long)]
            live_spill_dir: Option<PathBuf>,
||||||| 3e86a7b80
            graph: bool,
            #[arg(long)]
            live_spill_dir: Option<PathBuf>,
=======
            graph: bool,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
        let args = Args::try_parse_from(args)?;
        let table = if let Some(n) = args.compact { Table::Compact(n) }
            else if args.fp128 { Table::Wide }
            else if args.no_dense_bitmap { Table::Exact }
            else { Table::Automatic };
<<<<<<< HEAD
        Self { checkpoint: args.checkpoint, table, slots: args.slots, workers: args.workers,
            spill: args.spill.zip(args.spill_ram), graph: args.graph, live_dir: args.live_spill_dir, live_ram: None }.resolve()
||||||| 3e86a7b80
        Self { checkpoint: args.checkpoint, table, slots: args.slots, frontier: args.frontier, workers: args.workers,
            spill: args.spill.zip(args.spill_ram), graph: args.graph, live_dir: args.live_spill_dir }.resolve()
=======
        let memory = match (args.spill, args.auto_ram) {
            (Some(dir), _) => Memory::Spill { dir, ram: args.spill_ram },
            (None, Some(ram)) => Memory::AutoRam(ram),
            (None, None) => Memory::Automatic,
        };
        Self { checkpoint: args.checkpoint, table, slots: args.slots, frontier: args.frontier, workers: args.workers,
            memory, live_ram: args.live_spill_ram, cache: args.cache_dir, graph: args.graph }.admit()
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The memory reading every case here uses
    const READING: MemorySnapshot = MemorySnapshot::Available(4096);

    fn buckets() -> Table { Table::Compact(16.try_into().unwrap()) }

    fn resolved(table: Table, slots: Option<u64>, memory: Memory, live_ram: Option<u64>) -> ResolvedStorage {
        let slots = slots.and_then(std::num::NonZeroU64::new);
        Storage { table, slots, memory, live_ram, cache: Some("cache".into()), ..Default::default() }.resolve_with(READING).unwrap()
    }

    #[test]
    fn every_store_has_the_graph_s_directory_for_every_request() {
        let cache = PathBuf::from("cache/v1/spill");
        let disk = || Memory::Spill { dir: "disk".into(), ram: Some(32) };
        let half = || Memory::Spill { dir: "disk".into(), ram: None };
        // the request, then the graph's directory, its budget and that under an override of 7
        let cases = [
            (Table::Automatic, None, Memory::Automatic, cache.clone(), 768, 7),
            (Table::Exact, None, Memory::Automatic, cache.clone(), 768, 7),
            (Table::Wide, None, Memory::Automatic, cache.clone(), 768, 7),
            (Table::Automatic, Some(8), Memory::Automatic, cache.clone(), 3072, 7),
            (buckets(), None, Memory::Automatic, cache.clone(), 3072, 7),
            (buckets(), Some(8), Memory::Automatic, cache.clone(), 3072, 7),
            (Table::Automatic, None, Memory::AutoRam(32), cache.clone(), 8, 8),
            (Table::Automatic, None, disk(), "disk".into(), 8, 8),
            (Table::Automatic, None, half(), "disk".into(), 512, 512),
            (Table::Automatic, Some(8), disk(), "disk".into(), 8, 8),
            (Table::Automatic, Some(8), half(), "disk".into(), 512, 512),
            (buckets(), None, disk(), "disk".into(), 3072, 7),
            (buckets(), None, half(), "disk".into(), 3072, 7),
            (buckets(), Some(8), disk(), "disk".into(), 3072, 7),
            (buckets(), Some(8), half(), "disk".into(), 3072, 7),
        ];
        for (table, slots, memory, dir, ram, overridden) in cases {
            for (live_ram, ram) in [(None, ram), (Some(7), overridden)] {
                let run = resolved(table, slots, memory.clone(), live_ram);
                assert_eq!(*run.live_spill(), LiveSpill { dir: dir.clone(), ram }, "{run:?}");
                let rest = [run.index_spill(), run.state_spill(), run.lineage_spill()];
                assert!(rest.iter().flatten().all(|store| store.dir == dir), "{run:?}");
            }
        }
    }

    #[test]
    fn files_go_to_the_cache_unless_something_else_stands_there() {
        let root = std::env::temp_dir().join(format!("warpspec-spill-home-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let at = |name: &str| root.join(name);
        // a cache nothing has made yet, and one with a spill directory in it
        std::fs::create_dir_all(at("made/v1/spill")).unwrap();
        for name in ["absent", "made"] {
            assert_eq!(spill_dir(Some(&at(name))), at(name).join("v1/spill"));
        }
        assert!(!at("absent").exists(), "choosing a directory makes none");
        // a file where either directory would be
        std::fs::create_dir_all(at("file/v1")).unwrap();
        std::fs::write(at("file/v1/spill"), "").unwrap();
        std::fs::create_dir(at("layout")).unwrap();
        std::fs::write(at("layout/v1"), "").unwrap();
        let mut foreign = vec!["file", "layout"];
        #[cfg(unix)]
        {
            std::fs::create_dir_all(at("link/v1")).unwrap();
            std::os::unix::fs::symlink(at("made"), at("link/v1/spill")).unwrap();
            foreign.push("link");
        }
        for name in foreign {
            assert_eq!(spill_dir(Some(&at(name))), std::env::temp_dir(), "{name}");
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_spill_directory_that_cannot_be_made_ends_the_run_at_once() {
        let file = std::env::temp_dir().join(format!("warpspec-spill-blocked-{}", std::process::id()));
        std::fs::write(&file, "").unwrap();
        let memory = Memory::Spill { dir: file.join("below"), ram: None };
        let why = Storage { memory, ..Default::default() }.resolve().unwrap_err().to_string();
        assert!(why.starts_with(&format!("--spill {}", file.display())), "{why}");
        std::fs::remove_file(&file).unwrap();
    }

    #[test]
    fn a_growing_table_shares_half_the_memory_with_its_graph() {
        for table in [Table::Automatic, Table::Exact, Table::Wide] {
            let run = resolved(table, None, Memory::Automatic, None);
            assert_eq!(run.index_spill().unwrap().ram, 768);
            assert_eq!(run.state_spill().unwrap().ram, 256);
            assert_eq!(run.lineage_spill().unwrap().ram, 256);
<<<<<<< HEAD
            assert_eq!(bitmap_budget().bitmap_buffers(), 256);
            let graph = run.live_with(|| Ok(None)).unwrap();
            assert_eq!((graph.dir, graph.ram), ("live".into(), 768));
            assert_eq!(run.live_with(|| Ok(Some(0))).unwrap().ram, 0);
            assert!(run.live_with(|| Err(eyre!("garbage"))).is_err());
            let asked = Storage { live_ram: Some(7), ..(*run).clone() };
            assert_eq!(asked.live_with(|| panic!()).unwrap().ram, 7);
            assert!(Storage::default().index_spill().is_none());
            assert!(Storage::default().resolve().is_err());
            drop(run);
            assert!(active().is_none());
||||||| 3e86a7b80
            assert_eq!(bitmap_budget().bitmap_buffers(), 256);
            let graph = run.live_with(|| Err(std::env::VarError::NotPresent)).unwrap();
            assert_eq!((graph.dir, graph.ram), ("live".into(), 768));
            assert_eq!(run.live_with(|| Ok("0".into())).unwrap().ram, 0);
            assert!(run.live_with(|| Ok("garbage".into())).is_err());
            assert!(Storage::default().index_spill().is_none());
            assert!(Storage::default().resolve().is_err());
            drop(run);
            assert!(active().is_none());
=======
            assert_eq!(run.bitmap_buffers(), Some(256));
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
        assert_eq!(Budget::total(MemorySnapshot::Available(0)), 0);
        assert_eq!(Budget::total(MemorySnapshot::Unknown), 4 << 30);
        assert_eq!(graph_alone(MemorySnapshot::Unknown), u64::MAX);
        for available in [0, 1, 17, 4095, 4 << 30, u64::MAX] {
            let b = Budget::automatic(MemorySnapshot::Available(available));
            assert_eq!(b.index, b.graph);
            assert!(b.index + b.graph + b.lineage() + b.states() <= available / 2);
        }
    }

    #[test]
    fn a_fixed_table_spills_only_where_the_user_says() {
        for (table, slots) in [(buckets(), None), (buckets(), Some(8)), (Table::Automatic, Some(8))] {
            let fixed = resolved(table, slots, Memory::Automatic, None);
            assert!(fixed.index_spill().is_none() && fixed.state_spill().is_none() && fixed.lineage_spill().is_none());
            assert_eq!(fixed.bitmap_buffers(), None);
            let auto = Storage { memory: Memory::AutoRam(12), ..fixed.request.clone() };
            assert!(auto.clone().admit().is_err() && auto.resolve().is_err());
            let spilled = resolved(table, slots, Memory::Spill { dir: "disk".into(), ram: Some(32) }, None);
            let index = spilled.index_spill().unwrap();
            assert_eq!((index.dir, index.ram), ("disk".into(), 16));
            assert_eq!(spilled.bitmap_buffers(), None);
        }
        let frontier = Storage { frontier: 4.try_into().ok(), ..Default::default() };
        assert_eq!(frontier.resolve().unwrap().bitmap_buffers(), None);
    }

    #[test]
    fn generated_child_round_trips_every_storage_option() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use std::process::Command;
        let round_trip = |storage: &Storage| {
            let mut cmd = Command::new("runner");
            storage.configure(&mut cmd);
            let args = std::iter::once(cmd.get_program()).chain(cmd.get_args()).map(ToOwned::to_owned);
            Storage::from_args(args).unwrap()
        };
        let spills = [None, Some(0)].map(|ram| Memory::Spill { dir: "spill files".into(), ram });
        for table in [Table::Automatic, Table::Exact, Table::Wide, buckets()] {
            for memory in [Memory::Automatic].into_iter().chain(spills.clone()) {
                let storage = Storage {
                    checkpoint: crate::CheckpointArgs { checkpoint: Some("new".into()), recover: Some("old".into()), checkpoint_interval: Some(0) },
<<<<<<< HEAD
                    table, spill, slots: Some(11.try_into().unwrap()), workers: Some(3.try_into().unwrap()), graph: Some(GraphDetail::States), live_dir: Some("live files".into()), live_ram: None,
||||||| 3e86a7b80
                    table, spill, slots: Some(11.try_into().unwrap()), frontier: Some(7.try_into().unwrap()), workers: Some(3.try_into().unwrap()), graph: true, live_dir: Some("live files".into()),
=======
                    table, memory, slots: Some(11.try_into().unwrap()), frontier: Some(7.try_into().unwrap()), workers: Some(3.try_into().unwrap()), live_ram: Some(5), cache: Some("cache files".into()), graph: true,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                };
                assert_eq!(round_trip(&storage), storage);
            }
        }
        let auto = Storage { memory: Memory::AutoRam(9), ..Default::default() };
        assert_eq!(round_trip(&auto), auto);
        for (text, valid) in [("0", false), ("15", false), ("16", true), ("4294967296", true), ("4294967297", false)] {
            let parsed = Storage::from_args(["runner", "--compact", text].map(Into::into));
            assert_eq!(parsed.is_ok(), valid, "{text}");
        }
        for flags in [&["--spill-ram", "4"][..], &["--spill", "disk", "--auto-ram", "4"], &["--checkpoint-interval", "3"], &["--fp128", "--no-dense-bitmap"]] {
            assert!(Storage::child(std::iter::once(&"runner").chain(flags).map(Into::into)).is_err(), "{flags:?}");
        }
    }

    #[test]
    fn spill_budget_sub_allocations_stay_within_total_ram() {
        for ram in [0u64, 1, 3, 4, 7, 1024, 8 * 1024 * 1024, 1 << 32] {
            let storage = resolved(Table::Automatic, None, Memory::Spill { dir: "spill".into(), ram: Some(ram) }, None);
            let index = storage.index_spill().unwrap().ram;
            let state = storage.state_spill().unwrap().ram;
            let lineage = storage.lineage_spill().unwrap().ram;
            let live = storage.live_spill().ram;
            let total = index + state + lineage + live;
            assert!(total <= ram, "ram={ram}: index={index} state={state} lineage={lineage} live={live} sum={total}");
            assert!(state + lineage <= ram / 4 + 1, "ram={ram}: state={state} lineage={lineage}");
        }
    }
}
