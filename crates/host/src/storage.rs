//! How much a search may keep, and where: its key representation, capacities, workers and
//! spill files

use std::cell::RefCell;
use std::rc::{Rc, Weak};
use std::path::PathBuf;
use warpspec_store::memory::{Memory, MemorySnapshot};
use warpspec_store::spill::Config;
use crate::liveness::LiveSpill;

use color_eyre::eyre::{Report, Result, ensure, eyre};

/// The budget of a run where the system reports no memory available
const RAM_FALLBACK: u64 = 4 << 30;

/// The memory a run without a budget of its own may take before it goes on in files: half of
/// what is available when it starts
pub fn default_ram() -> u64 { Budget::total(MemorySnapshot::capture()) }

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

/// What reads the whole state graph a finished search returns
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum GraphReader {
    /// A state dump alone
    Dump,
    /// The generated and distinct states of each action, beside a dump or not
    Coverage,
}

impl GraphReader {
    fn name(self) -> &'static str {
        match self {
            Self::Dump => "dump",
            Self::Coverage => "coverage",
        }
    }
}

/// Resource limits for a single ordered search, independent of its verdict request
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Storage {
    /// Save or recover a level boundary of the ordered CPU search
    pub checkpoint: crate::CheckpointArgs,
    /// Key representation
    pub table: Table,
    /// Fixed capacity, per level for compact searches
    pub slots: Option<std::num::NonZeroU64>,
    /// Maximum discoveries on a single level
    pub frontier: Option<std::num::NonZeroU64>,
    /// Maximum workers for independent parent expansions
    pub workers: Option<std::num::NonZeroUsize>,
    /// Spill directory and resident index budget in bytes
    pub spill: Option<(PathBuf, u64)>,
    /// Return the whole state graph with a finished search, for this reader
    pub graph: Option<GraphReader>,
    /// Where the liveness pass spills when no spill directory is set, the default cache's
    /// spill directory when None
    pub live_dir: Option<PathBuf>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Budget {
    index: u64,
    graph: u64,
    history: u64,
}

impl Budget {
    fn total(snapshot: MemorySnapshot) -> u64 { snapshot.half().unwrap_or(RAM_FALLBACK) }

    fn automatic(snapshot: MemorySnapshot) -> Self {
        let total = Self::total(snapshot);
        let history = total / 4;
        let share = (total - history) / 2;
        Self { index: share, graph: share, history }
    }

    fn explicit(total: u64) -> Self {
        Self { index: total / 2, graph: total / 4, history: total / 4 }
    }

    fn lineage(self) -> u64 { self.history / 2 }
    fn states(self) -> u64 { self.history - self.lineage() }

    pub(crate) fn bitmap_buffers(self) -> usize {
        usize::try_from(self.states()).unwrap_or(usize::MAX)
    }
}

struct Admission {
    request: Storage,
    automatic: Option<Budget>,
}

thread_local! {
    static ACTIVE: RefCell<Weak<Admission>> = const { RefCell::new(Weak::new()) };
}

fn active() -> Option<Rc<Admission>> {
    ACTIVE.with_borrow(Weak::upgrade)
}

/// Only the coordinator opens stores and starts bitmap runs. Its sole strong
/// reference expires on return or unwind. Workers receive bounded buffers.
pub struct ResolvedStorage(Rc<Admission>);

impl std::ops::Deref for ResolvedStorage {
    type Target = Storage;

    fn deref(&self) -> &Storage { &self.0.request }
}

pub(crate) fn bitmap_budget() -> Budget {
    active().and_then(|run| run.automatic).unwrap_or_else(|| Budget::automatic(MemorySnapshot::capture()))
}

impl Storage {
    fn growing(&self) -> bool {
        self.slots.is_none() && !matches!(self.table, Table::Compact(_))
    }

    pub fn with_memory(mut self, memory: Memory) -> Result<Self> {
        ensure!(self.spill.is_none(), "duplicate spill policy");
        self.spill = match memory {
            Memory::Automatic => None,
            Memory::AutoRam(bytes) => {
                ensure!(self.growing(), "automatic memory requires a growing table");
                Some((std::env::temp_dir(), bytes))
            }
            Memory::Spill { dir, ram } => Some((dir, ram.unwrap_or_else(default_ram))),
        };
        Ok(self)
    }

    pub fn resolve(self) -> Result<ResolvedStorage> {
        self.resolve_with(MemorySnapshot::capture)
    }

    pub(crate) fn resolve_with(self, capture: impl FnOnce() -> MemorySnapshot) -> Result<ResolvedStorage> {
        self.checkpoint.validate()?;
        ensure!(active().is_none(), "a storage budget is already active on this coordinator");
        let automatic = (self.spill.is_none() && self.growing()).then(|| Budget::automatic(capture()));
        let run = Rc::new(Admission { request: self, automatic });
        ACTIVE.set(Rc::downgrade(&run));
        Ok(ResolvedStorage(run))
    }

    fn automatic(&self) -> Option<Budget> {
        active().filter(|run| std::ptr::eq(&run.request, self))?.automatic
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
        if let Some(n) = self.frontier { cmd.arg("--frontier").arg(n.to_string()); }
        if let Some(n) = self.workers { cmd.arg("--workers").arg(n.to_string()); }
        if let Some((dir, ram)) = &self.spill {
            cmd.arg("--spill").arg(dir).arg("--spill-ram").arg(ram.to_string());
        }
        if let Some(reader) = self.graph { cmd.arg("--graph").arg(reader.name()); }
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
    }

    pub(crate) fn child(args: impl IntoIterator<Item = std::ffi::OsString>) -> Result<ResolvedStorage> {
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
            frontier: Option<NonZeroU64>,
            #[arg(long)]
            workers: Option<NonZeroUsize>,
            #[arg(long, requires = "spill_ram")]
            spill: Option<PathBuf>,
            #[arg(long, requires = "spill")]
            spill_ram: Option<u64>,
            #[arg(long)]
            graph: Option<GraphReader>,
            #[arg(long)]
            live_spill_dir: Option<PathBuf>,
        }
        let args = Args::try_parse_from(args)?;
        let table = if let Some(n) = args.compact { Table::Compact(n) }
            else if args.fp128 { Table::Wide }
            else if args.no_dense_bitmap { Table::Exact }
            else { Table::Automatic };
        Self { checkpoint: args.checkpoint, table, slots: args.slots, frontier: args.frontier, workers: args.workers,
            spill: args.spill.zip(args.spill_ram), graph: args.graph, live_dir: args.live_spill_dir }.resolve()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn automatic_budget_is_one_snapshot_for_all_consumers() {
        for table in [Table::Automatic, Table::Exact, Table::Wide] {
            let request = Storage { table, live_dir: Some("live".into()), ..Default::default() }
                .with_memory(Memory::Automatic).unwrap();
            assert!(request.spill.is_none());
            let run = request.resolve_with(|| MemorySnapshot::Available(4096)).unwrap();
            assert_eq!(run.index_spill().unwrap().ram, 768);
            assert_eq!(run.state_spill().unwrap().ram, 256);
            assert_eq!(run.lineage_spill().unwrap().ram, 256);
            assert_eq!(bitmap_budget().bitmap_buffers(), 256);
            let graph = run.live_with(|| Err(std::env::VarError::NotPresent)).unwrap();
            assert_eq!((graph.dir, graph.ram), ("live".into(), 768));
            assert_eq!(run.live_with(|| Ok("0".into())).unwrap().ram, 0);
            assert!(run.live_with(|| Ok("garbage".into())).is_err());
            assert!(Storage::default().index_spill().is_none());
            assert!(Storage::default().resolve().is_err());
            drop(run);
            assert!(active().is_none());
        }
        assert_eq!(Budget::total(MemorySnapshot::Available(0)), 0);
        assert_eq!(Budget::total(MemorySnapshot::Unknown), 4 << 30);
        for available in [0, 1, 17, 4095, 4 << 30, u64::MAX] {
            let b = Budget::automatic(MemorySnapshot::Available(available));
            assert_eq!(b.index, b.graph);
            assert!(b.index + b.graph + b.lineage() + b.states() <= available / 2);
        }
    }

    #[test]
    fn fixed_and_explicit_limits_do_not_probe_automatic_memory() {
        for request in [
            Storage { table: Table::Compact(16.try_into().unwrap()), ..Default::default() },
            Storage { slots: 8.try_into().ok(), ..Default::default() },
        ] {
            assert!(request.clone().with_memory(Memory::AutoRam(12)).is_err());
            let fixed = request.resolve_with(|| panic!()).unwrap();
            assert!(fixed.index_spill().is_none());
        }
        let explicit = Storage::default().with_memory(Memory::Spill { dir: "disk".into(), ram: Some(32) }).unwrap();
        assert!(explicit.clone().with_memory(Memory::Automatic).is_err());
        let run = explicit.resolve_with(|| panic!()).unwrap();
        let graph = run.live_with(|| panic!()).unwrap();
        assert_eq!((graph.dir, graph.ram), ("disk".into(), 8));
        assert_eq!(run.index_spill().unwrap().ram, 16);
        assert!(Storage::default().resolve().is_err());
        drop(run);
        for flags in [["--spill", "disk"], ["--spill-ram", "4"], ["--checkpoint-interval", "3"], ["--fp128", "--no-dense-bitmap"]] {
            assert!(Storage::child(["runner", flags[0], flags[1]].map(Into::into)).is_err());
        }
    }

    #[test]
    fn generated_child_round_trips_every_storage_option() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use std::process::Command;
        for table in [Table::Automatic, Table::Exact, Table::Wide, Table::Compact(16.try_into().unwrap())] {
            for spill in [None, Some((PathBuf::from("spill files"), 0))] {
                let storage = Storage {
                    checkpoint: crate::CheckpointArgs { checkpoint: Some("new".into()), recover: Some("old".into()), checkpoint_interval: Some(0) },
                    table, spill, slots: Some(11.try_into().unwrap()), frontier: Some(7.try_into().unwrap()), workers: Some(3.try_into().unwrap()), graph: Some(GraphReader::Coverage), live_dir: Some("live files".into()),
                };
                let mut cmd = Command::new("runner");
                storage.configure(&mut cmd);
                let args = std::iter::once(cmd.get_program()).chain(cmd.get_args()).map(ToOwned::to_owned);
                assert_eq!(*Storage::child(args).unwrap(), storage);
            }
        }
        for (text, valid) in [("0", false), ("15", false), ("16", true), ("4294967296", true), ("4294967297", false)] {
            let parsed = Storage::child(["runner", "--compact", text].map(Into::into));
            assert_eq!(parsed.is_ok(), valid, "{text}");
        }
    }

    #[test]
    fn spill_budget_sub_allocations_stay_within_total_ram() {
        for ram in [0u64, 1, 3, 4, 7, 1024, 8 * 1024 * 1024, 1 << 32] {
            let storage = Storage { spill: Some((PathBuf::from("spill"), ram)), ..Default::default() };
            let index = storage.index_spill().unwrap().ram;
            let state = storage.state_spill().unwrap().ram;
            let lineage = storage.lineage_spill().unwrap().ram;
            let live = storage.live_spill().unwrap().ram;
            let total = index + state + lineage + live;
            assert!(total <= ram, "ram={ram}: index={index} state={state} lineage={lineage} live={live} sum={total}");
            assert!(state + lineage <= ram / 4 + 1, "ram={ram}: state={state} lineage={lineage}");
        }
    }
}
