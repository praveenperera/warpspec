//! How much a search may keep, and where: its key representation, capacities, workers and
//! spill files

use std::path::PathBuf;

use color_eyre::eyre::{Report, Result, eyre};

/// The budget of a run where the system reports no memory available
const RAM_FALLBACK: u64 = 4 << 30;

/// The memory a run without a budget of its own may take before it goes on in files: half of
/// what is available when it starts
pub fn default_ram() -> u64 { crate::memory::available().map_or(RAM_FALLBACK, |a| a / 2) }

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
    /// Return the whole state graph with a finished search, for a state dump or action coverage
    pub graph: bool,
    /// Where the liveness pass spills when no spill directory is set, the default cache's
    /// spill directory when None
    pub live_dir: Option<PathBuf>,
}

impl Storage {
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
        if self.graph { cmd.arg("--graph"); }
        if let Some(d) = &self.live_dir { cmd.arg("--live-spill-dir").arg(d); }
    }

    /// Where the visited index goes past half the spill budget, and that half
    pub(crate) fn index_spill(&self) -> Option<warpspec_store::spill::Config> {
        self.spill.as_ref().map(|(dir, ram)| warpspec_store::spill::Config { dir: dir.clone(), ram: ram / 2 })
    }

    /// Where the discovered states go past their half of the quarter spill budget
    pub(crate) fn state_spill(&self) -> Option<warpspec_store::spill::Config> {
        self.spill.as_ref().map(|(dir, ram)| {
            let quarter = ram / 4;
            warpspec_store::spill::Config { dir: dir.clone(), ram: quarter - quarter / 2 }
        })
    }

    /// Where the lineage log goes past its half of the quarter spill budget
    pub(crate) fn lineage_spill(&self) -> Option<warpspec_store::spill::Config> {
        self.spill.as_ref().map(|(dir, ram)| {
            warpspec_store::spill::Config { dir: dir.clone(), ram: (ram / 4) / 2 }
        })
    }

    /// Where and within how much memory the search records the liveness graph: the spill
    /// directory and the rest of the budget, unless they are the compact set's, else the pass's
    /// own
    pub(crate) fn live_spill(&self) -> Result<crate::liveness::LiveSpill> {
        match (&self.table, &self.spill) {
            (Table::Automatic | Table::Exact | Table::Wide, Some((dir, ram))) => {
                Ok(crate::liveness::LiveSpill { dir: dir.clone(), ram: ram / 4 })
            }
            (Table::Compact(_), Some(_)) | (_, None) => crate::liveness::LiveSpill::auto(self.live_dir.clone()),
        }
    }

    pub(crate) fn child(args: impl IntoIterator<Item = std::ffi::OsString>) -> Result<Self> {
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
            graph: bool,
            #[arg(long)]
            live_spill_dir: Option<PathBuf>,
        }
        let args = Args::try_parse_from(args)?;
        let table = if let Some(n) = args.compact { Table::Compact(n) }
            else if args.fp128 { Table::Wide }
            else if args.no_dense_bitmap { Table::Exact }
            else { Table::Automatic };
        Ok(Self { checkpoint: args.checkpoint, table, slots: args.slots, frontier: args.frontier, workers: args.workers,
            spill: args.spill.zip(args.spill_ram), graph: args.graph, live_dir: args.live_spill_dir })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_child_round_trips_every_storage_option() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use std::process::Command;
        for table in [Table::Automatic, Table::Exact, Table::Wide, Table::Compact(16.try_into().unwrap())] {
            for spill in [None, Some((PathBuf::from("spill files"), 0))] {
                let storage = Storage {
                    checkpoint: crate::CheckpointArgs { checkpoint: Some("new".into()), recover: Some("old".into()), checkpoint_interval: Some(0) },
                    table, spill, slots: Some(11.try_into().unwrap()), frontier: Some(7.try_into().unwrap()), workers: Some(3.try_into().unwrap()), graph: true, live_dir: Some("live files".into()),
                };
                let mut cmd = Command::new("runner");
                storage.configure(&mut cmd);
                let args = std::iter::once(cmd.get_program()).chain(cmd.get_args()).map(ToOwned::to_owned);
                assert_eq!(Storage::child(args).unwrap(), storage);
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
