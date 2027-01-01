//! Resource and option constraints established before startup.
use crate::request::{Features, Mode, Request, Table};
use crate::runner::storage::{self, Memory, Storage, Table as Keys};
use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use warpspec_gen::pipeline::types::GenerationLimit;
use warpspec_interp::{self as interp, LiveEffects, ReadyRun, Stop};

pub(super) enum Refusal {
    Storage(String),
    Feature(&'static str),
}

impl Refusal {
    pub(super) fn stop(self, tlc: bool) -> Stop {
        let flag = match self {
            Self::Storage(why) => return Stop::Unsupported(why),
            Self::Feature(f) => f,
        };
        let flag = if tlc { tlc_flag(flag) } else { flag };
        Stop::Unsupported(format!("option {flag} is not supported"))
    }
}

/// How `warpspec tlc` spells `check`'s option `flag`
pub(super) fn tlc_flag(flag: &'static str) -> &'static str {
    match flag {
        "--checkpoint-interval" => "-checkpoint",
        "--dump-dot" | "--dump-states" => "-dump",
        "--dump-trace-json" | "--dump-trace-tla" => "-dumpTrace",
        "--diff-trace" => "-difftrace",
        _ => flag.strip_prefix('-').unwrap_or(flag),
    }
}

#[derive(Default)]
pub(super) struct Plan {
    pub(super) storage: Storage,
    pub(super) depth: Option<NonZeroU32>,
    pub(super) live_spill_ram: Option<u64>,
    /// Whether the check builds a temporal graph under `live_spill_ram`, known once it loads
    pub(super) spills_graph: bool,
    /// Every option given that only a CPU search has
    pub(super) cpu_only: Vec<CpuOnly>,
    /// The option that reads the whole state graph
    pub(super) graph: Option<&'static str>,
    /// Whether the check writes its state graph as Graphviz DOT, whose nodes TLC labels
    draws_graph: bool,
}

/// An option only a CPU search has, which keeps a check off the GPU
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CpuOnly {
    Continue,
    /// The dump or coverage flag that reads the whole state graph
    Graph(&'static str),
    Dfid,
    AutoRam,
    Spill,
    Compact,
    Fp128,
    NoDenseBitmap,
    Frontier,
    Slots,
    Threads,
}

impl CpuOnly {
    pub(super) fn flag(self) -> &'static str {
        match self {
            Self::Continue => "--continue",
            Self::Graph(flag) => flag,
            Self::Dfid => "--dfid",
            Self::AutoRam => "--auto-ram",
            Self::Spill => "--spill",
            Self::Compact => "--compact",
            Self::Fp128 => "--fp128",
            Self::NoDenseBitmap => "--no-dense-bitmap",
            Self::Frontier => "--frontier",
            Self::Slots => "--slots",
            Self::Threads => "--threads",
        }
    }
}

impl Plan {
    /// Why the interpreter cannot search for this check whatever the spec, if anything
    pub(super) fn needs_compiled(&self) -> Option<&'static str> {
        if self.storage.checkpoint.active() {
            Some("checkpoint recovery requires a compiled CPU search")
        } else if matches!(self.storage.table, Keys::Compact(_))
            || self.storage.spill.is_some()
            || self.storage.frontier.is_some()
        {
            Some("compact tables, spill budgets and fixed frontiers require a compiled CPU search")
        } else if self.spills_graph {
            Some("WARPSPEC_LIVE_SPILL_RAM requires a compiled CPU search, whose graph can spill")
        } else {
            None
        }
    }

    /// Why no engine can check `ready`'s spec under these options, if anything
    pub(super) fn refuses(&self, ready: &ReadyRun<'_, LiveEffects>) -> Option<String> {
        if matches!(self.storage.table, Keys::Compact(_)) && ready.has_view() {
            return Some(warpspec_lir::meta::ViewMode::Compact.why().into());
        }
        (self.draws_graph && ready.has_alias()).then(|| {
            "a DOT state graph under the cfg's ALIAS is not supported: TLC labels each node with \
             the ALIAS's value, evaluating it once more for each state, and this graph holds the \
             variables"
                .into()
        })
    }

    /// Whether an effect-free run of the interpreter beside this check can answer in its
    /// place: a breadth-first search with no file of the command's own to write, on storage
    /// the interpreter has, and with no user-requested compile budget that must stop the check
    pub(super) fn probed(&self, r: &Request) -> bool {
        matches!(r.mode, Mode::Bfs)
            && self.graph.is_none()
            && r.dumps.traces().next().is_none()
            && self.needs_compiled().is_none()
            && !matches!(r.compile.max_temps, Some(GenerationLimit::Requested(_)))
            && !r.compile.locks_capacity()
            && r.compile.max_code_bytes.is_none()
    }
}

pub(super) fn preflight(r: &Request) -> Result<Plan, Refusal> {
    // these searches print and record their own traces
    if matches!(r.mode, Mode::Continue | Mode::Walk(_))
        && let Some(flag) = r.dumps.trace_flag()
    {
        return Err(Refusal::Feature(flag));
    }
    let depth = match &r.mode {
        Mode::Bfs => None,
        Mode::Continue => None,
        Mode::Dfid(n) if n.get() < 2 => {
            return Err(Refusal::Storage(
                "DFID needs a depth of at least two states".into(),
            ));
        }
        Mode::Dfid(n) => Some(*n),
        Mode::Walk(_) => None,
    };
    let Features {
        install_nvrtc,
        fp128,
        no_dense_bitmap,
        frontier,
        gpu_device,
        auto_ram,
        checkpoint,
        checkpoint_interval,
        recover,
        // omits long traces from the report, which changes no search
        trace_limit: _,
        build_only: _,
        gpu_report: _,
    } = &r.features;
    for (requested, flag) in [
        (*install_nvrtc, "--install-nvrtc"),
        (gpu_device.is_some(), "--gpu-device"),
    ] {
        if requested {
            return Err(Refusal::Feature(flag));
        }
    }
    let plain = if *fp128 {
        Keys::Wide
    } else if *no_dense_bitmap {
        Keys::Exact
    } else {
        Keys::Automatic
    };
    let (table, slots) = match r.storage.table {
        Table::Compact {
            buckets,
            level_slots,
        } => (Keys::Compact(buckets), level_slots),
        Table::Fixed(n) => (plain, Some(n)),
        Table::Growing => (plain, None),
    };
    let memory = match (&r.storage.spill, auto_ram) {
        (None, None) => Memory::Automatic,
        (None, Some(bytes)) => Memory::AutoRam(*bytes),
        (Some(spill), None) => Memory::Spill {
            dir: spill.dir.clone(),
            ram: spill.ram,
        },
        (Some(_), Some(_)) => {
            return Err(Refusal::Storage("--auto-ram conflicts with --spill".into()));
        }
    };
    let workers = if depth.is_some() {
        1
    } else {
        r.options.workers
    };
    let graph = r.dumps.graph_flag();
    let cpu_only = [
        matches!(r.mode, Mode::Continue).then_some(CpuOnly::Continue),
        graph.map(CpuOnly::Graph),
        depth.is_some().then_some(CpuOnly::Dfid),
        matches!(memory, Memory::AutoRam(_)).then_some(CpuOnly::AutoRam),
        matches!(memory, Memory::Spill { .. }).then_some(CpuOnly::Spill),
        matches!(table, Keys::Compact(_)).then_some(CpuOnly::Compact),
        matches!(table, Keys::Wide).then_some(CpuOnly::Fp128),
        matches!(table, Keys::Exact).then_some(CpuOnly::NoDenseBitmap),
        frontier.is_some().then_some(CpuOnly::Frontier),
        (slots.is_some() && !matches!(table, Keys::Compact(_))).then_some(CpuOnly::Slots),
        (workers > 1 && r.options.worker_choice == interp::WorkerChoice::Requested)
            .then_some(CpuOnly::Threads),
    ]
    .into_iter()
    .flatten()
    .collect();
    let checkpoint = warpspec_host::CheckpointArgs {
        checkpoint: checkpoint.clone(),
        recover: recover.clone(),
        checkpoint_interval: *checkpoint_interval,
    };
    if let Err(err) = checkpoint.validate() {
        return Err(Refusal::Storage(err.to_string()));
    }
    if depth.is_some() && checkpoint.active() {
        return Err(Refusal::Storage(
            "checkpoint recovery is not supported with --dfid".into(),
        ));
    }
    if matches!(r.mode, Mode::Walk(_)) && checkpoint.active() {
        return Err(Refusal::Storage(
            "checkpoint recovery is not supported with simulation".into(),
        ));
    }
    let storage = storage::policy(
        Storage {
            table,
            slots: slots.and_then(NonZeroU64::new),
            frontier: frontier.and_then(NonZeroU64::new),
            workers: NonZeroUsize::new(workers as usize),
            spill: None,
            checkpoint,
            graph: graph.is_some(),
            live_dir: None,
        },
        memory,
    )
    .map_err(|e| Refusal::Storage(e.to_string()))?;
    Ok(Plan {
        storage,
        depth,
        live_spill_ram: r.storage.live_spill_ram,
        spills_graph: false,
        cpu_only,
        graph,
        draws_graph: r
            .dumps
            .state
            .as_ref()
            .is_some_and(|d| matches!(d.format, interp::DumpFormat::Dot { .. })),
    })
}
