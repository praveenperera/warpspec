//! What a check's options admit, decided once before startup ([`preflight`]) and joined once with
//! the spec that loaded ([`Plan::load`]).
//!
//! [`MayInterpret`] has no constructor outside this file, so a caller that hands a check to the
//! interpreter holds the decision made here rather than one of its own
use super::room::{Room, StorageOption};
use super::{Route, tier0::Alone};
use crate::request::settings::{GraphBudget, LiveSpillRam, Note};
use crate::request::{Asked, Backend, Cpu, CpuChoice, Features, Mode, Request, Table};
use crate::runner::storage::{Storage, Table as Keys};
use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use warpspec_gen::pipeline::types::GenerationLimit;
use warpspec_host::Memory;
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
        _ => flag.strip_prefix('-').unwrap_or(flag),
    }
}

/// Proof that the interpreter may search for a check, and within what
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MayInterpret {
    pub(super) room: Room,
}

impl MayInterpret {
    /// Random walks keep no table of states, so no storage option bounds the interpreter's
    pub(super) fn walks() -> Self {
        Self {
            room: Room::default(),
        }
    }

    pub(crate) fn room(self) -> Room {
        self.room
    }
}

/// Why only a compiled search may answer, which bars the interpreter from the check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NeedsCompiled {
    /// A search that saves checkpoints
    Checkpoint,
    /// A search that goes on from one
    Recover,
    /// A compact table, a spill budget or a fixed frontier for the interpreter the command names
    Named,
    /// A compact table for a temporal check, whose graph needs the states it drops
    CompactLiveness,
}

impl NeedsCompiled {
    pub(super) fn why(self) -> &'static str {
        match self {
            Self::Checkpoint | Self::Recover => {
                "checkpoint recovery requires a compiled CPU search"
            }
            Self::Named => {
                "compact tables, spill budgets and fixed frontiers require a compiled CPU search"
            }
            Self::CompactLiveness => {
                "--compact with temporal properties requires a compiled CPU search"
            }
        }
    }
}

/// The option that makes a compiled search keep its states another way than the interpreter does
fn stores(asked: &Asked<'_>) -> Option<StorageOption> {
    let Features {
        auto_ram, frontier, ..
    } = asked.features;
    match asked.storage.table {
        Table::Compact { .. } => Some(StorageOption::Compact),
        Table::Fixed(_) | Table::Growing => match &asked.storage.spill {
            Some(spill) if spill.ram.is_some() => Some(StorageOption::SpillRam),
            Some(_) => Some(StorageOption::Spill),
            None if auto_ram.is_some() => Some(StorageOption::AutoRam),
            None => frontier
                .is_some_and(|states| states > 0)
                .then_some(StorageOption::Frontier),
        },
    }
}

/// The option that keeps the interpreter from searching whatever the spec
fn needs_compiled(asked: &Asked<'_>) -> Option<NeedsCompiled> {
    let Features {
        checkpoint,
        recover,
        ..
    } = asked.features;
    let named = match asked.backend {
        Backend::Automatic { cpu, .. } | Backend::Cpu(cpu) => cpu == Cpu::Interp,
        Backend::Gpu { .. } => false,
    };
    if recover.is_some() {
        Some(NeedsCompiled::Recover)
    } else if checkpoint.is_some() {
        Some(NeedsCompiled::Checkpoint)
    } else {
        (named && stores(asked).is_some()).then_some(NeedsCompiled::Named)
    }
}

/// Why no effect-free run of the interpreter beside a check can answer in its place
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unprobed {
    Continue,
    Dfid,
    Walk,
    /// A state dump or coverage, which the command writes from its own search
    Graph,
    /// A counterexample file of the command's own
    TraceFile,
    /// A compile budget of the user's that must stop the check
    CompileBudget,
    /// The command compiles or reports, and searches nothing
    NoSearch,
    Barred(NeedsCompiled),
    /// An option that would seldom take effect beside a probe that answers first
    Stored,
}

impl Unprobed {
    /// Why no probe runs beside the search `asked` for, if none does
    pub(crate) fn of(asked: &Asked<'_>) -> Option<Self> {
        match asked.mode {
            Mode::Bfs => {}
            Mode::Continue => return Some(Self::Continue),
            Mode::Dfid(_) => return Some(Self::Dfid),
            Mode::Walk(_) => return Some(Self::Walk),
        }
        let compile = asked.compile;
        if asked.features.build_only || asked.features.gpu_report {
            Some(Self::NoSearch)
        } else if asked.dumps.graph_flag().is_some() {
            Some(Self::Graph)
        } else if asked.dumps.traces().next().is_some() {
            Some(Self::TraceFile)
        } else if let Some(barred) = needs_compiled(asked) {
            Some(Self::Barred(barred))
        } else if stores(asked).is_some() {
            Some(Self::Stored)
        } else if matches!(compile.max_temps, Some(GenerationLimit::Requested(_)))
            || compile.locks_capacity()
            || compile.max_code_bytes.is_some()
        {
            Some(Self::CompileBudget)
        } else {
            None
        }
    }

    pub(crate) fn why(self) -> &'static str {
        match self {
            Self::Continue => "a continued search runs on one engine",
            Self::Dfid => "a depth-first search runs on one engine",
            Self::Walk => "random walks run on one engine",
            Self::Graph => "a state dump or coverage follows one engine's search",
            Self::TraceFile => "one engine alone writes a counterexample file",
            Self::CompileBudget => {
                "a compile budget must stop the check whatever the interpreter finds"
            }
            Self::NoSearch => "this command searches nothing",
            Self::Barred(barred) => barred.why(),
            Self::Stored => "a storage option is for the compiled search",
        }
    }
}

/// What the command line alone decides, fixed before the spec loads
#[derive(Default)]
pub(super) struct Plan {
    pub(super) storage: Storage,
    pub(super) depth: Option<NonZeroU32>,
    /// The option that bars the interpreter whatever the spec
    pub(super) barred: Option<NeedsCompiled>,
    pub(super) live_spill_ram: LiveSpillRam,
    /// How much the options let a search keep that a fixed table bounds
    pub(super) room: Room,
    /// Whether an option makes a compiled search keep its states another way
    pub(super) stored: bool,
    /// Every option given that only a CPU search has
    pub(super) cpu_only: Vec<CpuOnly>,
    /// The option that reads the whole state graph
    pub(super) graph: Option<&'static str>,
    /// Whether the check writes its state graph as Graphviz DOT, whose nodes TLC labels
    pub(super) draws_graph: bool,
    /// Whether an effect-free run of the interpreter beside this check can answer in its place
    pub(super) probes: bool,
    /// Whether a CPU engine may answer
    pub(super) admits_cpu: bool,
    /// Whether TLC's message stream takes its runtime events from the interpreter at once,
    /// where a compiled engine was not asked for
    pub(super) streams_from_interpreter: bool,
}

/// A [`Plan`] joined with the spec that loaded, which settles who may search for the check
pub(super) struct DispatchPlan<'a> {
    pub(super) options: &'a Plan,
    /// How much the options let this spec's search keep
    pub(super) room: Room,
    interpreter: Result<MayInterpret, NeedsCompiled>,
    graph_budget: Option<GraphBudget>,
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
    /// What a probe beside the check may keep, none where no probe runs
    pub(super) fn probe(&self) -> Option<Room> {
        self.probes.then_some(self.room)
    }

    /// The room a spec's search has. A fixed table leaves it all where `bounded_by_slots` says
    /// it bounds none of the spec's checks
    pub(super) fn room(&self, bounded_by_slots: bool) -> Room {
        if bounded_by_slots {
            self.room
        } else {
            self.room.past_table()
        }
    }

    /// Whether the interpreter has what the options ask for whatever the spec, within `room`
    fn interpreter(&self, room: Room) -> Result<MayInterpret, NeedsCompiled> {
        match self.barred {
            Some(barred) => Err(barred),
            None => Ok(MayInterpret { room }),
        }
    }

    /// Whether a spec that builds a temporal graph, as `has_liveness` says, builds it under
    /// `WARPSPEC_LIVE_SPILL_RAM`, a budget only the compiled CPU search can spill past
    pub(super) fn spills_graph(&self, has_liveness: bool) -> bool {
        has_liveness && !matches!(self.live_spill_ram, LiveSpillRam::Unset)
    }

    /// The budget of the temporal graph a spec builds, as `has_liveness` says
    fn graph_budget(&self, has_liveness: bool) -> Option<GraphBudget> {
        if has_liveness && matches!(self.storage.memory, Memory::Spill { .. }) {
            Some(GraphBudget::Spill)
        } else {
            self.spills_graph(has_liveness)
                .then_some(GraphBudget::Environment)
        }
    }

    /// Whether the table these options choose cannot key a spec's VIEW, as `has_view` says it has
    pub(super) fn refuses_view(&self, has_view: bool) -> bool {
        has_view && matches!(self.storage.table, Keys::Compact(_))
    }

    /// The storage a breadth-first search of this check runs on. A fixed table bounds only the
    /// search TLC would bound, as `bounded_by_slots` says of the spec's checks
    pub(super) fn search_storage(&self, bounded_by_slots: bool) -> Storage {
        let compact = matches!(self.storage.table, Keys::Compact(_));
        Storage {
            slots: self.storage.slots.filter(|_| compact || bounded_by_slots),
            ..self.storage.clone()
        }
    }

    /// This plan for the spec `ready` loaded, or why no engine can check it under these options
    pub(super) fn load(
        &self,
        ready: &ReadyRun<'_, LiveEffects>,
    ) -> Result<DispatchPlan<'_>, String> {
        if self.refuses_view(ready.has_view()) {
            return Err(warpspec_lir::meta::ViewMode::Compact.why().into());
        }
        if self.draws_graph && ready.has_alias() {
            return Err(
                "a DOT state graph under the cfg's ALIAS is not supported: TLC labels each node \
                 with the ALIAS's value, evaluating it once more for each state, and this graph \
                 holds the variables"
                    .into(),
            );
        }
        if ready.has_liveness()
            && let LiveSpillRam::Invalid(invalid) = &self.live_spill_ram
        {
            return Err(invalid.to_string());
        }
        let graph_budget = self.graph_budget(ready.has_liveness());
        let room = self.room(ready.bounded_by_slots());
        let interpreter = match self.storage.table {
            // without variables there is no search, so there is nothing to save
            _ if ready.is_stateless() && self.barred == Some(NeedsCompiled::Checkpoint) => {
                Ok(MayInterpret { room })
            }
            Keys::Compact(_) if ready.has_liveness() => {
                Err(self.barred.unwrap_or(NeedsCompiled::CompactLiveness))
            }
            Keys::Compact(_) | Keys::Automatic | Keys::Exact | Keys::Wide => self.interpreter(room),
        };
        Ok(DispatchPlan {
            options: self,
            room,
            interpreter,
            graph_budget,
        })
    }
}

impl DispatchPlan<'_> {
    /// Whether the interpreter may search for this check, or the option that bars it
    pub(super) fn interpreter(&self) -> Result<MayInterpret, NeedsCompiled> {
        self.interpreter
    }

    pub(super) fn graph_budget(&self) -> Option<GraphBudget> {
        self.graph_budget
    }

    /// The proof a probe beside the compiler needs to answer, or who answers alone. A budget for
    /// the state graph is a compiled search's to keep, so the interpreter waits until none can run
    pub(super) fn probe_answers(&self) -> Result<MayInterpret, Alone> {
        match (self.interpreter, self.graph_budget) {
            (Err(barred), _) => Err(Alone::Compiled(barred)),
            (Ok(_), Some(_)) => Err(Alone::GraphBudget),
            (Ok(may), None) => Ok(may),
        }
    }

    /// What the check tells its user about the options its `route` to the interpreter leaves idle
    pub(super) fn idle(&self, route: Route) -> Option<Note> {
        let saves = self.options.storage.checkpoint.checkpoint.is_some();
        (route == Route::Stateless && saves).then_some(Note::NothingToSave)
    }

    /// Why the interpreter searches for the check with no compiled attempt, if it does. `streams`
    /// says TLC's message stream follows the search
    pub(super) fn interpreter_route(
        &self,
        ready: &ReadyRun<'_, LiveEffects>,
        streams: bool,
    ) -> Option<Route> {
        // the startup machine owns checks with no state variables, including Init errors and
        // finalizers. A CPU compiler choice only selects a state-space engine
        if ready.is_stateless() && self.options.admits_cpu && self.interpreter.is_ok() {
            return Some(Route::Stateless);
        }
        // the TLC protocol needs the run's own events, not just a compiled verdict
        (streams && self.options.streams_from_interpreter && ready.needs_tlc_runtime())
            .then_some(Route::TlcRuntime)
    }
}

pub(super) fn preflight(r: &Request) -> Result<Plan, Refusal> {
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
    let storage = Storage {
        table,
        slots: slots.and_then(NonZeroU64::new),
        frontier: frontier.and_then(NonZeroU64::new),
        workers: NonZeroUsize::new(workers as usize),
        memory,
        live_ram: match r.storage.live_spill_ram {
            LiveSpillRam::Bytes(ram) => Some(ram),
            // an invalid budget stops a temporal check before any graph
            LiveSpillRam::Unset | LiveSpillRam::Invalid(_) => None,
        },
        cache: crate::cache::root(r.storage.cache_dir.clone()).ok(),
        checkpoint,
        graph: graph.is_some(),
    }
    .admit()
    .map_err(|e| Refusal::Storage(e.to_string()))?;
    Ok(Plan {
        room: Room::of(&storage),
        stored: stores(&r.asked()).is_some(),
        storage,
        depth,
        barred: needs_compiled(&r.asked()),
        live_spill_ram: r.storage.live_spill_ram.clone(),
        cpu_only,
        graph,
        draws_graph: r
            .dumps
            .state
            .as_ref()
            .is_some_and(|d| matches!(d.format, interp::DumpFormat::Dot { .. })),
        probes: Unprobed::of(&r.asked()).is_none(),
        admits_cpu: match r.backend {
            Backend::Automatic { .. } | Backend::Cpu(_) => true,
            Backend::Gpu { .. } => false,
        },
        streams_from_interpreter: !matches!(r.mode, Mode::Continue)
            && (matches!(r.backend, Backend::Cpu(Cpu::Auto | Cpu::Interp))
                || depth.is_none() && r.cpu_choice == CpuChoice::Preferred),
    })
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::MayInterpret;

    /// The proof options that bar nothing give
    pub(crate) fn may_interpret() -> MayInterpret {
        MayInterpret::walks()
    }
}
