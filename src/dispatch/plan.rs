//! What a check's options admit, decided once before startup ([`preflight`]) and joined once with
//! the spec that loaded ([`Plan::load`]).
//!
//! [`MayInterpret`] has no constructor outside this file, so a caller that hands a check to the
//! interpreter holds the decision made here rather than one of its own
use super::Route;
use crate::device::{SearchOptions, Spill, TraceLimit, Visited};
use crate::request::settings::{GraphBudget, LiveSpillRam};
use crate::request::{Asked, Backend, Cpu, CpuChoice, Features, Mode, Request, Table};
use crate::runner::storage::{Storage, Table as Keys};
use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use warpspec_abi::wire::graph::GraphDetail;
use warpspec_gen::pipeline::types::GenerationLimit;
<<<<<<< HEAD
use warpspec_interp::{LiveEffects, ReadyRun, Stop};
||||||| 3e86a7b80
use warpspec_interp::{self as interp, LiveEffects, ReadyRun, Stop};
=======
use warpspec_host::Memory;
use warpspec_interp::{self as interp, LiveEffects, ReadyRun, Stop};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

/// Options that no search takes together, and why
pub(super) struct Refusal(String);

impl Refusal {
    pub(super) fn stop(self) -> Stop {
        Stop::Unsupported(self.0)
    }
}

/// Proof that the interpreter has every search feature a check's options ask for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MayInterpret(());

impl MayInterpret {
    /// Random walks keep no table of states, so no storage option bars the interpreter from one
    pub(super) fn walks() -> Self {
        Self(())
    }
}

/// The option that only a compiled search has, which bars the interpreter from the check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NeedsCompiled {
    Checkpoint,
    /// A compact table or a spill budget
    Storage,
}

impl NeedsCompiled {
    pub(super) fn why(self) -> &'static str {
        match self {
            Self::Checkpoint => "checkpoint recovery requires a compiled CPU search",
            Self::Storage => "compact tables and spill budgets require a compiled CPU search",
        }
    }
}

/// The option that keeps the interpreter from searching whatever the spec
fn needs_compiled(asked: &Asked<'_>) -> Option<NeedsCompiled> {
    let Features {
        checkpoint,
        recover,
        auto_ram,
        ..
    } = asked.features;
    let compact = match asked.storage.table {
        Table::Compact { .. } => true,
        Table::Fixed(_) | Table::Growing => false,
    };
    if checkpoint.is_some() || recover.is_some() {
        Some(NeedsCompiled::Checkpoint)
    } else if compact || asked.storage.spill.is_some() || auto_ram.is_some() {
        Some(NeedsCompiled::Storage)
    } else {
        None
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
        if asked.features.build_only || asked.features.gpu_report.is_some() {
            Some(Self::NoSearch)
        } else if asked.dumps.graph_flag().is_some() {
            Some(Self::Graph)
        } else if asked.dumps.traces().next().is_some() {
            Some(Self::TraceFile)
        } else if let Some(barred) = needs_compiled(asked) {
            Some(Self::Barred(barred))
        } else if matches!(compile.max_temps, Some(GenerationLimit::Requested(_)))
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
        }
    }
}

/// What the command line alone decides, fixed before the spec loads
#[derive(Default)]
pub(super) struct Plan {
    pub(super) storage: Storage,
    pub(super) depth: Option<NonZeroU32>,
    /// The option that bars the interpreter whatever the spec
<<<<<<< HEAD
    barred: Option<NeedsCompiled>,
    live_spill_ram: LiveSpillRam,
    /// Whether the command names the interpreter as its engine
    asks_interpreter: bool,
    /// The breadth-first search a GPU runs for these options
    pub(super) gpu: SearchOptions,
||||||| 3e86a7b80
    barred: Option<NeedsCompiled>,
    live_spill_ram: Option<u64>,
=======
    pub(super) barred: Option<NeedsCompiled>,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    /// Every option given that only a CPU search has
    pub(super) cpu_only: Vec<CpuOnly>,
    /// The option that reads the whole state graph
    pub(super) graph: Option<&'static str>,
<<<<<<< HEAD
||||||| 3e86a7b80
    /// Whether the check writes its state graph as Graphviz DOT, whose nodes TLC labels
    draws_graph: bool,
=======
    /// Whether the check writes its state graph as Graphviz DOT, whose nodes TLC labels
    pub(super) draws_graph: bool,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
    /// `--spill` with no compact set, which spills the CPU search's own tables
    Spill,
    Fp128,
}

impl CpuOnly {
    pub(super) fn flag(self) -> &'static str {
        match self {
            Self::Continue => "--continue",
            Self::Graph(flag) => flag,
            Self::Dfid => "--dfid",
            Self::AutoRam => "--auto-ram",
            Self::Spill => "--spill",
            Self::Fp128 => "--fp128",
        }
    }
}

impl Plan {
    /// Whether the interpreter has what the options ask for whatever the spec
    fn interpreter(&self) -> Result<MayInterpret, NeedsCompiled> {
        match self.barred {
            Some(barred) => Err(barred),
            None => Ok(MayInterpret(())),
        }
    }

    /// Whether a spec that builds a temporal graph, as `has_liveness` says, builds it under
    /// `WARPSPEC_LIVE_SPILL_RAM`, a budget only the compiled CPU search can spill past
    pub(super) fn spills_graph(&self, has_liveness: bool) -> bool {
<<<<<<< HEAD
        has_liveness && !matches!(self.live_spill_ram, LiveSpillRam::Unset)
    }

    /// The budget of the temporal graph a spec builds, as `has_liveness` says
    fn graph_budget(&self, has_liveness: bool) -> Option<GraphBudget> {
        if has_liveness && self.storage.spill.is_some() {
            Some(GraphBudget::Spill)
        } else {
            self.spills_graph(has_liveness)
                .then_some(GraphBudget::Environment)
        }
    }

    /// Whether `--spill` bars only the interpreter's own choice of it. A temporal check may
    /// still fall back to the interpreter, as one without a budget does
    fn spills_graph_alone(&self) -> bool {
        !self.asks_interpreter
            && self.storage.spill.is_some()
            && !matches!(self.storage.table, Keys::Compact(_))
||||||| 3e86a7b80
        has_liveness && self.live_spill_ram.is_some()
=======
        has_liveness && self.storage.live_ram.is_some()
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
        if ready.has_liveness()
            && let LiveSpillRam::Invalid(invalid) = &self.live_spill_ram
        {
            return Err(invalid.to_string());
        }
        let graph_budget = self.graph_budget(ready.has_liveness());
        let interpreter = match (self.interpreter(), graph_budget) {
            (Err(NeedsCompiled::Storage), Some(GraphBudget::Spill))
                if self.spills_graph_alone() =>
            {
                Ok(MayInterpret(()))
            }
            (interpreter, _) => interpreter,
        };
        Ok(DispatchPlan {
            options: self,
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

    /// The proof a probe beside the compiler needs to answer first. A budget for the state
    /// graph is a compiled search's to keep, so the interpreter waits until none can run
    pub(super) fn probe_answers(&self) -> Option<MayInterpret> {
        self.interpreter
            .ok()
            .filter(|_| self.graph_budget.is_none())
    }

    pub(super) fn graph_budget(&self) -> Option<GraphBudget> {
        self.graph_budget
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
        (streams && self.options.streams_from_interpreter && ready.transcript_needs_interpreter())
            .then_some(Route::TlcRuntime)
    }
}

pub(super) fn preflight(r: &Request) -> Result<Plan, Refusal> {
    let depth = match &r.mode {
        Mode::Bfs => None,
        Mode::Continue => None,
        Mode::Dfid(n) if n.get() < 2 => {
            return Err(Refusal("DFID needs a depth of at least two states".into()));
        }
        Mode::Dfid(n) => Some(*n),
        Mode::Walk(_) => None,
    };
    let Features {
        fp128,
        no_dense_bitmap,
        frontier,
        auto_ram,
        checkpoint,
        checkpoint_interval,
        recover,
        trace_limit,
        build_only: _,
        gpu_report: _,
    } = &r.features;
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
    let slots = slots.and_then(NonZeroU64::new);
    let gpu = SearchOptions {
        visited: match r.storage.table {
            Table::Compact { buckets, .. } => Visited::Compact {
                buckets,
                level_slots: slots,
                spill: r.storage.spill.as_ref().map(|spill| Spill {
                    dir: spill.dir.clone(),
                    ram: spill.ram,
                }),
            },
            Table::Fixed(_) | Table::Growing => Visited::Table {
                slots,
                bitmap: !no_dense_bitmap,
            },
        },
        frontier: frontier.and_then(NonZeroU64::new),
        threads: NonZeroUsize::new(r.options.workers as usize).unwrap_or(NonZeroUsize::MIN),
        trace_limit: TraceLimit::asked(*trace_limit),
    };
    let memory = match (&r.storage.spill, auto_ram) {
        (None, None) => Memory::Automatic,
        (None, Some(bytes)) => Memory::AutoRam(*bytes),
        (Some(spill), None) => Memory::Spill {
            dir: spill.dir.clone(),
            ram: spill.ram,
        },
        (Some(_), Some(_)) => {
            return Err(Refusal("--auto-ram conflicts with --spill".into()));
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
        (matches!(memory, Memory::Spill { .. }) && !matches!(table, Keys::Compact(_)))
            .then_some(CpuOnly::Spill),
        matches!(table, Keys::Wide).then_some(CpuOnly::Fp128),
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
        return Err(Refusal(err.to_string()));
    }
    if depth.is_some() && checkpoint.active() {
        return Err(Refusal(
            "checkpoint recovery is not supported with --dfid".into(),
        ));
    }
    if matches!(r.mode, Mode::Walk(_)) && checkpoint.active() {
        return Err(Refusal(
            "checkpoint recovery is not supported with simulation".into(),
        ));
    }
<<<<<<< HEAD
    let storage = storage::policy(
        Storage {
            table,
            slots,
            workers: NonZeroUsize::new(workers as usize),
            spill: None,
            checkpoint,
            graph: graph.map(|_| {
                let dump = r.dumps.state.as_ref();
                dump.map_or(GraphDetail::Counts, |d| d.format.detail())
            }),
            live_dir: None,
            live_ram: match r.storage.live_spill_ram {
                LiveSpillRam::Bytes(ram) => Some(ram),
                // an invalid budget stops a temporal check before any graph
                LiveSpillRam::Unset | LiveSpillRam::Invalid(_) => None,
            },
        },
||||||| 3e86a7b80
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
=======
    let storage = Storage {
        table,
        slots: slots.and_then(NonZeroU64::new),
        frontier: frontier.and_then(NonZeroU64::new),
        workers: NonZeroUsize::new(workers as usize),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        memory,
<<<<<<< HEAD
    )
    .map_err(|e| Refusal(e.to_string()))?;
||||||| 3e86a7b80
    )
    .map_err(|e| Refusal::Storage(e.to_string()))?;
=======
        live_ram: r.storage.live_spill_ram,
        cache: crate::cache::root(r.storage.cache_dir.clone()).ok(),
        checkpoint,
        graph: graph.is_some(),
    }
    .admit()
    .map_err(|e| Refusal::Storage(e.to_string()))?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    Ok(Plan {
        storage,
        depth,
        barred: needs_compiled(&r.asked()),
<<<<<<< HEAD
        live_spill_ram: r.storage.live_spill_ram.clone(),
        asks_interpreter: matches!(
            r.backend,
            Backend::Automatic {
                cpu: Cpu::Interp,
                ..
            } | Backend::Cpu(Cpu::Interp)
        ),
        gpu,
||||||| 3e86a7b80
        live_spill_ram: r.storage.live_spill_ram,
=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        cpu_only,
        graph,
        probes: Unprobed::of(&r.asked()).is_none(),
        admits_cpu: match r.backend {
            Backend::Automatic { .. } | Backend::Cpu(_) => true,
            Backend::Gpu { .. } => false,
        },
        streams_from_interpreter: !matches!(r.mode, Mode::Continue)
<<<<<<< HEAD
            && (matches!(
                r.backend,
                Backend::Cpu(Cpu::Auto | Cpu::Interp)
                    | Backend::Automatic {
                        cpu: Cpu::Auto | Cpu::Interp,
                        ..
                    }
            ) || depth.is_none() && r.cpu_choice == CpuChoice::Preferred),
||||||| 3e86a7b80
            && (matches!(r.backend, Backend::Cpu(Cpu::Auto | Cpu::Interp))
                || depth.is_none() && r.cpu_choice == CpuChoice::Preferred),
<<<<<<< 8a7564f476a9cb68fcb3bd866ccadc7956451f6e
=======
            && (matches!(r.backend, Backend::Cpu(Cpu::Auto | Cpu::Interp))
                || depth.is_none() && r.cpu_choice == CpuChoice::Preferred),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    })
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::MayInterpret;

    /// The proof options that bar nothing give
    pub(crate) fn may_interpret() -> MayInterpret {
        MayInterpret(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::request::{Cli, Cmd};
    use clap::Parser;

    fn gpu(flags: &[&str]) -> SearchOptions {
        let args = [&["warpspec", "check", "S.tla"], flags].concat();
        let Cmd::Check(check) = Cli::try_parse_from(args).unwrap().cmd else {
            panic!("a check")
        };
        let request = check.try_into_request().unwrap();
        let Ok(plan) = preflight(&request) else {
            panic!("{flags:?} is refused")
        };
        assert!(plan.cpu_only.is_empty(), "{flags:?}");
        plan.gpu
    }

    #[test]
    fn sizing_options_reach_the_gpu_search() {
        let count = NonZeroU64::new;
        let asked = gpu(&["--frontier", "2^20", "--slots", "1000"]);
        assert_eq!(asked.frontier, count(1 << 20));
        assert!(matches!(
            asked.visited,
            Visited::Table { slots, bitmap: true } if slots == count(1000)
        ));
        assert!(matches!(
            gpu(&["--no-dense-bitmap"]).visited,
            Visited::Table {
                slots: None,
                bitmap: false
            }
        ));

        let asked = gpu(&[
            "--compact",
            "4096",
            "--slots",
            "2000",
            "--spill",
            "runs",
            "--spill-ram",
            "64K",
            "--threads",
            "3",
        ]);
        assert_eq!(asked.threads.get(), 3);
        let Visited::Compact {
            buckets,
            level_slots,
            spill: Some(Spill { dir, ram }),
        } = asked.visited
        else {
            panic!("a spilled compact search")
        };
        assert_eq!((buckets.get(), level_slots), (4096, count(2000)));
        assert_eq!((dir.to_str(), ram), (Some("runs"), Some(64 << 10)));
    }

    #[test]
    fn a_trace_limit_only_raises_how_far_the_gpu_trace_walk_goes() {
        let states = |flags: &[&str]| gpu(flags).trace_limit.states().get();
        let default = states(&[]);
        assert_eq!(default, 1 << 26);
        assert_eq!(states(&["--trace-limit", "1"]), default);
        assert_eq!(states(&["--trace-limit", "2^27"]), 1 << 27);
    }
}
