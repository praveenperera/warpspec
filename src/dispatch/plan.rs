//! What a check's options admit, decided once before startup ([`preflight`]) and joined once with
//! the spec that loaded ([`Plan::load`]).
//!
//! [`MayInterpret`] has no constructor outside this file, so a caller that hands a check to the
//! interpreter holds the decision made here rather than one of its own
use super::Route;
use crate::request::{Backend, Cpu, CpuChoice, Features, Mode, Request, Table};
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

/// Proof that the interpreter has every search feature a check's options ask for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct MayInterpret(());

impl MayInterpret {
    /// Random walks keep no table of states, so no storage option bars the interpreter from one
    pub(super) fn walks() -> Self {
        Self(())
    }

    /// The search of a spec whose Next has no action is over its initial states, whatever the
    /// storage
    pub(super) fn initial_states(ready: &ReadyRun<'_, LiveEffects>) -> Option<Self> {
        (!ready.is_stateless() && !ready.has_actions()).then_some(Self(()))
    }
}

/// The option that only a compiled search has, which bars the interpreter from the check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NeedsCompiled {
    Checkpoint,
    /// A compact table, a spill budget or a fixed frontier
    Storage,
    /// A temporal graph under `WARPSPEC_LIVE_SPILL_RAM`
    GraphSpill,
}

impl NeedsCompiled {
    pub(super) fn why(self) -> &'static str {
        match self {
            Self::Checkpoint => "checkpoint recovery requires a compiled CPU search",
            Self::Storage => {
                "compact tables, spill budgets and fixed frontiers require a compiled CPU search"
            }
            Self::GraphSpill => {
                "WARPSPEC_LIVE_SPILL_RAM requires a compiled CPU search, whose graph can spill"
            }
        }
    }
}

/// What the command line alone decides, fixed before the spec loads
#[derive(Default)]
pub(super) struct Plan {
    pub(super) storage: Storage,
    pub(super) depth: Option<NonZeroU32>,
    live_spill_ram: Option<u64>,
    /// Every option given that only a CPU search has
    pub(super) cpu_only: Vec<CpuOnly>,
    /// The option that reads the whole state graph
    pub(super) graph: Option<&'static str>,
    /// Whether the check writes its state graph as Graphviz DOT, whose nodes TLC labels
    draws_graph: bool,
    /// Whether an effect-free run of the interpreter beside this check can answer in its place
    pub(super) probes: bool,
    /// Whether a CPU engine may answer
    admits_cpu: bool,
    /// Whether TLC's message stream takes its runtime events from the interpreter at once,
    /// where a compiled engine was not asked for
    streams_from_interpreter: bool,
}

/// A [`Plan`] joined with the spec that loaded, which settles who may search for the check
pub(super) struct DispatchPlan<'a> {
    pub(super) options: &'a Plan,
    interpreter: Result<MayInterpret, NeedsCompiled>,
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
    /// Whether the interpreter has what the options ask for whatever the spec
    fn interpreter(&self) -> Result<MayInterpret, NeedsCompiled> {
        if self.storage.checkpoint.active() {
            Err(NeedsCompiled::Checkpoint)
        } else if matches!(self.storage.table, Keys::Compact(_))
            || self.storage.spill.is_some()
            || self.storage.frontier.is_some()
        {
            Err(NeedsCompiled::Storage)
        } else {
            Ok(MayInterpret(()))
        }
    }

    /// Whether a spec that builds a temporal graph, as `has_liveness` says, builds it under a
    /// memory budget, which only the compiled CPU search can spill past
    pub(super) fn spills_graph(&self, has_liveness: bool) -> bool {
        has_liveness && self.live_spill_ram.is_some()
    }

    /// Whether the table these options choose cannot key a spec's VIEW, as `has_view` says it has
    pub(super) fn refuses_view(&self, has_view: bool) -> bool {
        has_view && matches!(self.storage.table, Keys::Compact(_))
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
        let interpreter = self.interpreter().and_then(|may| {
            if self.spills_graph(ready.has_liveness()) {
                Err(NeedsCompiled::GraphSpill)
            } else {
                Ok(may)
            }
        });
        Ok(DispatchPlan {
            options: self,
            interpreter,
        })
    }
}

impl DispatchPlan<'_> {
    /// Whether the interpreter may search for this check, or the option that bars it
    pub(super) fn interpreter(&self) -> Result<MayInterpret, NeedsCompiled> {
        self.interpreter
    }

    /// Why the interpreter searches for the check with no compiled attempt, if it does, and
    /// whether the options let it. `streams` says TLC's message stream follows the search
    pub(super) fn interpreter_route(
        &self,
        ready: &ReadyRun<'_, LiveEffects>,
        streams: bool,
    ) -> Option<(Route, Result<MayInterpret, NeedsCompiled>)> {
        // the startup machine owns checks with no state variables, including Init errors and
        // finalizers. A CPU compiler choice only selects a state-space engine
        if ready.is_stateless() && self.options.admits_cpu && self.interpreter.is_ok() {
            return Some((Route::Stateless, self.interpreter));
        }
        // no successor is generated, so the startup machine finishes the check on any storage
        // and for any CPU engine. Only a checkpoint to resume could hold more states
        if self.options.admits_cpu
            && self.options.storage.checkpoint.recover.is_none()
            && let Some(may) = MayInterpret::initial_states(ready)
        {
            return Some((Route::InitialStates, Ok(may)));
        }
        // the TLC protocol needs the run's own events, not just a compiled verdict
        (streams && self.options.streams_from_interpreter && ready.needs_tlc_runtime())
            .then_some((Route::TlcRuntime, self.interpreter))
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
    let mut plan = Plan {
        storage,
        depth,
        live_spill_ram: r.storage.live_spill_ram,
        cpu_only,
        graph,
        draws_graph: r
            .dumps
            .state
            .as_ref()
            .is_some_and(|d| matches!(d.format, interp::DumpFormat::Dot { .. })),
        probes: false,
        admits_cpu: match r.backend {
            Backend::Automatic { .. } | Backend::Cpu(_) => true,
            Backend::Gpu { .. } => false,
        },
        streams_from_interpreter: !matches!(r.mode, Mode::Continue)
            && (matches!(r.backend, Backend::Cpu(Cpu::Auto | Cpu::Interp))
                || depth.is_none() && r.cpu_choice == CpuChoice::Preferred),
    };
    // a breadth-first search with no file of the command's own to write, on storage the
    // interpreter has, and with no compile budget of the user's that must stop the check
    plan.probes = matches!(r.mode, Mode::Bfs)
        && plan.graph.is_none()
        && r.dumps.traces().next().is_none()
        && plan.interpreter().is_ok()
        && !matches!(r.compile.max_temps, Some(GenerationLimit::Requested(_)))
        && !r.compile.locks_capacity()
        && r.compile.max_code_bytes.is_none();
    Ok(plan)
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::{MayInterpret, Plan};

    /// The proof the default options give
    pub(crate) fn may_interpret() -> MayInterpret {
        Plan::default()
            .interpreter()
            .expect("the default options bar nothing")
    }
}
