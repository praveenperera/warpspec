//! Pre-startup warm JIT fast path for pure specifications whose on-disk sources are unchanged
//!
//! A pure passing JIT check records a cryptographically checksummed manifest of every reached
//! module and absent built-in shadow path alongside its `.wscode`/`.wsmeta` key. A subsequent
//! warm run verifies those files with plain reads and SHA-256 checks before invoking
//! `warpspec-syntax` or `warpspec-interp`, runs the cached JIT model on the main thread, and
//! publishes the result directly when the search passes cleanly. Pure capacity stops return
//! directly with the same capacity report as a cold run, while any miss, modified file, shadow
//! module, violation, error, or other stop falls through seamlessly to full interpreter startup.

pub(super) mod keep;

use std::{
    collections::BTreeMap,
    num::{NonZeroU32, NonZeroU64},
    process::ExitCode,
    sync::Arc,
    time::Instant,
};

use warpspec_abi::wire::claim::{
    BfsExit, Encoding, ExecutionId, Request as ClaimRequest, Search, SearchExit, Stop as ClaimStop,
    WalkEnd, WalkRequest,
};
use warpspec_gen::pipeline::CompileOptions;
use warpspec_host::{Registers, SeenStates};
use warpspec_interp::{
    CheckMessages, CycleSearch, Draws, FinalReport, Finalized, InitCount, Options, PackedModel,
    PendingWrites, Postconditions, PrintLog, Report, SimOptions, SimStats, Simulation, Stats, Stop,
    Transcript, UnderSymmetry, Verdict, WalkKind, WalkPlan, WitnessOutcome,
};

use crate::{
    cache::{LoadedWarmStartup, WarmStartupMeta},
    dispatch::{
        CheckEffects, Path, Plan,
        tier0::{RaceEngine, RacePolicy},
    },
    engine::Prepared,
    install::Pinned,
    progress, report,
    request::{Backend, Cpu, Effects, Features, Mode, Request, dumps::Dumps},
    runner::storage::Storage,
};

pub(super) enum WarmRun {
    Done(ExitCode),
    Fallthrough(Box<report::Output>),
}

/// Attempts to answer `r` directly from a verified pre-startup warm JIT entry without running
/// `warpspec-syntax` or `warpspec-interp`. Publishes clean `Verdict::Passed` results and pure
/// capacity stops directly, returning `WarmRun::Fallthrough(output)` with `output` untouched
/// whenever the check is ineligible, misses the warm cache, or stops for any other reason
pub(super) fn try_run(
    r: &Request,
    plan: &Plan,
    walk_plan: Option<&WalkPlan>,
    pinned: &Pinned,
    mut output: report::Output,
    effects: &Arc<CheckEffects>,
) -> WarmRun {
    let Some(eligible) = Eligible::of(r, plan, walk_plan, &output) else {
        return WarmRun::Fallthrough(Box::new(output));
    };
    let Some(loaded) = eligible.load(pinned) else {
        return WarmRun::Fallthrough(Box::new(output));
    };
    let Eligible {
        request: _,
        plan,
        walk: walk_plan,
    } = eligible;
    let LoadedWarmStartup { warm, jit } = loaded;
    if jit.model.meta.runtime.is_some() || jit.model.meta.checks.verdict().is_err() {
        return WarmRun::Fallthrough(Box::new(output));
    }
    // interned-arena BFS always runs row 0 via ordered_builds (needing a traced image or lazy
    // module), so skip warm BFS when the cached image has no precompiled trace walks
    if walk_plan.is_none() && jit.model.intern.is_some() && !jit.artifact.model.has_traced() {
        return WarmRun::Fallthrough(Box::new(output));
    }
    if plan.refuses_view(jit.model.meta.view) || plan.spills_graph(warm.liveness) {
        return WarmRun::Fallthrough(Box::new(output));
    }
    let Some(request) = build_request(&warm, &jit.model, walk_plan) else {
        return WarmRun::Fallthrough(Box::new(output));
    };
<<<<<<< HEAD
    let jit_inputs = CachedInputs {
        name: jit.model.name(),
        startup_id: jit.model.startup().id,
        artifact_id: jit.model.artifact_id(),
        meta: &jit.model.meta,
        layout: &jit.model.layout,
        intern: jit.model.intern.as_ref(),
        init_stop: jit.model.init_stop.as_ref(),
        checks_liveness: jit.model.checks_liveness,
    };
    let (init_generated, init_kept) = jit.artifact.model.meta().init_counts();
    let Ok(runner) = JitRun::from_cached(jit_inputs, jit.artifact, &request, || {
        Err("pre-startup warm run requires full startup for trace recovery".into())
    }) else {
||||||| 3e86a7b80
    let jit_inputs = CachedInputs {
        name: jit.model.name(),
        startup_id: jit.model.startup().id,
        artifact_id: jit.model.artifact_id(),
        meta: &jit.model.meta,
        layout: &jit.model.layout,
        intern: jit.model.intern.as_ref(),
        init_stop: jit.model.init_stop.as_ref(),
        unkeyed_init: &jit.model.unkeyed_init,
        checks_liveness: jit.model.checks_liveness,
    };
    let Ok(runner) = JitRun::from_cached(jit_inputs, jit.artifact, &request, || {
        Err("pre-startup warm run requires full startup for trace recovery".into())
    }) else {
=======
    let (init_generated, init_kept) = jit.artifact.model.meta().init_counts();
    let Ok(prepared) =
        Prepared::cached(&jit.model, jit.artifact, jit.code.clone(), &request, || {
            Err("pre-startup warm run requires full startup for trace recovery".into())
        })
    else {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        return WarmRun::Fallthrough(Box::new(output));
    };
    let storage = if walk_plan.is_some() {
        Storage::default()
    } else {
        plan.search_storage(warm.bounded_by_slots)
    };
    let fallthrough = |mut output: report::Output| {
        output.cancel_progress();
        WarmRun::Fallthrough(Box::new(output))
    };
    output.report_human_progress();
    let path = Path::Compiled;
    path.search_starts();
    let started = Instant::now();
    let drivers = progress::drivers();
    let exit = prepared.search(&storage);
    drop(drivers);
    if progress::active() {
        progress::pause();
    }
    let Ok(exit) = exit else {
        return fallthrough(output);
    };
    let mut evidence = report::SearchEvidence {
        handles: jit.model.layout.uses_intern(),
        ..Default::default()
    };
    if walk_plan.is_none() {
        evidence.index = exit.index();
        evidence.liveness = exit.liveness().cloned();
    }
    let (claim, registers, seen_states) = exit.into_parts();
    let seconds = claim.seconds();
    if !matches!(registers, Registers::Unchanged {}) {
        return fallthrough(output);
    }
    // pure capacity exhaustion (such as --compact / table_full) produces the exact same
    // stopped report without needing startup, avoiding a 2x re-run of a long search
    if let SearchExit::Stopped(stop) = claim.outcome() {
        if let ClaimStop::Capacity { limit } = &stop.reason {
            output.reached(report::Stage::Search);
            output.generated_cached(&jit.model);
            output.ran(path, started);
            output.cached(Some(jit.code));
<<<<<<< HEAD
            let stop = output.capacity_stop(*limit, &storage);
||||||| 3e86a7b80
            let stop = output.capacity_stop(*limit);
=======
            let stop = output.capacity_stop(*limit, || Stop::TableFull(PrintLog::default()));
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            return WarmRun::Done(output.show(Err(stop), Vec::new(), effects));
        }
        return fallthrough(output);
    }
    let final_report = match (walk_plan, claim.outcome(), seen_states) {
        // only a finalizer reads the states a search found, and [`keep`] leaves no entry for a
        // spec with one, so `build_request` asks for none and the host answers `Verify`
        (None, SearchExit::Bfs(BfsExit::Finished { totals, roots }), SeenStates::Verify {})
            if totals.initial == warm.init_generated =>
        {
            let stats = Stats {
                init: Some(InitCount {
                    generated: totals.initial,
                    distinct: *roots,
                }),
                generated: totals.generated,
                distinct: totals.distinct,
                depth: totals.diameter,
                queue: totals.queue,
                widest_level: 0,
                workers: None,
                dispatch: claim.dispatch(),
                seconds,
            };
            build_report(&warm, stats, None)
        }
<<<<<<< HEAD
        (Some(wp), SearchExit::Simulate(sim_exit))
            if matches!(sim_exit.end, WalkEnd::Completed)
                && matches!(seen_states, SeenStates::NotTracked {})
||||||| 3e86a7b80
        (Some(wp), SearchExit::Simulate(sim_exit))
            if matches!(sim_exit.end, WalkEnd::Completed)
                && matches!(seen_states, SeenStates::NotTracked {})
                && sim_exit.stats.initial == warm.init_generated
=======
        (Some(wp), SearchExit::Simulate(sim_exit), SeenStates::NotTracked {})
            if let Some(walk) = warm.walk
                && matches!(sim_exit.end, WalkEnd::Completed)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                && sim_exit.stats.initial == init_generated
                && jit.model.matches_slots(&claim) =>
        {
            let sim = &wp.options;
            if warm.deadlock
                && sim_exit.stats.completed_walks.checked_mul(sim.depth)
                    != Some(sim_exit.stats.total_depth)
            {
                return fallthrough(output);
            }
            let mean_depth = if sim_exit.stats.completed_walks == 0 {
                0.0
            } else {
                sim_exit.stats.total_depth as f64 / sim_exit.stats.completed_walks as f64
            };
            let states_per_s = if seconds > 0.0 {
                sim_exit.stats.generated as f64 / seconds
            } else {
                0.0
            };
            let sim_stats = SimStats {
<<<<<<< HEAD
                temporal_checks: 0,
||||||| 3e86a7b80
                temporal_checks: 0,
                initial: Some((sim_exit.stats.initial, sim_exit.stats.initial)),
=======
                temporal_checks: walk.temporal_checks,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                initial: Some((init_generated, init_kept)),
                traces_completed: sim_exit.stats.completed_walks,
                states_generated: sim_exit.stats.generated,
                max_depth_reached: sim_exit.stats.max_depth_reached,
                mean_depth,
                failing_trace: None,
                seconds,
                states_per_s,
            };
            let stats = Stats {
                init: Some(InitCount {
                    generated: init_generated,
                    distinct: init_kept,
                }),
                seconds,
                ..Default::default()
            };
            let simulation = Simulation {
                seed: sim.startup_seed,
                aril: wp.aril,
                traces: sim.traces,
                depth: sim.depth,
                stats: sim_stats,
                files: Vec::new(),
            };
            build_report(&warm, stats, Some(simulation))
        }
        _ => return fallthrough(output),
    };

    output.reached(report::Stage::Search);
    output.generated_cached(&jit.model);
    output.ran(path, started);
    output.cached(Some(jit.code));
    WarmRun::Done(output.show(
        Ok(report::Completion::searched(final_report, evidence)),
        Vec::new(),
        effects,
    ))
}

/// A check a warm run may answer, made by [`Eligible::of`] alone
struct Eligible<'a> {
    request: &'a Request,
    plan: &'a Plan,
    /// The walks of a random-walk check, none for a breadth-first one
    walk: Option<&'a WalkPlan>,
}

impl<'a> Eligible<'a> {
    /// Admits `r` where it asks for nothing a warm run cannot give. Every field of the request,
    /// its options and its plan is named, so a new one must be placed here before a warm run
    /// can ignore it
    fn of(
        r: &'a Request,
        plan: &'a Plan,
        walk: Option<&'a WalkPlan>,
        output: &report::Output,
    ) -> Option<Self> {
        let Request {
            mode,
            backend,
            effects,
            options,
            compile,
            features,
            dumps,
            // an entry's key holds both files' names and text
            spec: _,
            cfg: _,
            // `warpspec tlc` alone leaves the engine open, and its output is refused below
            cpu_choice: _,
            race_policy,
            // the plan's storage
            storage: _,
        } = r;
        let Effects {
            // the lookup refuses a check that bypasses the cache
            cache: _,
            // how a report is shown, and a pass has no trace
            output: _,
            no_trace: _,
        } = effects;
        let Features {
            build_only,
            gpu_report,
            // a pass has no trace
            trace_limit: _,
            // no check runs with these
            install_nvrtc: _,
            gpu_device: _,
            // the plan's storage
            fp128: _,
            no_dense_bitmap: _,
            frontier: _,
            auto_ram: _,
            checkpoint: _,
            checkpoint_interval: _,
            recover: _,
        } = features;
        let CompileOptions {
            max_code_bytes,
            // the lookup holds the image to it
            max_temps: _,
            // in an entry's key
            int_bits: _,
            seq_words: _,
            set_cap: _,
            seq_cap_room: _,
            no_auto_widen: _,
        } = compile;
        let Options {
            coverage,
            dump,
            command_checks,
            continue_search,
            cycle_search,
            dfid,
            // the plan's storage and the walks hold the count, and [`keep`] leaves no entry for
            // a spec whose startup read either
            workers: _,
            worker_choice: _,
            // in an entry's key
            integers: _,
            lib_first: _,
            libs: _,
            skip_liveness: _,
            no_deadlock: _,
            slots: _,
            after_assigned: _,
            max_set_size: _,
            counterexample: _,
            finalizers: _,
            fp: _,
            seed: _,
            view_trace: _,
            continue_policy: _,
            simulate_mode: _,
            jvm: _,
            generate_spec_te: _,
            tool_messages: _,
        } = options;
        let Plan {
            storage,
            depth,
            graph,
            // the backend below is the CPU
            cpu_only: _,
            admits_cpu: _,
            // `graph` holds every dump
            draws_graph: _,
            // a warm run answers before the interpreter could
            barred: _,
            probes: _,
            streams_from_interpreter: _,
        } = plan;
        let Storage {
            checkpoint,
            graph: keeps_graph,
            // the search runs on these. `try_run` refuses a compact table for a VIEW and a
            // graph budget for a temporal check once it has the entry
            table: _,
            slots: _,
            frontier: _,
            workers: _,
            memory: _,
            live_ram: _,
            // where the files go changes no answer
            cache: _,
        } = storage;
        let walk = match (mode, walk) {
            (Mode::Bfs, None) => None,
            (Mode::Walk(_), Some(walk)) => Some(walk),
            (Mode::Continue | Mode::Dfid(_), _) | (Mode::Bfs, Some(_)) | (Mode::Walk(_), None) => {
                return None;
            }
        };
        let walks = walk.is_none_or(|walk| {
            let WalkPlan {
                options,
                // the report and the claim request hold these
                kind: _,
                aril: _,
                // only `warpspec tlc` reports it
                configured_traces: _,
            } = walk;
            let SimOptions {
                file,
                refuse_draws,
                // the report and the claim request hold these
                traces: _,
                depth: _,
                seed: _,
                startup_seed: _,
                replay: _,
                workers: _,
                // names the files of `file`
                per_worker: _,
            } = options;
            file.is_none() && !refuse_draws
        });
        let compiled_may_win = match race_policy {
            RacePolicy::FirstWins | RacePolicy::Named(RaceEngine::Compiled) => true,
            RacePolicy::Named(RaceEngine::Tier0) | RacePolicy::CompareBoth => false,
        };
        let admitted = compiled_may_win
            && walks
            && matches!(backend, Backend::Cpu(Cpu::Jit | Cpu::Auto))
            && output.tlc.is_none()
            // what the command writes beside its answer is in the options by now
            && *dumps == Dumps::default()
            && !build_only
            && !gpu_report
            && max_code_bytes.is_none()
            && !coverage
            && dump.is_none()
            && command_checks.is_empty()
            && !continue_search
            && *cycle_search == CycleSearch::Run
            && dfid.is_none()
            && depth.is_none()
            && graph.is_none()
            && !keeps_graph
            && !checkpoint.active();
        admitted.then_some(Self {
            request: r,
            plan,
            walk,
        })
    }

    /// The verified entry for this check, if the cache holds one
    fn load(&self, pinned: &Pinned) -> Option<LoadedWarmStartup> {
        let r = self.request;
        crate::cache::load_warm_startup(
            &r.spec,
            &r.cfg,
            &r.options,
            r.compile,
            &r.effects.cache,
            pinned,
            self.walk.is_some(),
        )
    }
}

fn build_request(
    warm: &WarmStartupMeta,
    model: &crate::cache::CachedModel,
    walk_plan: Option<&WalkPlan>,
) -> Option<ClaimRequest> {
    let search = match walk_plan {
        None => Search::Bfs,
        Some(wp) => {
            let actions = warm.walk?.actions;
            let sim = &wp.options;
            let w = WalkRequest {
                seed: sim.seed,
                workers: NonZeroU32::new(sim.workers)?,
                depth: NonZeroU64::new(sim.depth)?,
                requested: NonZeroU64::new(sim.traces)?,
                selected_walk: sim.replay,
                actions,
                refuse_draws: sim.refuse_draws,
                keep_behaviors: sim.file.is_some(),
            };
            match wp.kind {
                WalkKind::Simulate => Search::Simulate(w),
                WalkKind::Generate => Search::Generate(w),
            }
        }
    };
    Some(ClaimRequest {
        startup: model.startup().id,
        execution: ExecutionId::fresh(),
        encoding: Encoding::Packed {
            artifact: model.artifact_id(),
        },
        model: warm.name.clone().try_into().ok()?,
        words: NonZeroU64::new(model.words())?,
        deadlock: warm.deadlock,
        liveness: warm.liveness,
        seen_states: false,
        search,
    })
}

fn build_report(
    warm: &WarmStartupMeta,
    stats: Stats,
    simulation: Option<Simulation>,
) -> FinalReport {
    FinalReport {
        report: Report {
            messages: CheckMessages {
                modules: warm.message_modules.clone(),
                constant_invariants: warm.constant_invariants.clone(),
                state_properties: warm.state_properties.clone(),
                temporal: warm.temporal,
                ..Default::default()
            },
            pending_writes: PendingWrites::default(),
            verdict: Verdict::Passed,
            stats,
            trace: None,
            prints: PrintLog::default(),
            notes: warm.notes.clone(),
            changed_world: false,
            under_symmetry: warm
                .under_symmetry
                .clone()
                .map(|tableau| UnderSymmetry { tableau }),
            draws: Draws::default(),
            init_diagnostic: None,
            replay_inputs: Err(String::new()),
            coverage: None,
            dump: None,
            possible: None,
            regs: BTreeMap::new(),
            finalized: None,
        },
        finalized: Finalized {
            alias: None,
            witness: WitnessOutcome::NotScheduled,
            postconditions: Postconditions::None,
            transcript: Transcript::default(),
            trace_dumps: Vec::new(),
        },
        simulation,
    }
}
