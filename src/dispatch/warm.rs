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
use warpspec_host::{Registers, SeenStates};
use warpspec_interp::{
    CheckMessages, Draws, FinalReport, Finalized, InitCount, PackedModel, PendingWrites,
    Postconditions, PrintLog, Report, SimStats, Simulation, Stats, Stop, Transcript, UnderSymmetry,
    Verdict, WalkKind, WitnessOutcome,
};

use crate::{
    cache::{LoadedWarmStartup, WarmStartupMeta},
    dispatch::{CheckEffects, Engine, Path, Plan},
    install::Pinned,
    progress, report,
    request::{Backend, Cpu, Mode, Request},
    runner::{
        jit::{CachedInputs, JitRun},
        storage::{Storage, Table as Keys},
    },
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
    walk_plan: Option<&warpspec_interp::WalkPlan>,
    pinned: &Pinned,
    mut output: report::Output,
    effects: &Arc<CheckEffects>,
) -> WarmRun {
    if !eligible(r, plan, &output) {
        return WarmRun::Fallthrough(Box::new(output));
    }
    if let Some(wp) = walk_plan
        && (wp.options.file.is_some() || wp.options.refuse_draws)
    {
        return WarmRun::Fallthrough(Box::new(output));
    }
    let Some(loaded) = crate::cache::load_warm_startup(
        &r.spec,
        &r.cfg,
        &r.options,
        r.compile,
        &r.effects.cache,
        pinned,
        walk_plan.is_some(),
    ) else {
        return WarmRun::Fallthrough(Box::new(output));
    };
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
    let (init_generated, init_kept) = jit.artifact.model.meta().init_counts();
    let Ok(runner) = JitRun::from_cached(jit_inputs, jit.artifact, &request, || {
        Err("pre-startup warm run requires full startup for trace recovery".into())
    }) else {
        return WarmRun::Fallthrough(Box::new(output));
    };
    let storage = if walk_plan.is_some() {
        Storage::default()
    } else {
        let mut s = plan.storage.clone();
        if !matches!(s.table, Keys::Compact(_)) && !warm.bounded_by_slots {
            s.slots = None;
        }
        s
    };
    let fallthrough = |mut output: report::Output| {
        output.cancel_progress();
        WarmRun::Fallthrough(Box::new(output))
    };
    output.report_human_progress();
    let path = Path::Compiled(Engine::Jit);
    path.search_starts();
    let started = Instant::now();
    let drivers = progress::drivers();
    let exit = runner.search_with(&storage);
    drop(drivers);
    if progress::active() {
        progress::pause();
    }
    let Ok(exit) = exit else {
        return fallthrough(output);
    };
    let elapsed = started.elapsed().as_secs_f64();
    let mut evidence = report::SearchEvidence {
        handles: jit.model.layout.uses_intern(),
        ..Default::default()
    };
    if walk_plan.is_none() {
        evidence.index = exit.index();
        evidence.liveness = exit.liveness().cloned();
    }
    let (claim, registers, seen_states) = exit.into_parts();
    if !matches!(registers, Registers::Unchanged {}) {
        return fallthrough(output);
    }
    // pure capacity exhaustion (such as --compact / table_full) produces the exact same
    // stopped report without needing startup, avoiding a 2x re-run of a long search
    if let SearchExit::Stopped(stop) = claim.outcome() {
        if let ClaimStop::Capacity { limit } = &stop.reason {
            if walk_plan.is_none() && storage.slots.is_some() {
                output.hint = Some("Increase --slots or use a growing table");
            }
            output.reached(report::Stage::Search);
            output.generated_cached(&jit.model);
            output.ran(path, started);
            output.cached(Some(jit.code));
            let stop = output.capacity_stop(*limit, || Stop::TableFull(PrintLog::default()));
            return WarmRun::Done(output.show(Err(stop), Vec::new(), effects));
        }
        return fallthrough(output);
    }
    let final_report = match (walk_plan, claim.outcome()) {
        (None, SearchExit::Bfs(BfsExit::Finished { totals, roots }))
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
                seconds: elapsed,
            };
            build_report(&warm, stats, None)
        }
        (Some(wp), SearchExit::Simulate(sim_exit))
            if let Some(walk) = warm.walk
                && matches!(sim_exit.end, WalkEnd::Completed)
                && matches!(seen_states, SeenStates::NotTracked {})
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
            let states_per_s = if elapsed > 0.0 {
                sim_exit.stats.generated as f64 / elapsed
            } else {
                0.0
            };
            let sim_stats = SimStats {
                temporal_checks: walk.temporal_checks,
                initial: Some((init_generated, init_kept)),
                traces_completed: sim_exit.stats.completed_walks,
                states_generated: sim_exit.stats.generated,
                max_depth_reached: sim_exit.stats.max_depth_reached,
                mean_depth,
                failing_trace: None,
                seconds: elapsed,
                states_per_s,
            };
            let stats = Stats {
                init: Some(InitCount {
                    generated: init_generated,
                    distinct: init_kept,
                }),
                seconds: elapsed,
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

/// Whether `r` asks for nothing a warm run cannot give. The command's dumps, coverage and checks
/// are in its options by now, and a graph dump or coverage is the plan's `graph`
fn eligible(r: &Request, plan: &Plan, output: &report::Output) -> bool {
    let policy_allows_warm = match r.race_policy {
        crate::dispatch::tier0::RacePolicy::FirstWins
        | crate::dispatch::tier0::RacePolicy::Named(crate::dispatch::tier0::RaceEngine::Compiled) => {
            true
        }
        crate::dispatch::tier0::RacePolicy::Named(crate::dispatch::tier0::RaceEngine::Tier0)
        | crate::dispatch::tier0::RacePolicy::CompareBoth => false,
    };
    policy_allows_warm
        && matches!(r.backend, Backend::Cpu(Cpu::Jit | Cpu::Auto))
        && matches!(r.mode, Mode::Bfs | Mode::Walk(_))
        && output.tlc.is_none()
        && plan.graph.is_none()
        && r.options.command_checks.is_empty()
        && !plan.storage.checkpoint.active()
        && r.compile.max_code_bytes.is_none()
}

fn build_request(
    warm: &WarmStartupMeta,
    model: &crate::cache::CachedModel,
    walk_plan: Option<&warpspec_interp::WalkPlan>,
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
