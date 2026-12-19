//! Decide which search can run before it can produce any effects
use crate::{
    report,
    request::{
        Backend, Cache, CacheOrigin, CachePolicy, Cpu, Effects, Features, Mode, Output, Request,
        Storage, Table,
    },
    zero_rustc::{self, search::End},
};
use std::{path::PathBuf, process::ExitCode};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    lower::LowerError,
};
use warpspec_interp::{
    self as interp, CompiledCounts, CompiledOutcome, CompiledRegisters, CompiledSearchExit,
    CompiledSeenStates, Options, ReadyRun, Recorded, RunConfig, StartupOutcome, Stop,
};

enum Refusal {
    Search(&'static str),
    Storage(&'static str),
    Cache(&'static str),
    Backend(&'static str),
    Feature(&'static str),
    Gpu,
}

impl Refusal {
    fn stop(self) -> Stop {
        let (kind, flag) = match self {
            Self::Search(f) => ("search mode", f),
            Self::Storage(f) => ("storage mode", f),
            Self::Cache(f) => ("cache policy", f),
            Self::Backend(f) => ("backend policy", f),
            Self::Feature(f) => ("option", f),
            Self::Gpu => ("GPU execution", "--gpu"),
        };
        Stop::Unsupported(format!("{kind} {flag} is not supported"))
    }
}

struct Plan {
    slots: Option<u64>,
    // a backend refusal still owes the caller the prints from startup
    search: Result<Cpu, Refusal>,
}

fn preflight(r: &Request) -> Result<Plan, Refusal> {
    match &r.mode {
        Mode::Bfs => (),
        Mode::Continue => return Err(Refusal::Search("--continue")),
        Mode::Dfid(_) => return Err(Refusal::Search("--dfid")),
        Mode::Walk(w) => {
            return Err(Refusal::Search(if w.generate {
                "--generate"
            } else {
                "--simulate"
            }));
        }
    }
    let slots = match r.storage.table {
        Table::Growing => None,
        Table::Fixed(n) => Some(n),
        Table::Compact { .. } => return Err(Refusal::Storage("--compact")),
    };
    if r.storage.spill.is_some() {
        return Err(Refusal::Storage("--spill"));
    }
    if r.storage.live_spill_ram.is_some() {
        return Err(Refusal::Storage("WARPSPEC_LIVE_SPILL_RAM"));
    }
    match &r.effects.cache.policy {
        CachePolicy::Default => (),
        CachePolicy::Bypass => return Err(Refusal::Cache("--no-cache")),
        CachePolicy::Directory { dir_origin, .. } => {
            return Err(Refusal::Cache(match dir_origin {
                CacheOrigin::Flag => "--cache-dir",
                CacheOrigin::Env => "WARPSPEC_CACHE_DIR",
            }));
        }
        CachePolicy::Limit { origin, .. } => {
            return Err(Refusal::Cache(match origin {
                CacheOrigin::Flag => "--cache-max",
                CacheOrigin::Env => "WARPSPEC_CACHE_MAX",
            }));
        }
    }
    if r.effects.cache.code_limit.is_some() {
        return Err(Refusal::Cache("WARPSPEC_CODE_CACHE_MAX"));
    }
    let Features {
        seq_cap_room,
        max_code_mb,
        max_temps,
        install_nvrtc,
        fp128,
        no_dense_bitmap,
        frontier,
        gpu_device,
        auto_ram,
        checkpoint,
        checkpoint_interval,
        recover,
        unsafe_symmetry_liveness,
        no_auto_widen,
        trace_limit,
        dump_dot,
        dump_states,
        coverage,
        diff_trace,
        dump_trace_json,
        dump_trace_tla,
        build_only,
        gpu_report,
    } = &r.features;
    for (requested, flag) in [
        (*gpu_report, "--gpu-report"),
        (*build_only, "--build-only"),
        (*install_nvrtc, "--install-nvrtc"),
        (gpu_device.is_some(), "--gpu-device"),
        (frontier.is_some(), "--frontier"),
        (*fp128, "--fp128"),
        (*no_dense_bitmap, "--no-dense-bitmap"),
        (auto_ram.is_some(), "--auto-ram"),
        (checkpoint.is_some(), "--checkpoint"),
        (recover.is_some(), "--recover"),
        (checkpoint_interval.is_some(), "--checkpoint-interval"),
        (*seq_cap_room, "--seq-cap-room"),
        (max_code_mb.is_some(), "--max-code-mb"),
        (max_temps.is_some(), "--max-temps"),
        (*unsafe_symmetry_liveness, "--unsafe-symmetry-liveness"),
        (*no_auto_widen, "--no-auto-widen"),
        (trace_limit.is_some(), "--trace-limit"),
        (dump_dot.is_some(), "--dump-dot"),
        (dump_states.is_some(), "--dump-states"),
        (*coverage, "--coverage"),
        (*diff_trace, "--diff-trace"),
        (dump_trace_json.is_some(), "--dump-trace-json"),
        (dump_trace_tla.is_some(), "--dump-trace-tla"),
    ] {
        if requested {
            return Err(Refusal::Feature(flag));
        }
    }
    let search = match r.backend {
        Backend::Cpu(cpu) | Backend::Automatic { cpu, cuda: None } => Ok(cpu),
        Backend::Automatic { cuda: Some(_), .. } => {
            return Err(Refusal::Backend("WARPSPEC_CUDA_BACKEND"));
        }
        Backend::Gpu { .. } => Err(Refusal::Gpu),
    };
    Ok(Plan { slots, search })
}

pub(crate) fn check(mut r: Request) -> ExitCode {
    let json = match r.effects.output {
        Output::Json => true,
        Output::Text { quiet: _ } => false,
    };
    let mut output = report::Output::new(&r, json);
    let mut startup_prints = vec![];
    let plan = match preflight(&r) {
        Ok(plan) => plan,
        Err(reason) => {
            return output.show(Err(reason.stop()), startup_prints);
        }
    };
    r.options.slots = plan.slots;
    let bounded = r.options.slots.is_some() || r.options.workers > 1;
    let run = interp::startup(
        &r.spec,
        &r.cfg,
        RunConfig::recorded(r.options, Default::default()),
        |outcome| match (outcome, plan.search) {
            (StartupOutcome::Settled(r), Err(reason)) => {
                startup_prints = r.prints;
                Err(reason.stop())
            }
            (StartupOutcome::Settled(r), Ok(_)) => Ok(report::Completion::Answer(Box::new(
                report::Answer::settled(r),
            ))),
            (StartupOutcome::Ready(ready), search) => {
                startup_prints = ready.startup_prints();
                let cpu = search.map_err(Refusal::stop)?;
                execute(ready, cpu, bounded, r.compile, &mut output)
            }
        },
    );
    output.show(run, startup_prints)
}

#[derive(Clone, Copy)]
pub(crate) enum Engine {
    Jit,
    Rustc,
}

pub(crate) enum Path {
    Compiled(Engine),
    Interpreter,
    Fallback(String),
}

fn interpret(
    ready: ReadyRun<'_, Recorded>,
    why: Option<String>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    output.start(why.map_or(Path::Interpreter, Path::Fallback));
    let (run, exit) = ready.search()?;
    Ok(report::Completion::finished(run.finish(exit)?))
}

enum Policy {
    PreferJit,
    Require(Engine),
}

impl Policy {
    fn permits_fallback(&self) -> bool {
        matches!(self, Self::PreferJit)
    }

    fn decline(
        &self,
        ready: ReadyRun<'_, Recorded>,
        reason: Stop,
        output: &mut report::Output,
    ) -> Result<report::Completion, Stop> {
        if self.permits_fallback() {
            return interpret(ready, Some(reason.message().to_owned()), output);
        }
        Err(reason)
    }
}

fn execute(
    ready: ReadyRun<'_, Recorded>,
    cpu: Cpu,
    bounded: bool,
    opts: CompileOptions,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let policy = match cpu {
        Cpu::Interp => return interpret(ready, None, output),
        Cpu::Auto => Policy::PreferJit,
        Cpu::Jit => Policy::Require(Engine::Jit),
        Cpu::Rustc => Policy::Require(Engine::Rustc),
    };
    let fallback = |ready, why, output| policy.decline(ready, Stop::Unsupported(why), output);
    if bounded {
        return fallback(
            ready,
            "fixed table capacity or parallel search".into(),
            output,
        );
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = e.to_string();
            return fallback(ready, why, output);
        }
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = match snap.compiler_input(request) {
        Ok(i) => i,
        Err(e) => return fallback(ready, e.to_string(), output),
    };
    let package = match pipeline::compile(&input, opts) {
        Ok(p) => p,
        Err(LowerError::Declined(DeclineReason::ResourceLimit { stop, .. }))
            if !policy.permits_fallback() =>
        {
            return Err(Stop::Limit(stop.to_string()));
        }
        Err(LowerError::Declined(d)) => return fallback(ready, d.to_string(), output),
        Err(LowerError::Internal(e)) => {
            return Err(Stop::Unsupported(format!("compiler defect: {e}")));
        }
    };
    let model = package
        .lir()
        .ok_or_else(|| Stop::Unsupported("probe in verdict search".into()))?;
    let layout = package.layout();
    if model.meta.view
        || model.meta.init.is_empty()
        || !model.meta.init_pruned.is_empty()
        || model.meta.init_stop.is_some()
    {
        return fallback(ready, "unsupported initial states or VIEW".into(), output);
    }
    let registers = match ready.prove_unused() {
        Some(proof) => CompiledRegisters::Unused(proof),
        None => {
            let Ok(entries) = input
                .startup
                .registers
                .into_iter()
                .map(|(k, v)| v.map(|v| (k, v)))
                .collect::<Result<Vec<_>, _>>()
            else {
                return fallback(ready, "noncanonical startup register".into(), output);
            };
            CompiledRegisters::Supplied(entries)
        }
    };
    let seen = ready.prove_unused();
    let engine = match policy {
        Policy::PreferJit => Engine::Jit,
        Policy::Require(engine) => engine,
    };
    output.start(Path::Compiled(engine));
    let found = zero_rustc::run(model, matches!(engine, Engine::Rustc), seen.is_none())?;
    if policy.permits_fallback() && found.end == End::Fault {
        return fallback(
            ready,
            "fault requires interpreter evaluation".into(),
            output,
        );
    }
    // after execution, only a verified encoding limit may fall back; damaged or undecodable
    // runner output must stop rather than retry
    let outcome = match found.outcome(model, layout, &input.startup.tree)? {
        zero_rustc::Outcome::Resolved(outcome) => outcome,
        zero_rustc::Outcome::EncodingOverflow { .. } if policy.permits_fallback() => {
            return fallback(ready, "invariant encoding overflow".into(), output);
        }
        zero_rustc::Outcome::EncodingOverflow { name, code, pruned } => {
            return report::overflow(found, model, layout, name, code, pruned);
        }
    };
    let result = {
        let seen_states = match seen {
            // recovery can reconstruct a complete set from a single chain, not a branch
            None if found.end != End::Passed
                && (found.path.len() as u64 == found.stats.distinct
                    || matches!(outcome, CompiledOutcome::RuntimeReplay { .. })) =>
            {
                CompiledSeenStates::Replay
            }
            Some(proof) => CompiledSeenStates::Unused(proof),
            None => {
                CompiledSeenStates::Supplied(found.canonical_states(layout, &input.startup.tree)?)
            }
        };
        let exit = CompiledSearchExit {
            diameter: Some(found.stats.depth),
            counts: if matches!(outcome, CompiledOutcome::RuntimeReplay { .. })
                || (matches!(found.end, End::Invariant(_)) && found.path.len() == 1)
            {
                CompiledCounts::NotCounted
            } else {
                CompiledCounts::AtStop(found.stats)
            },
            outcome,
            search_prints: vec![],
            registers,
            seen_states,
            under_symmetry: None,
        };
        let bound = ready.bind_input(&input).expect("input from this run");
        let (run, verified) = ready.accept_compiled_exit(&bound, exit)?;
        run.finish(verified)?
    };
    Ok(report::Completion::finished(result))
}

// the TLC entry point already resolved module paths and JVM properties
pub(crate) fn tlc_check(
    spec: PathBuf,
    cfg: Option<PathBuf>,
    options: Options,
    cpu: Cpu,
    gpu: bool,
    (json, no_trace): (bool, bool),
    compile: CompileOptions,
) -> ExitCode {
    debug_assert!(options.slots.is_none());
    check(Request {
        cfg: cfg.unwrap_or_else(|| spec.with_extension("cfg")),
        spec,
        mode: Mode::Bfs,
        storage: Storage {
            table: Table::Growing,
            spill: None,
            live_spill_ram: None,
        },
        backend: if gpu {
            Backend::Gpu { cuda: None }
        } else {
            Backend::Cpu(cpu)
        },
        effects: Effects {
            output: Output::new(json, false),
            no_trace,
            cache: Cache::default(),
        },
        options,
        compile,
        features: Features::default(),
    })
}
