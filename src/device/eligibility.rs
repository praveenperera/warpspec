//! Choose a device before search and keep its refusal separate from CPU selection
use super::{CacheKey, CpuOnly, Engine, Path, Plan, deadline_from_gpu, execute, tier0};
use crate::{
    device::{
        Backend, ConstraintNames, CudaCompiler, DeviceStop, Mismatch, WalkDecline, cpu_blocker,
        run_package,
    },
    report,
    request::{Backend as Selection, Cpu, CudaBackend},
};
use serde::Serialize;
use std::{convert::Infallible, time::Instant};
use warpspec_abi::stop::StopKind;
use warpspec_abi::wire::claim::{ExitClaim, Request, SearchExit, Stop as ClaimStop};
use warpspec_abi::wire::{NonEmpty, StopDisposition, StopTag};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason,
    EffectGrant,
    control::{ControlledError, Halt},
};
use warpspec_interp::{
    BoundClaim, BoundInput, CompiledRegisters, CompiledSeenStates, CompilerInput, LiveEffects,
    ReadyRun, Stop,
};
use warpspec_lir::{
    Blocker,
    gpu::{Kind, SubjectKind},
    meta::ViewMode,
};

#[derive(Serialize, Clone, Copy, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Platform {
    Metal,
    Cuda,
}

impl From<Backend> for Platform {
    fn from(backend: Backend) -> Self {
        match backend {
            Backend::Metal => Self::Metal,
            Backend::Cuda(_) => Self::Cuda,
        }
    }
}

impl Platform {
    /// The name in prose
    pub(super) fn title(self) -> &'static str {
        match self {
            Self::Metal => "Metal",
            Self::Cuda => "CUDA",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Metal => "metal",
            Self::Cuda => "cuda",
        }
    }
}

#[derive(Serialize, Clone, Copy, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Outcome {
    Refused,
    CpuFallback,
}

/// How far a check got on the GPU before what kept it off
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    /// The model itself has no GPU search, whatever the machine or the options
    Compile,
    /// An option, the device or the search refused it
    Run,
}

#[derive(Serialize)]
pub(crate) struct Decline {
    backend: Platform,
    outcome: Outcome,
    blockers: [Blocker; 1],
    #[serde(skip)]
    stage: Stage,
}

impl Decline {
    pub(crate) fn is_refused(&self) -> bool {
        self.outcome == Outcome::Refused
    }

    pub(crate) fn is_fallback(&self) -> bool {
        self.outcome == Outcome::CpuFallback
    }

    /// How a report names this refusal, which leaves a check no answer
    pub(crate) fn stop_tag(&self) -> StopTag {
        match (&self.blockers[0].kind, self.stage) {
            (Kind::Device, _) => StopTag::Kind(StopKind::GpuUnavailable),
            (Kind::KernelCompile, _) => StopTag::Kind(StopKind::Build),
            (Kind::Capacity, _) => StopTag::Kind(StopKind::Capacity),
            (
                Kind::WideInteger { .. }
                | Kind::UnsupportedConstruct
                | Kind::Liveness
                | Kind::Mode
                | Kind::CpuOnlyBuiltin
                | Kind::InternedHandle
                | Kind::PrunedChecks,
                stage,
            ) => match stage {
                Stage::Compile => StopTag::Declined,
                Stage::Run => StopTag::Reason(StopDisposition::Unsupported),
            },
        }
    }

    pub(crate) fn hint(&self) -> Option<&str> {
        let hint = self.blockers[0].hint.as_str();
        (!hint.is_empty()).then_some(hint)
    }

    pub(crate) fn note(&self) -> String {
        format!(
            "note: {} GPU ineligible ({}); falling back to CPU",
            self.backend.label(),
            self.blockers[0].reason
        )
    }
}

pub(super) fn platform(cuda: Option<CudaBackend>) -> Platform {
    if cfg!(target_os = "macos") && cuda.is_none() {
        Platform::Metal
    } else {
        Platform::Cuda
    }
}

/// `why`, with the CPU as the way to run the check where nothing in the spec or the flags lets it
/// run on the GPU
fn or_cpu(mut why: Blocker) -> Blocker {
    if why.hint.is_empty() {
        why.hint = "run with --cpu".into();
    }
    why
}

pub(super) fn mode(cuda: Option<CudaBackend>, why: &str, output: &mut report::Output) -> Stop {
    let why = or_cpu(cpu_blocker(Kind::Mode, why));
    refuse(platform(cuda), why, Stage::Run, output)
}

pub(super) fn mode_without_cpu(
    cuda: Option<CudaBackend>,
    why: &str,
    output: &mut report::Output,
) -> Stop {
    refuse(
        platform(cuda),
        Blocker::new(Kind::Mode, why.to_owned(), ""),
        Stage::Run,
        output,
    )
}

fn refuse(backend: Platform, why: Blocker, stage: Stage, output: &mut report::Output) -> Stop {
    let stop = Stop::Unsupported(why.reason.clone());
    output.decline = Some(Decline {
        backend,
        outcome: Outcome::Refused,
        blockers: [why],
        stage,
    });
    stop
}

enum Attempt<T> {
    Claim(T),
    /// Tier 0's probe answered or disputed the check while compiling
    Answered(Box<tier0::Settled>),
    /// Automatic compilation exceeded its time ceiling while tier 0 is still running
    Deadline,
    /// An option, the device or the search refused the check
    Declined(Blocker),
    /// The model has no GPU search, found before a device ran any of its code
    Uncompiled(Blocker),
    // broken evidence or an internal device/claim defect stops in both forced and automatic modes
    Damaged(String),
}

fn settle_attempt<S, T>(
    attempt: Attempt<T>,
    state: S,
    backend: Platform,
    forced: bool,
    output: &mut report::Output,
    on_claim: impl FnOnce(S, T, &mut report::Output) -> Result<report::Completion, Stop>,
    on_fallback: impl FnOnce(S, &mut report::Output) -> Result<report::Completion, Stop>,
) -> Result<report::Completion, Stop> {
    let (why, stage) = match attempt {
        Attempt::Claim(claim) => return on_claim(state, claim, output),
        Attempt::Answered(settled) => return *settled,
        Attempt::Deadline => {
            return Err(Stop::Fault(if forced {
                "forced GPU compilation stopped on a deadline".into()
            } else {
                "GPU compilation stopped on a deadline outside dispatch".into()
            }));
        }
        Attempt::Damaged(message) => return Ok(report::Completion::RunnerFault(message)),
        Attempt::Declined(why) => (why, Stage::Run),
        Attempt::Uncompiled(why) => (why, Stage::Compile),
    };
    if forced {
        return Err(refuse(backend, or_cpu(why), stage, output));
    }
    output.decline = Some(Decline {
        backend,
        outcome: Outcome::CpuFallback,
        blockers: [or_cpu(why)],
        stage,
    });
    on_fallback(state, output)
}

/// Where a check runs first
enum Route {
    Cpu(Cpu),
    /// The GPU, which `forced` keeps from falling back to the CPU
    Device {
        cuda: Option<CudaBackend>,
        forced: bool,
    },
}

impl Route {
    fn of(selection: Selection) -> Self {
        match selection {
            Selection::Cpu(cpu) => Self::Cpu(cpu),
            // an explicit non-auto --cpu-backend selects that CPU engine directly
            Selection::Automatic {
                cpu: cpu @ (Cpu::Interp | Cpu::Jit | Cpu::Rustc),
                ..
            } => Self::Cpu(cpu),
            Selection::Automatic {
                cpu: Cpu::Auto,
                cuda,
            } => Self::Device {
                cuda,
                forced: false,
            },
            Selection::Gpu { cuda } => Self::Device { cuda, forced: true },
        }
    }
}

/// The compiler and device a GPU run uses
pub(super) fn target(cuda: Option<CudaBackend>) -> Backend {
    match (platform(cuda), cuda) {
        (Platform::Metal, _) => Backend::Metal,
        (Platform::Cuda, Some(CudaBackend::Nvrtc)) => Backend::Cuda(CudaCompiler::Nvrtc),
        (Platform::Cuda, Some(CudaBackend::Ptx) | None) => Backend::Cuda(CudaCompiler::DirectPtx),
    }
}

fn cpu_only(option: CpuOnly) -> Blocker {
    let flag = option.flag();
    cpu_blocker(Kind::Mode, format!("{flag} requires a CPU search")).about(SubjectKind::Flag, flag)
}

/// Runs random walks on the selected backend, with `on_cpu` for a CPU selection and for what
/// automatic mode declines on the GPU
pub(super) fn dispatch_walks<'a>(
    ready: ReadyRun<'a, LiveEffects>,
    selection: Selection,
    cpu_option: Option<CpuOnly>,
    opts: CompileOptions,
    cache: Option<&crate::cache::Store>,
    output: &mut report::Output,
    on_cpu: impl FnOnce(
        ReadyRun<'a, LiveEffects>,
        Cpu,
        &mut report::Output,
    ) -> Result<report::Completion, Stop>,
) -> Result<report::Completion, Stop> {
    let (cuda, forced) = match Route::of(selection) {
        Route::Cpu(cpu) => return on_cpu(ready, cpu, output),
        Route::Device { cuda, forced } => (cuda, forced),
    };
    let backend = platform(cuda);
    // settles a run with no claim, which leaves the walks to the CPU or stops
    let unanswered = |attempt: Attempt<Infallible>, ready, output: &mut report::Output| {
        settle_attempt(
            attempt,
            ready,
            backend,
            forced,
            output,
            |_, never, _| match never {},
            |ready, output| on_cpu(ready, Cpu::Auto, output),
        )
    };
    if let Some(why) = cpu_option.map(cpu_only).or_else(|| behavior_files(&ready)) {
        return unanswered(Attempt::Declined(why), ready, output);
    }
    if let Some(why) = walk_runtime(&ready) {
        return unanswered(Attempt::Uncompiled(why), ready, output);
    }
    let target = target(cuda);
    let snapshot = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = unsupported(e);
            return unanswered(Attempt::Uncompiled(why), ready, output);
        }
    };
    let input = match snapshot.compiler_input(CompileRequest::verdict(CompileTarget::Gpu)) {
        Ok(i) => i,
        Err(e) => return unanswered(Attempt::Uncompiled(unsupported(e)), ready, output),
    };
    if let Some(why) = walk_view(&input).or_else(|| walk_liveness(&input)) {
        return unanswered(Attempt::Uncompiled(why), ready, output);
    }
    let package = match compiled(&input, opts, output) {
        Ok(package) => package,
        Err(attempt) => return unanswered(attempt, ready, output),
    };
    match walks(&ready, target, &input, &package, cache, output) {
        Attempt::Claim(w) => {
            if let Some(why) = super::before_decode(&ready, &package, !forced) {
                output.start(Path::Fallback(super::Fallback::new(
                    super::FallbackKind::Unsettled,
                    why,
                )));
                return ready.walk().map(report::Completion::finished);
            }
            ready
                .accept_walk(&w.bound, &package, w.init_generated, w.claim)
                .map(report::Completion::finished)
        }
        Attempt::Answered(settled) => *settled,
        Attempt::Deadline => unanswered(Attempt::Deadline, ready, output),
        Attempt::Declined(why) => unanswered(Attempt::Declined(why), ready, output),
        Attempt::Uncompiled(why) => unanswered(Attempt::Uncompiled(why), ready, output),
        Attempt::Damaged(message) => unanswered(Attempt::Damaged(message), ready, output),
    }
}

pub(super) fn behavior_files(ready: &ReadyRun<'_, LiveEffects>) -> Option<Blocker> {
    ready
        .writes_behavior_files()
        .then(|| cpu_blocker(Kind::Mode, "GPU walks do not emit behavior trace files"))
}

/// The interpreter owns initial and action PROPERTY checks, prints, draws and registers
pub(super) fn walk_runtime(ready: &ReadyRun<'_, LiveEffects>) -> Option<Blocker> {
    ready.needs_tlc_runtime().then(|| {
        cpu_blocker(
            Kind::CpuOnlyBuiltin,
            "these walks require the interpreter for TLC runtime operations, properties or seeded draws",
        )
    })
}

/// A device's walks with the run they are bound to
struct Walked<'run, 's> {
    bound: BoundInput<'run, 's>,
    init_generated: u64,
    claim: ExitClaim,
}

fn walks<'run, 's>(
    ready: &ReadyRun<'run, LiveEffects>,
    target: Backend,
    input: &'s CompilerInput<'s>,
    package: &CompiledPackage,
    cache: Option<&crate::cache::Store>,
    output: &mut report::Output,
) -> Attempt<Walked<'run, 's>> {
    let Some(model) = package.lir() else {
        return Attempt::Damaged(Mismatch::Package.to_string());
    };
    let init_generated = model.meta.init_generated;
    let Some(bound) = ready.bind_input(input) else {
        return Attempt::Damaged("compiler input belongs to another run".into());
    };
    let request = match ready.walk_request(&bound, package) {
        Ok(request) => request,
        Err(e) => return Attempt::Damaged(e.message().into_owned()),
    };
    // walk admission reads no device, so its refusal names the walk rather than a missing GPU
    if !model.meta.walkable_init() {
        return Attempt::Uncompiled(unsupported(WalkDecline::Initial));
    }
    match on_device(
        target,
        package,
        request,
        ConstraintNames::default(),
        cache,
        |_| {},
        output,
    ) {
        Ok(claim) => Attempt::Claim(Walked {
            bound,
            init_generated,
            claim,
        }),
        Err(attempt) => attempt,
    }
}

/// Runs `request` on the device and gives the claim of an answer, naming the device in the
/// report; `starts` runs once the device is found, right before its search
fn on_device<T>(
    target: Backend,
    package: &CompiledPackage,
    request: Request,
    constraints: ConstraintNames,
    cache: Option<&crate::cache::Store>,
    starts: impl FnOnce(&mut report::Output),
    output: &mut report::Output,
) -> Result<ExitClaim, Attempt<T>> {
    probe_device(target.into()).map_err(Attempt::Declined)?;
    starts(output);
    let started = Instant::now();
    let session = match target {
        Backend::Cuda(compiler) => cache.and_then(|store| store.cuda_session(compiler)),
        Backend::Metal => None,
    };
    let exit = run_package(target, package, request, constraints, session)
        .map_err(classify_device_stop)?;
    if let SearchExit::Stopped(stop) = exit.claim().outcome() {
        return Err(classify_claim_stop(&stop.reason));
    }
    let Some(name) = exit.device.clone() else {
        return Err(Attempt::Damaged(
            "GPU search returned a claim without a device name".into(),
        ));
    };
    output.ran(Path::Device(target, name), started);
    Ok(exit.into_claim())
}

/// The temporal PROPERTY that keeps random walks off the GPU, if any: the liveness pass checks the
/// graph a search records, which a walk has none of
pub(super) fn walk_liveness(input: &CompilerInput<'_>) -> Option<Blocker> {
    let property = &input.checks.temporal.first()?.source.name;
    let why = format!("GPU walks do not check the temporal property {property}");
    Some(cpu_blocker(Kind::Liveness, why).about(SubjectKind::Property, property))
}

pub(super) fn walk_view(input: &CompilerInput<'_>) -> Option<Blocker> {
    input
        .plan
        .view
        .is_some()
        .then(|| unsupported(ViewMode::Simulate.why()))
}

pub(super) fn finalizer_registers() -> Blocker {
    unsupported("finalizers need registers")
}

pub(super) fn finalizer_seen_states() -> Blocker {
    unsupported("finalizers need seen states")
}

pub(super) fn live_spill() -> Blocker {
    cpu_blocker(Kind::Mode, "GPU liveness graphs cannot spill")
        .about(SubjectKind::Env, "WARPSPEC_LIVE_SPILL_RAM")
}

pub(crate) fn compile_deadline(backend: Platform) -> Decline {
    Decline {
        backend,
        outcome: Outcome::CpuFallback,
        blockers: [or_cpu(
            cpu_blocker(Kind::Mode, super::COMPILE_DEADLINE_REASON)
                .about(SubjectKind::Env, "WARPSPEC_COMPILE_MAX_MS"),
        )],
        stage: Stage::Run,
    }
}

fn compiled<T>(
    input: &CompilerInput<'_>,
    opts: CompileOptions,
    output: &mut report::Output,
) -> Result<CompiledPackage, Attempt<T>> {
    let generating = Instant::now();
    let package =
        pipeline::compile(input, opts).map_err(|error| match super::lower_decline(error) {
            Ok(reason) => Attempt::Uncompiled(compile_error(reason)),
            Err(stop) => Attempt::Damaged(stop.message().into_owned()),
        })?;
    output.generated(&package, generating.elapsed());
    Ok(package)
}

fn compiled_under<T>(
    input: &CompilerInput<'_>,
    opts: CompileOptions,
    tier0: &mut tier0::Race,
    deadline: Option<Instant>,
    output: &mut report::Output,
) -> Result<CompiledPackage, Attempt<T>> {
    let generating = Instant::now();
    let watch = tier0::CompileWatch::new(tier0, output, Path::Interpreter, deadline);
    let compiled = pipeline::compile_under(input, opts, &watch);
    if let Some(settled) = watch.into_settled() {
        return Err(Attempt::Answered(Box::new(settled)));
    }
    let package = match compiled {
        Ok(package) => package,
        Err(ControlledError::Halted(Halt::Answered)) => {
            return Err(Attempt::Damaged(
                "compilation halted as answered without a tier-0 answer".into(),
            ));
        }
        Err(ControlledError::Halted(Halt::Deadline)) => return Err(Attempt::Deadline),
        Err(ControlledError::Lower(error)) => {
            return Err(match super::lower_decline(error) {
                Ok(reason) => Attempt::Uncompiled(compile_error(reason)),
                Err(stop) => Attempt::Damaged(stop.message().into_owned()),
            });
        }
    };
    output.generated(&package, generating.elapsed());
    Ok(package)
}

/// Computes the CPU pre-compile cache key once and reports whether a valid current-target
/// `.wscode` image already exists, storing the key on `engines` so `execute` does not re-parse
/// sources
fn check_warm_cpu_image<'a>(
    ready: &ReadyRun<'_, LiveEffects>,
    opts: CompileOptions,
    engines: &mut super::Engines<'a>,
) -> bool {
    let Some(store) = engines.cache else {
        return false;
    };
    if !store.keeps_images() || !store.has_code_dir() {
        return false;
    }
    let Ok(snap) = ready.snapshot() else {
        return false;
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let Ok(input) = snap.compiler_input(request) else {
        return false;
    };
    let key = store.input_key(ready.source_deps(), &input, Engine::Jit.compilation(opts));
    let warm = key.as_ref().is_some_and(|k| k.has_cached_image(opts));
    engines.cpu_key = CacheKey::Computed(key);
    warm
}

pub(super) fn dispatch(
    ready: ReadyRun<'_, LiveEffects>,
    selection: Selection,
    plan: &Plan,
    opts: CompileOptions,
    mut engines: super::Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let (cuda, forced) = match Route::of(selection) {
        Route::Cpu(cpu) => return execute(ready, cpu, plan, opts, engines, output),
        Route::Device { cuda, forced } => (cuda, forced),
    };
    let backend = platform(cuda);
    let outcome = if let Some(flag) = plan.cpu_only.first().copied() {
        Attempt::Declined(cpu_only(flag))
    } else if plan.live_spill_ram.is_some() && ready.has_liveness() {
        Attempt::Declined(live_spill())
    } else if !forced && ready.prove_unused::<warpspec_interp::Registers>().is_none() {
        Attempt::Uncompiled(finalizer_registers())
    } else if !forced
        && ready
            .prove_unused::<warpspec_interp::SeenStates>()
            .is_none()
    {
        Attempt::Uncompiled(finalizer_seen_states())
    } else if !forced && let Some(why) = no_gpu_env() {
        Attempt::Declined(why)
    } else {
        // a validated warm CPU .wscode image gives up the tier-0 probe before GPU or CPU
        // compilation starts so it never races tier 0 or hits WARPSPEC_COMPILE_MAX_MS
        if !forced && engines.tier0.is_running() && check_warm_cpu_image(&ready, opts, &mut engines)
        {
            engines.tier0.give_up();
        }
        if !forced && let Some(settled) = engines.tier0.look(Path::Interpreter, output) {
            Attempt::Answered(Box::new(settled))
        } else if !forced && let Err(why) = probe_device(backend) {
            Attempt::Declined(why)
        } else {
            attempt(
                &ready,
                target(cuda),
                forced,
                opts,
                plan,
                &mut engines,
                output,
            )
        }
    };
    match outcome {
        Attempt::Deadline => {
            if forced {
                return Err(Stop::Fault(
                    "forced GPU compilation stopped on a deadline".into(),
                ));
            }
            deadline_from_gpu(ready, backend, plan, opts, engines, output)
        }
        other => settle_attempt(
            other,
            ready,
            backend,
            forced,
            output,
            |ready, claim, output| {
                let claim = match claim {
                    Ok(claim) => claim,
                    Err(why) => {
                        let why = super::Fallback::new(super::FallbackKind::Unsettled, why);
                        return super::interpret(ready, plan, Some(why), output);
                    }
                };
                let (run, verified) = ready.accept_claim(claim)?;
                Ok(report::Completion::finished(run.finish(verified)?))
            },
            |ready, output| execute(ready, Cpu::Auto, plan, opts, engines, output),
        ),
    }
}

pub(super) fn unsupported(why: impl ToString) -> Blocker {
    cpu_blocker(Kind::UnsupportedConstruct, why)
}

pub(super) fn compile_error(error: DeclineReason) -> Blocker {
    let kind = match &error {
        DeclineReason::UncompiledTemporal { name } => {
            return cpu_blocker(Kind::Liveness, &error).about(SubjectKind::Property, name);
        }
        DeclineReason::DeviceLiveness(why) => return why.blocker("GPU"),
        DeclineReason::Encoding { name, .. } => {
            return cpu_blocker(Kind::Capacity, &error).about(SubjectKind::Variable, name);
        }
        DeclineReason::InternedHandle { variable } => {
            let blocker = cpu_blocker(Kind::InternedHandle, &error);
            return match variable {
                Some((_, name)) => blocker.about(SubjectKind::Variable, name),
                None => blocker,
            };
        }
        DeclineReason::IntegerWidth
        | DeclineReason::Budget { .. }
        | DeclineReason::Expansion(_)
        | DeclineReason::ResourceLimit { .. }
        | DeclineReason::LayoutLimit { .. } => Kind::Capacity,
        // no initial state exists to start a device search
        DeclineReason::InitialEvaluation | DeclineReason::StateArithmetic => Kind::Mode,
        DeclineReason::UnsupportedEffect { .. } => Kind::CpuOnlyBuiltin,
        DeclineReason::UnsupportedFeature { .. }
        | DeclineReason::UnboundedSet { .. }
        | DeclineReason::IdentitySensitive { .. }
        | DeclineReason::StartupAdmission { .. }
        | DeclineReason::UnboundedRecursion { .. } => Kind::UnsupportedConstruct,
    };
    cpu_blocker(kind, error)
}

pub(super) fn no_gpu_env() -> Option<Blocker> {
    std::env::var_os("WARPSPEC_NO_GPU")
        .is_some_and(|v| !v.is_empty())
        .then(|| {
            Blocker::new(
                Kind::Device,
                "WARPSPEC_NO_GPU is set",
                "unset WARPSPEC_NO_GPU (it keeps every check off the GPU)",
            )
            .about(SubjectKind::Env, "WARPSPEC_NO_GPU")
        })
}

/// The name of the device a check would run on, or why `platform` has none here
pub(super) fn probe_device(platform: Platform) -> Result<String, Blocker> {
    if let Some(b) = no_gpu_env() {
        return Err(b);
    }
    match platform {
        Platform::Metal => {
            #[cfg(all(target_os = "macos", feature = "metal"))]
            {
                warpspec_metal::runtime::Gpu::new()
                    .map(|gpu| gpu.name())
                    .map_err(|e| cpu_blocker(Kind::Device, e))
            }
            #[cfg(not(all(target_os = "macos", feature = "metal")))]
            {
                Err(cpu_blocker(Kind::Device, crate::device::metal::UNAVAILABLE))
            }
        }
        Platform::Cuda => {
            let devices = warpspec_cuda::driver::Driver::load()
                .and_then(|driver| driver.devices())
                .map_err(|e| cpu_blocker(Kind::Device, e))?;
            match devices.into_iter().next() {
                Some(first) => Ok(first.name),
                None => Err(cpu_blocker(Kind::Device, "no CUDA device found")),
            }
        }
    }
}

pub(super) fn constraint_names(
    (state, action): (Vec<Option<&str>>, Vec<Option<&str>>),
) -> Result<ConstraintNames, Blocker> {
    let parse = |list: Vec<Option<&str>>, what: &str| {
        list.into_iter()
            .map(|name| {
                name.and_then(|n| NonEmpty::try_from(n.to_owned()).ok())
                    .ok_or_else(|| unsupported(format!("unnamed {what} constraint")))
            })
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(ConstraintNames {
        state: parse(state, "state")?,
        action: parse(action, "action")?,
    })
}

// pre-execution, capacity, and known GPU evidence-format declines may retry on CPU (GPU
// models have no effects); driver faults, metadata corruption, and contradictory evidence
// stop in both forced and automatic modes
fn attempt<'a>(
    ready: &ReadyRun<'a, LiveEffects>,
    target: Backend,
    forced: bool,
    opts: CompileOptions,
    plan: &Plan,
    engines: &mut super::Engines<'_>,
    output: &mut report::Output,
) -> Attempt<Result<BoundClaim<'a>, String>> {
    let snapshot = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => return Attempt::Uncompiled(unsupported(e)),
    };
    let input = match snapshot.compiler_input(CompileRequest::verdict(CompileTarget::Gpu)) {
        Ok(i) => i,
        Err(e) => return Attempt::Uncompiled(unsupported(e)),
    };
    // check cheap obligation/feature blockers before probing hardware or compiling GPU code
    let Some(registers) = ready.prove_unused() else {
        return Attempt::Uncompiled(finalizer_registers());
    };
    let Some(seen) = ready.prove_unused() else {
        return Attempt::Uncompiled(finalizer_seen_states());
    };
    let constraints = match constraint_names(input.constraint_names()) {
        Ok(c) => c,
        Err(b) => return Attempt::Uncompiled(b),
    };
    let deadline = (!forced && plan.needs_compiled().is_none())
        .then_some(engines.compile_deadline)
        .flatten();
    let package = match compiled_under(&input, opts, engines.tier0, deadline, output) {
        Ok(package) => package,
        Err(attempt) => return attempt,
    };
    let Some(lir) = package.lir() else {
        return Attempt::Damaged(Mismatch::Package.to_string());
    };
    // initial VIEW evaluation errors have no fault record the GPU can report
    if lir.meta.view_init_error() {
        return Attempt::Uncompiled(unsupported(DeviceStop::InitView));
    }
    let Some(bound) = ready.bind_input(&input) else {
        return Attempt::Damaged("compiler input belongs to another run".into());
    };

    let request = match ready.packed_request(&bound, &package) {
        Ok(req) => req,
        Err(e) => return Attempt::Damaged(e.message().into_owned()),
    };
    if let Some(settled) = engines.tier0.look(Path::Interpreter, output) {
        return Attempt::Answered(Box::new(settled));
    }
    // GPU kernel build and search take the check from here, so tier 0's probe stops beside it
    let starts = |output: &mut report::Output| engines.tier0.promote(output);
    let cache = engines.cache;
    let claim = match on_device(
        target,
        &package,
        request,
        constraints,
        cache,
        starts,
        output,
    ) {
        Ok(claim) => claim,
        Err(attempt) => return attempt,
    };
    if let Some(why) =
        super::before_decode(ready, &package, !forced && plan.needs_compiled().is_none())
    {
        return Attempt::Claim(Err(why));
    }
    match ready.bind_packed_claim(
        &bound,
        &package,
        claim,
        CompiledRegisters::Unused(registers),
        CompiledSeenStates::Unused(seen),
    ) {
        Ok(claim) => Attempt::Claim(Ok(claim)),
        Err(stop) => Attempt::Damaged(stop.message().into_owned()),
    }
}

fn classify_claim_stop<T>(reason: &ClaimStop) -> Attempt<T> {
    match reason {
        ClaimStop::Capacity { limit } => Attempt::Declined(cpu_blocker(
            Kind::Capacity,
            format!("GPU search reached its {} capacity limit", limit.as_wire()),
        )),
        ClaimStop::Fork { .. } => Attempt::Declined(cpu_blocker(
            Kind::UnsupportedConstruct,
            "GPU successor multiplicity overflow",
        )),
        ClaimStop::Encoding { site, reason, .. } => Attempt::Declined(cpu_blocker(
            Kind::UnsupportedConstruct,
            match reason {
                Some(trap) => format!("GPU encoding overflow ({trap}) at site {site}"),
                None => format!("GPU encoding overflow at site {site}"),
            },
        )),
        ClaimStop::Refusal { reason, .. } | ClaimStop::Unsettled { reason, .. } => {
            Attempt::Declined(cpu_blocker(Kind::UnsupportedConstruct, reason.as_str()))
        }
        ClaimStop::Internal { message } => {
            Attempt::Damaged(format!("GPU search failed: {}", message.as_str()))
        }
    }
}

fn classify_device_stop<T>(error: DeviceStop) -> Attempt<T> {
    match error.decline_blocker() {
        Some(b) => Attempt::Declined(b),
        None => Attempt::Damaged(error.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::device::{Evidence, Metadata, Mismatch, WalkMismatch};
    use std::num::NonZeroU64;
    use warpspec_abi::SiteRef;
    use warpspec_abi::stop::CapacityKind;
    use warpspec_abi::wire::claim::ClaimError;
    use warpspec_gpu::Inconsistency;
    use warpspec_gpu::trace::OrderedRecordError;

    #[test]
    fn automatic_cpu_lookup_reuses_checked_and_generated_images() {
        use crate::cache::test_support::store_for_check;
        use crate::dispatch::{CheckEffects, Engines, preflight, test_support::count_compiles};
        use crate::request::{Cli, Cmd};
        use clap::Parser;
        use std::fs;
        use warpspec_interp::{RunConfig, StartupOutcome, Verdict, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let spec = root.join("Ring.tla");
        let cfg = spec.with_extension("cfg");
        fs::write(&spec, "---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 6\n====\n").unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        let check = |cache: &std::path::Path, warm: bool| {
            let Cmd::Check(args) = Cli::try_parse_from([
                "warpspec",
                "check",
                spec.to_str().unwrap(),
                "--cache-dir",
                cache.to_str().unwrap(),
            ])
            .unwrap()
            .cmd
            else {
                unreachable!()
            };
            let req = args.try_into_request().unwrap();
            let plan = preflight(&req).ok().unwrap();
            let store = store_for_check(&req).unwrap().unwrap();
            let effects = CheckEffects::new().unwrap();
            let mut output = report::Output::new(&req);
            startup(
                &spec,
                &cfg,
                RunConfig {
                    grant: effects.grant(),
                    limits: tier0::search_limits(),
                    options: req.options,
                },
                |outcome| {
                    let StartupOutcome::Ready(ready) = outcome else {
                        panic!("expected search")
                    };
                    let mut engines = Engines {
                        cache: Some(&store),
                        effects: None,
                        tier0: &mut tier0::Race::without_probe(&effects),
                        compile_deadline: None,
                        cpu_key: CacheKey::Uncomputed,
                    };
                    // exercise the lookup before device selection without probing hardware
                    assert_eq!(
                        check_warm_cpu_image(&ready, req.compile, &mut engines),
                        warm
                    );
                    let CacheKey::Computed(Some(key)) = &engines.cpu_key else {
                        panic!("missing CPU key")
                    };
                    let key = key.key().to_string();
                    let (calls, result) = count_compiles(|| {
                        execute(ready, Cpu::Auto, &plan, req.compile, engines, &mut output)
                    });
                    let report::Completion::Answer(report::Answer::Finished(answer)) = result?
                    else {
                        panic!("expected answer")
                    };
                    assert_eq!(answer.report.verdict, Verdict::Passed);
                    let stats = &answer.report.stats;
                    assert_eq!(
                        (stats.generated, stats.distinct, stats.queue, stats.depth),
                        (7, 6, 0, 6)
                    );
                    assert_eq!(calls, usize::from(!warm));
                    Ok(key)
                },
            )
            .unwrap()
        };

        // an existing code directory makes the first miss cache its computed key
        let cache = root.join("checked");
        fs::create_dir_all(cache.join("v1/code")).unwrap();
        let key = check(&cache, false);
        assert!(cache.join(format!("v1/code/{key}.wscode")).is_file());
        assert_eq!(check(&cache, true), key);

        let cache = root.join("generated");
        let Cmd::Gen(args) = Cli::try_parse_from([
            "warpspec",
            "gen",
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            root.to_str().unwrap(),
            "--target",
            "wscode",
            "--cache-dir",
            cache.to_str().unwrap(),
        ])
        .unwrap()
        .cmd
        else {
            unreachable!()
        };
        crate::generate::run(*args).unwrap();
        let manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(root.join("Ring.manifest.json")).unwrap()).unwrap();
        assert_eq!(manifest["files"][0]["key"], key);
        assert_eq!(
            fs::read(root.join("Ring.wscode")).unwrap(),
            fs::read(cache.join(format!("v1/code/{key}.wscode"))).unwrap()
        );
        assert_eq!(check(&cache, true), key);
    }

    #[test]
    fn generation_and_layout_limits_are_capacity_blockers_before_search() {
        use warpspec_gen::pipeline::types::{Budget, EncodingLimit, GenerationLimit};
        for what in [Budget::CodeBytes, Budget::Temporaries] {
            let blocker = compile_error(DeclineReason::Budget {
                what,
                size: 6,
                limit: GenerationLimit::Requested(NonZeroU64::new(5).unwrap()),
            });
            assert_eq!(blocker.kind, Kind::Capacity);
        }
        let mut budget = warpspec_lir::budget::NodeBudget::default();
        let err = budget.charge(u64::MAX).unwrap_err();
        assert_eq!(compile_error(err.into()).kind, Kind::Capacity);
        let blocker = compile_error(DeclineReason::Encoding {
            name: "x".into(),
            limit: EncodingLimit::Integer {
                source: warpspec_gen::pipeline::types::LimitSource::Requested,
                bits: 7,
                available: 6,
            },
        });
        assert_eq!(blocker.kind, Kind::Capacity);
        let subject = blocker.subject.unwrap();
        assert_eq!(subject.kind, SubjectKind::Variable);
        assert_eq!(subject.name, "x");
        assert_eq!(
            compile_error(DeclineReason::InitialEvaluation).kind,
            Kind::Mode
        );
    }

    #[test]
    fn broken_evidence_and_internal_errors_are_damaged_not_declines() {
        for err in [
            DeviceStop::Driver("checker error: visited set inconsistency".into()),
            DeviceStop::Evidence(Evidence::DisplayOnly),
            DeviceStop::Evidence(Evidence::Device(Inconsistency::EmptyStop)),
            DeviceStop::Evidence(Evidence::Broken(0)),
            DeviceStop::Evidence(Evidence::UnknownInvariant(0)),
            DeviceStop::Evidence(Evidence::Code(0)),
            DeviceStop::Evidence(Evidence::Index),
            DeviceStop::Evidence(Evidence::OrderedRecord(OrderedRecordError::Length)),
            DeviceStop::Evidence(Evidence::OrderedRecord(OrderedRecordError::Outcome {
                at: 0,
            })),
            DeviceStop::Evidence(Evidence::OrderedRecord(OrderedRecordError::Copy { at: 0 })),
            DeviceStop::Evidence(Evidence::OrderedRecord(OrderedRecordError::Limit {
                at: 0,
                site: SiteRef::Generated,
            })),
            DeviceStop::Evidence(Evidence::OrderedRecord(OrderedRecordError::Fault {
                at: 0,
                code: 0,
            })),
            DeviceStop::Evidence(Evidence::OrderedRecord(OrderedRecordError::Site {
                at: 0,
                site: SiteRef::Fork,
            })),
            DeviceStop::Evidence(Evidence::Trapped),
            DeviceStop::Claim(ClaimError::Evidence),
            DeviceStop::Request(Mismatch::Model),
            DeviceStop::Request(Mismatch::Liveness),
            DeviceStop::Evidence(Evidence::Lasso("has no cycle")),
            DeviceStop::Metadata(Metadata::NoSlots),
            WalkMismatch::Totals.into(),
            WalkMismatch::Replay.into(),
            WalkMismatch::State(0).into(),
        ] {
            assert!(
                matches!(classify_device_stop::<()>(err), Attempt::Damaged(_)),
                "expected Damaged stop"
            );
        }
        let Attempt::Damaged(msg) = classify_claim_stop::<()>(&ClaimStop::Internal {
            message: "kernel fault".to_owned().try_into().unwrap(),
        }) else {
            panic!("expected Damaged stop");
        };
        assert_eq!(msg, "GPU search failed: kernel fault");
    }

    #[test]
    fn damaged_walks_stop_even_automatic_selection() {
        for forced in [true, false] {
            let result = settle_attempt(
                classify_device_stop::<()>(WalkMismatch::Replay.into()),
                (),
                Platform::Cuda,
                forced,
                &mut report::Output::default(),
                |(), (), _| panic!("a damaged walk settled"),
                |(), _| panic!("a damaged walk fell back to the CPU"),
            );
            assert!(matches!(result, Ok(report::Completion::RunnerFault(_))));
        }
    }

    #[test]
    fn walks_the_kernels_cannot_judge_are_declined() {
        for why in [
            WalkDecline::Initial,
            WalkDecline::Encoding,
            WalkDecline::ChoiceFault,
            WalkDecline::Copies,
            WalkDecline::Retries,
            WalkDecline::Fault,
        ] {
            let Attempt::Declined(b) = classify_device_stop::<()>(DeviceStop::Walk(why)) else {
                panic!("expected Declined for {why:?}");
            };
            assert_eq!(b.kind, Kind::UnsupportedConstruct);
            assert_eq!(b.reason, why.to_string());
        }
    }

    #[test]
    fn unsupported_gpu_evidence_formats_are_declines_not_damage() {
        for evidence in [
            Evidence::OrderedRecord(OrderedRecordError::PrunedInit),
            Evidence::InitView,
            Evidence::UnraisedInvariant(0),
            Evidence::PrunedProperty(0),
            Evidence::OrderedRecord(OrderedRecordError::Constraint { at: 0 }),
            Evidence::OrderedRecord(OrderedRecordError::Unassigned { at: 0 }),
            Evidence::OrderedRecord(OrderedRecordError::Site {
                at: 0,
                site: SiteRef::Generated,
            }),
        ] {
            let Attempt::Declined(b) = classify_device_stop::<()>(DeviceStop::Evidence(evidence))
            else {
                panic!("expected Declined for unsupported GPU evidence");
            };
            assert_eq!(b.kind, Kind::UnsupportedConstruct);
            assert_eq!(or_cpu(b).hint, "run with --cpu");
        }
    }

    #[test]
    fn pre_execution_and_capacity_stops_are_declines_with_specific_stop_kinds() {
        let cases = [
            (
                DeviceStop::Device("no GPU".into()),
                Kind::Device,
                StopKind::GpuUnavailable,
            ),
            (
                DeviceStop::Load("compile failed".into()),
                Kind::KernelCompile,
                StopKind::Build,
            ),
            (
                DeviceStop::Memory("out of VRAM".into()),
                Kind::Capacity,
                StopKind::Capacity,
            ),
            (
                DeviceStop::Evidence(Evidence::TraceLimit(1 << 26)),
                Kind::Capacity,
                StopKind::Capacity,
            ),
            (
                DeviceStop::Liveness("raised an error".into()),
                Kind::Liveness,
                StopKind::Runner,
            ),
        ];
        for (err, expected_kind, expected_stop_kind) in cases {
            let Attempt::Declined(b) = classify_device_stop::<()>(err) else {
                panic!("expected Declined");
            };
            assert_eq!(b.kind, expected_kind);
            let decline = Decline {
                backend: Platform::Cuda,
                outcome: Outcome::Refused,
                blockers: [b],
                stage: Stage::Run,
            };
            assert_eq!(decline.stop_tag().kind(), expected_stop_kind);
        }
        let Attempt::Declined(cap) = classify_claim_stop::<()>(&ClaimStop::Capacity {
            limit: CapacityKind::TableFull,
        }) else {
            panic!("expected Declined for Capacity");
        };
        assert_eq!(cap.kind, Kind::Capacity);
        assert_eq!(
            cap.reason,
            "GPU search reached its table_full capacity limit"
        );
        let Attempt::Declined(enc) = classify_claim_stop::<()>(&ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(7).unwrap(),
            reason: None,
        }) else {
            panic!("expected Declined for Encoding");
        };
        assert_eq!(enc.kind, Kind::UnsupportedConstruct);
        assert_eq!(enc.reason, "GPU encoding overflow at site 7");
        let Attempt::Declined(enc_trap) = classify_claim_stop::<()>(&ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(9).unwrap(),
            reason: Some(warpspec_abi::TrapReason::Capacity),
        }) else {
            panic!("expected Declined for typed Encoding trap");
        };
        assert_eq!(enc_trap.kind, Kind::UnsupportedConstruct);
        assert_eq!(
            enc_trap.reason,
            format!(
                "GPU encoding overflow ({}) at site 9",
                warpspec_abi::TrapReason::Capacity.description()
            )
        );
        let decline = Decline {
            backend: Platform::Cuda,
            outcome: Outcome::Refused,
            blockers: [enc],
            stage: Stage::Run,
        };
        assert_eq!(decline.stop_tag().kind(), StopKind::Runner);
    }

    #[test]
    fn damage_stops_both_modes_without_a_decline_or_answer() {
        for forced in [false, true] {
            let mut output = report::Output::default();
            let result = settle_attempt(
                classify_device_stop::<()>(DeviceStop::Evidence(Evidence::OrderedRecord(
                    OrderedRecordError::Length,
                ))),
                (),
                Platform::Cuda,
                forced,
                &mut output,
                |_, _, _| unreachable!(),
                |_, _| unreachable!(),
            );
            assert!(output.decline.is_none());
            assert!(matches!(result, Ok(report::Completion::RunnerFault(_))));
        }
    }

    #[test]
    fn pruned_init_retries_on_cpu_only_in_automatic_mode() {
        use std::path::Path;
        use warpspec_interp::{RunConfig, StartupOutcome, Verdict, startup};

        let spec = Path::new("specs/regress/SpillAllPruned.tla");
        for backend in [Platform::Cuda, Platform::Metal] {
            for forced in [false, true] {
                let mut output = report::Output::default();
                let effects = crate::dispatch::CheckEffects::new().unwrap();
                let result = startup(
                    spec,
                    &spec.with_extension("cfg"),
                    RunConfig {
                        grant: effects.grant(),
                        limits: Default::default(),
                        options: Default::default(),
                    },
                    |run| {
                        let StartupOutcome::Ready(ready) = run else {
                            panic!("expected a search")
                        };
                        let mut race = crate::dispatch::tier0::Race::without_probe(&effects);
                        let engines = crate::dispatch::Engines {
                            cache: None,
                            effects: None,
                            tier0: &mut race,
                            compile_deadline: None,
                            cpu_key: crate::dispatch::CacheKey::Uncomputed,
                        };
                        settle_attempt(
                            classify_device_stop::<()>(DeviceStop::Evidence(
                                Evidence::OrderedRecord(OrderedRecordError::PrunedInit),
                            )),
                            ready,
                            backend,
                            forced,
                            &mut output,
                            |_, _, _| unreachable!(),
                            |ready, output| {
                                execute(
                                    ready,
                                    Cpu::Auto,
                                    &Plan::default(),
                                    CompileOptions::default(),
                                    engines,
                                    output,
                                )
                            },
                        )
                    },
                );
                let decline = output.decline.as_ref().unwrap();
                assert_eq!(decline.backend, backend);
                assert_eq!(decline.stop_tag().kind(), StopKind::Runner);
                if forced {
                    assert!(decline.is_refused());
                    assert!(matches!(result, Err(Stop::Unsupported(_))));
                    assert_eq!(decline.stop_tag().kind().exit_code(), 1);
                } else {
                    assert!(decline.is_fallback());
                    let Ok(report::Completion::Answer(report::Answer::Finished(done))) = result
                    else {
                        panic!("expected CPU answer")
                    };
                    let r = done.report;
                    assert!(
                        matches!(r.verdict, Verdict::Violated {invariant} if invariant == "Inv")
                    );
                    assert_eq!((r.stats.generated, r.stats.distinct), (1, 0));
                    assert!(r.stats.init.is_none());
                    assert_eq!(
                        r.trace.unwrap().json["trace"],
                        serde_json::json!([{"state":1,"action":"Initial predicate","pruned":true,"tla":{"x":"1"},"vars":{"x":1}}])
                    );
                }
            }
        }
    }
}
