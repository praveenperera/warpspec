//! Choose a device before search and keep its refusal separate from CPU selection
use super::{CpuOnly, Path, Plan, ViewOrder, execute};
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
pub(super) enum Platform {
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
    /// No GPU search keeps the order the check must follow under the cfg's VIEW
    Order,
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
                Stage::Order => StopTag::Kind(StopKind::Usage),
                Stage::Run => StopTag::Reason(StopDisposition::Unsupported),
            },
        }
    }

    pub(crate) fn hint(&self) -> Option<&str> {
        let hint = self.blockers[0].hint.as_str();
        (!hint.is_empty()).then_some(hint)
    }

    pub(crate) fn note(&self) -> String {
        let reason = &self.blockers[0].reason;
        match self.stage {
            Stage::Order => format!("checking on one CPU thread: {reason}"),
            Stage::Compile | Stage::Run => format!(
                "note: {} GPU ineligible ({reason}); falling back to CPU",
                self.backend.label()
            ),
        }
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
    let stop = Stop::Unsupported(match stage {
        Stage::Order => format!("--gpu with --threads 1 is not supported: {}", why.reason),
        Stage::Compile | Stage::Run => why.reason.clone(),
    });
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
    /// An option, the device or the search refused the check
    Declined(Blocker),
    /// The model has no GPU search, found before a device ran any of its code
    Uncompiled(Blocker),
    /// The check must follow one worker's order under the cfg's VIEW, for this reason
    Ordered(Blocker),
    // broken evidence or an internal device/claim defect stops in both forced and automatic modes
    Damaged(String),
}

fn settle_attempt<S, T>(
    attempt: Attempt<T>,
    state: S,
    backend: Platform,
    forced: bool,
    output: &mut report::Output,
    on_claim: impl FnOnce(S, T) -> Result<report::Completion, Stop>,
    on_fallback: impl FnOnce(S, &mut report::Output) -> Result<report::Completion, Stop>,
) -> Result<report::Completion, Stop> {
    let (why, stage) = match attempt {
        Attempt::Claim(claim) => return on_claim(state, claim),
        Attempt::Damaged(message) => return Ok(report::Completion::RunnerFault(message)),
        Attempt::Declined(why) => (why, Stage::Run),
        Attempt::Uncompiled(why) => (why, Stage::Compile),
        Attempt::Ordered(why) => (why, Stage::Order),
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

/// The compiler and device a GPU run uses, or why the selected one gives none
pub(super) fn target(cuda: Option<CudaBackend>) -> Result<Backend, Blocker> {
    match (platform(cuda), cuda) {
        (_, Some(CudaBackend::Oxide)) => {
            Err(cpu_blocker(Kind::Mode, "unsupported CUDA compiler: oxide")
                .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND"))
        }
        (Platform::Metal, _) => Ok(Backend::Metal),
        (Platform::Cuda, Some(CudaBackend::Nvrtc)) => Ok(Backend::Cuda(CudaCompiler::Nvrtc)),
        (Platform::Cuda, _) => Ok(Backend::Cuda(CudaCompiler::DirectPtx)),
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
            |_, never| match never {},
            |ready, output| on_cpu(ready, Cpu::Auto, output),
        )
    };
    if let Some(why) = cpu_option.map(cpu_only).or_else(|| behavior_files(&ready)) {
        return unanswered(Attempt::Declined(why), ready, output);
    }
    if let Some(why) = walk_runtime(&ready) {
        return unanswered(Attempt::Uncompiled(why), ready, output);
    }
    let target = match target(cuda) {
        Ok(target) => target,
        Err(why) => return unanswered(Attempt::Declined(why), ready, output),
    };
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
        Attempt::Claim(w) => ready
            .accept_walk(&w.bound, &package, w.init_generated, w.claim)
            .map(report::Completion::finished),
        Attempt::Declined(why) => unanswered(Attempt::Declined(why), ready, output),
        Attempt::Uncompiled(why) => unanswered(Attempt::Uncompiled(why), ready, output),
        Attempt::Ordered(why) => unanswered(Attempt::Ordered(why), ready, output),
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
    output.start_at(Path::Device(target, name), started);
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

/// Why no GPU search can check temporal properties of `input` under the cfg's VIEW, if it has
/// one: they need each concrete successor, and the recorded graph holds one state a view
pub(super) fn view_liveness(input: &CompilerInput<'_>, temporal: bool) -> Option<Blocker> {
    input.plan.view.as_ref().filter(|_| temporal)?;
    Some(cpu_blocker(
        Kind::Liveness,
        "temporal properties under the cfg's VIEW need each concrete successor, and the GPU \
         searches record one state for each view",
    ))
}

/// Why no GPU search can check `input` in the order the command line asks for: a level's states
/// are expanded in parallel, so which one stands for a view is any of several workers'
pub(super) fn view_order(input: &CompilerInput<'_>, order: ViewOrder) -> Option<Blocker> {
    match (order, input.plan.view.is_some()) {
        (ViewOrder::Queue, true) => Some(
            Blocker::new(
                Kind::Mode,
                "one worker under the cfg's VIEW keeps the first state of each view in TLC's \
                 queue order, which the GPU searches, expanding a level's states in parallel, \
                 do not",
                "drop --threads 1 to accept any order TLC's several workers could take, or drop \
                 --gpu to check in one worker's order on the CPU",
            )
            .about(SubjectKind::Flag, "--threads"),
        ),
        (ViewOrder::Queue | ViewOrder::Free, _) => None,
    }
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
    } else {
        match target(cuda) {
            Ok(target) => attempt(&ready, target, plan.view_order, opts, &mut engines, output),
            Err(why) => Attempt::Declined(why),
        }
    };
    settle_attempt(
        outcome,
        ready,
        backend,
        forced,
        output,
        |ready, claim| {
            let (run, verified) = ready.accept_claim(claim)?;
            Ok(report::Completion::finished(run.finish(verified)?))
        },
        |ready, output| execute(ready, Cpu::Auto, plan, opts, engines, output),
    )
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
    order: ViewOrder,
    opts: CompileOptions,
    engines: &mut super::Engines<'_>,
    output: &mut report::Output,
) -> Attempt<BoundClaim<'a>> {
    let snapshot = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => return Attempt::Uncompiled(unsupported(e)),
    };
    let input = match snapshot.compiler_input(CompileRequest::verdict(CompileTarget::Gpu)) {
        Ok(i) => i,
        Err(e) => return Attempt::Uncompiled(unsupported(e)),
    };
    // check cheap obligation/feature blockers before probing hardware or compiling GPU code
    if let Some(why) = view_liveness(&input, ready.has_liveness()) {
        return Attempt::Uncompiled(why);
    }
    if let Some(why) = view_order(&input, order) {
        return Attempt::Ordered(why);
    }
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
    let package = match compiled(&input, opts, output) {
        Ok(package) => package,
        Err(attempt) => return attempt,
    };
    let Some(bound) = ready.bind_input(&input) else {
        return Attempt::Damaged("compiler input belongs to another run".into());
    };

    let request = match ready.packed_request(&bound, &package) {
        Ok(req) => req,
        Err(e) => return Attempt::Damaged(e.message().into_owned()),
    };
    // the GPU takes the check from here, so tier 0's probe stops searching beside it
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
    match ready.bind_packed_claim(
        &bound,
        &package,
        claim,
        CompiledRegisters::Unused(registers),
        CompiledSeenStates::Unused(seen),
    ) {
        Ok(claim) => Attempt::Claim(claim),
        Err(stop) => Attempt::Damaged(stop.message().into_owned()),
    }
}

fn classify_claim_stop<T>(reason: &ClaimStop) -> Attempt<T> {
    match reason {
        ClaimStop::Capacity { limit } => Attempt::Declined(cpu_blocker(
            Kind::Capacity,
            format!("GPU search reached its {} capacity limit", limit.as_wire()),
        )),
        ClaimStop::Encoding { site } => Attempt::Declined(cpu_blocker(
            Kind::UnsupportedConstruct,
            format!("GPU encoding overflow at site {site}"),
        )),
        ClaimStop::Refusal { reason } => {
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
                |(), ()| panic!("a damaged walk settled"),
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
            site: NonZeroU64::new(7).unwrap(),
        }) else {
            panic!("expected Declined for Encoding");
        };
        assert_eq!(enc.kind, Kind::UnsupportedConstruct);
        assert_eq!(enc.reason, "GPU encoding overflow at site 7");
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
                |_, _| unreachable!(),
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
                            tier0: &mut race,
                        };
                        settle_attempt(
                            classify_device_stop::<()>(DeviceStop::Evidence(
                                Evidence::OrderedRecord(OrderedRecordError::PrunedInit),
                            )),
                            ready,
                            backend,
                            forced,
                            &mut output,
                            |_, _| unreachable!(),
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
