//! Choose a device before search and keep its refusal separate from CPU selection
use super::{
    CPU_REQUEST, CacheKey, CpuOnly, DeviceRun, DispatchPlan, Engine, Fallback, MayInterpret, Path,
    deadline_from_gpu, execute, interpret, tier0,
};
use crate::{
    cache::Installs,
    device::{
        Backend, ConstraintNames, CudaCompiler, DeviceStop, Mismatch, SearchOptions, WalkDecline,
        cpu_blocker, cuda::Toolchain, run_package,
    },
    nvrtc, report,
    request::{Backend as Selection, Cpu, Cuda, CudaBackend},
};
use serde::Serialize;
use std::{ops::ControlFlow, time::Instant};
use warpspec_abi::stop::StopKind;
use warpspec_abi::wire::claim::{ExitClaim, Request, SearchExit, Stop as ClaimStop};
use warpspec_abi::wire::{NonEmpty, StopDisposition, StopTag};
use warpspec_cuda::driver::{Driver, DriverError};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason,
    control::{ControlledError, Halt},
    lower::LowerError,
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

pub(super) fn platform(cuda: Cuda) -> Platform {
    if cfg!(target_os = "macos") && cuda.compiler.is_none() {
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

pub(super) fn mode(cuda: Cuda, why: &str, output: &mut report::Output) -> Stop {
    let why = or_cpu(cpu_blocker(Kind::Mode, why));
    refuse(platform(cuda), why, Stage::Run, output)
}

pub(super) fn mode_without_cpu(cuda: Cuda, why: &str, output: &mut report::Output) -> Stop {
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

/// How a check came to run on the GPU, which says whether the CPU may take it over
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Choice {
    /// The automatic backend tries the GPU first, with the CPU to fall back on
    Preferred,
    /// `--gpu` asks for it or no answer
    Required,
}

/// Why the GPU gave no claim
enum Refusal {
    /// An option, the device or the search refused the check
    Declined(Blocker),
    /// The model has no GPU search, found before a device ran any of its code
    Uncompiled(Blocker),
    /// Broken evidence or an internal device or claim defect, which the CPU never covers for
    Damaged(String),
}

impl Refusal {
    /// What the refusal makes of the check: the stop it ends with, or the CPU's turn, which
    /// `output` then names the GPU's reason beside
    fn settle(
        self,
        choice: Choice,
        backend: Platform,
        output: &mut report::Output,
    ) -> ControlFlow<Result<report::Completion, Stop>> {
        let (why, stage) = match self {
            Self::Damaged(message) => {
                return ControlFlow::Break(Ok(report::Completion::RunnerFault(message)));
            }
            Self::Declined(why) => (why, Stage::Run),
            Self::Uncompiled(why) => (why, Stage::Compile),
        };
        match choice {
            Choice::Required => {
                ControlFlow::Break(Err(refuse(backend, or_cpu(why), stage, output)))
            }
            Choice::Preferred => {
                output.decline = Some(Decline {
                    backend,
                    outcome: Outcome::CpuFallback,
                    blockers: [or_cpu(why)],
                    stage,
                });
                ControlFlow::Continue(())
            }
        }
    }
}

/// Where a check runs first
enum Route {
    Cpu(Cpu),
    Device { cuda: Cuda, choice: Choice },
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
                choice: Choice::Preferred,
            },
            Selection::Gpu { cuda } => Self::Device {
                cuda,
                choice: Choice::Required,
            },
        }
    }
}

/// The compiler and device a GPU run uses
pub(super) fn target(cuda: Cuda) -> Backend {
    match (platform(cuda), cuda.compiler) {
        (Platform::Metal, _) => Backend::Metal,
        (Platform::Cuda, Some(CudaBackend::Nvrtc)) => Backend::Cuda(CudaCompiler::Nvrtc),
        (Platform::Cuda, Some(CudaBackend::Ptx) | None) => Backend::Cuda(CudaCompiler::DirectPtx),
    }
}

fn cpu_only(option: CpuOnly) -> Blocker {
    match option {
        CpuOnly::Spill => super::gpu_report::flag(
            option,
            "drop --gpu, or add --compact to spill the GPU search's visited set",
        ),
        CpuOnly::Continue
        | CpuOnly::Graph(_)
        | CpuOnly::Dfid
        | CpuOnly::AutoRam
        | CpuOnly::Fp128 => {
            let flag = option.flag();
            cpu_blocker(Kind::Mode, format!("{flag} requires a CPU search"))
                .about(SubjectKind::Flag, flag)
        }
    }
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
    let (cuda, choice) = match Route::of(selection) {
        Route::Cpu(cpu) => return on_cpu(ready, cpu, output),
        Route::Device { cuda, choice } => (cuda, choice),
    };
    let backend = platform(cuda);
    let unanswered = |refusal: Refusal, ready, output: &mut report::Output| match refusal
        .settle(choice, backend, output)
    {
        ControlFlow::Break(stop) => stop,
        ControlFlow::Continue(()) => on_cpu(ready, Cpu::Auto, output),
    };
    if let Some(why) = cpu_option.map(cpu_only).or_else(|| behavior_files(&ready)) {
        return unanswered(Refusal::Declined(why), ready, output);
    }
    if let Some(why) = walk_runtime(&ready) {
        return unanswered(Refusal::Uncompiled(why), ready, output);
    }
    let snapshot = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = unsupported(e);
            return unanswered(Refusal::Uncompiled(why), ready, output);
        }
    };
    let input = match snapshot.compiler_input(CompileRequest::verdict(CompileTarget::Gpu)) {
        Ok(i) => i,
        Err(e) => return unanswered(Refusal::Uncompiled(unsupported(e)), ready, output),
    };
    if let Some(why) = walk_view(&input).or_else(|| walk_liveness(&input)) {
        return unanswered(Refusal::Uncompiled(why), ready, output);
    }
    let walked = compiled(&input, opts, output).and_then(|package| {
        let walked = walks(&ready, cuda, &input, &package, cache, output)?;
        Ok((package, walked))
    });
    let (package, walked) = match walked {
        Ok(walked) => walked,
        Err(refusal) => return unanswered(refusal, ready, output),
    };
    let may = match choice {
        Choice::Preferred => Some(MayInterpret::walks()),
        Choice::Required => None,
    };
    if let Some((_, why)) = super::before_decode(&ready, &package, may) {
        output.start(Path::Fallback(why));
        return ready.walk().map(report::Completion::finished);
    }
    ready
        .accept_walk(&walked.bound, &package, walked.init_generated, walked.claim)
        .map(report::Completion::finished)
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
    cuda: Cuda,
    input: &'s CompilerInput<'s>,
    package: &CompiledPackage,
    cache: Option<&crate::cache::Store>,
    output: &mut report::Output,
) -> Result<Walked<'run, 's>, Refusal> {
    let model = package
        .lir()
        .ok_or_else(|| Refusal::Damaged(Mismatch::Package.to_string()))?;
    let init_generated = model.meta.init_generated;
    let bound = bind(ready, input)?;
    let request = ready.walk_request(&bound, package).map_err(damaged)?;
    // walk admission reads no device, so its refusal names the walk rather than a missing GPU
    if !model.meta.walkable_init() {
        return Err(Refusal::Uncompiled(unsupported(WalkDecline::Initial)));
    }
    let claim = on_device(
        cuda,
        package,
        request,
        ConstraintNames::default(),
        &SearchOptions::default(),
        cache,
        |_| {},
        output,
    )?;
    Ok(Walked {
        bound,
        init_generated,
        claim,
    })
}

fn bind<'run, 's>(
    ready: &ReadyRun<'run, LiveEffects>,
    input: &'s CompilerInput<'s>,
) -> Result<BoundInput<'run, 's>, Refusal> {
    ready
        .bind_input(input)
        .ok_or_else(|| Refusal::Damaged("compiler input belongs to another run".into()))
}

/// A request or claim this run could not bind
fn damaged(stop: Stop) -> Refusal {
    Refusal::Damaged(stop.message().into_owned())
}

/// Runs `request` on the device `cuda` picks, a search of it under `options`, and gives the
/// claim of an answer, naming the device in the report; `starts` runs once the device is found,
/// right before its search
fn on_device(
    cuda: Cuda,
    package: &CompiledPackage,
    request: Request,
    constraints: ConstraintNames,
    options: &SearchOptions,
    cache: Option<&crate::cache::Store>,
    starts: impl FnOnce(&mut report::Output),
    output: &mut report::Output,
) -> Result<ExitClaim, Refusal> {
    probe_device(cuda).map_err(Refusal::Declined)?;
    starts(output);
    let started = Instant::now();
    let live = request.liveness;
    let run = |target| {
        let session = match target {
            Backend::Cuda(compiler) => cache.and_then(|store| store.cuda_session(compiler)),
            Backend::Metal => None,
        };
        let toolchain = Toolchain {
            nvrtc: &|device| nvrtc::find(&nvrtc_installs(cache)?, device, cuda.install),
            cache: session,
        };
        run_package(
            (target, cuda.device.unwrap_or(0).into()),
            package,
            request.clone(),
            constraints.clone(),
            options,
            toolchain,
        )
    };
    let backend = target(cuda);
    let (backend, ran, instead_of_ptx) = match run(backend) {
        Err(DeviceStop::Load(why)) => match NvrtcRemedy::of(cuda, backend, live) {
            NvrtcRemedy::Compiles => {
                let backend = Backend::Cuda(CudaCompiler::Nvrtc);
                let ran = run(backend).map_err(|stop| refused_by_both(&why, stop));
                (backend, ran, Some(why))
            }
            NvrtcRemedy::TurnedOff => {
                let hint = "unset WARPSPEC_CUDA_BACKEND (or set it to nvrtc) so the check can \
                            compile with NVRTC";
                let why = Blocker::new(Kind::KernelCompile, why, hint)
                    .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND");
                return Err(Refusal::Declined(why));
            }
            NvrtcRemedy::None => (backend, Err(DeviceStop::Load(why)), None),
        },
        ran => (backend, ran, None),
    };
    let mut exit = ran.map_err(|stop| match stop {
        DeviceStop::Memory(why) => Refusal::Declined(options.unallocated(why)),
        stop => classify_device_stop(stop),
    })?;
    if let SearchExit::Stopped(stop) = exit.claim().outcome() {
        return Err(classify_claim_stop(&stop.reason, options));
    }
    let Some(name) = exit.device.take() else {
        return Err(Refusal::Damaged(
            "GPU search returned a claim without a device name".into(),
        ));
    };
    let search = exit.search.take();
    output.ran(
        Path::Device(DeviceRun {
            backend,
            name,
            search,
            instead_of_ptx,
        }),
        started,
    );
    Ok(exit.into_claim())
}

/// The cache's NVRTC installs, which `--no-cache` does not turn off
fn nvrtc_installs(cache: Option<&crate::cache::Store>) -> Result<Installs, Box<Blocker>> {
    match cache {
        Some(store) => Ok(store.nvrtc_installs()),
        None => crate::cache::root(None)
            .map(Installs::under)
            .map_err(|e| Box::new(cpu_blocker(Kind::Device, e))),
    }
}

/// What NVRTC could do about kernels `backend` did not load
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NvrtcRemedy {
    /// It compiles the model instead
    Compiles,
    /// It would if `WARPSPEC_CUDA_BACKEND` did not name direct PTX
    TurnedOff,
    /// Nothing: it or Metal failed already, or the model needs the liveness pass, which has
    /// direct PTX's kernels alone
    None,
}

impl NvrtcRemedy {
    fn of(cuda: Cuda, backend: Backend, live: bool) -> Self {
        match (backend, cuda.compiler) {
            (Backend::Metal | Backend::Cuda(CudaCompiler::Nvrtc), _) => Self::None,
            (Backend::Cuda(CudaCompiler::DirectPtx), _) if live => Self::None,
            (Backend::Cuda(CudaCompiler::DirectPtx), None) => Self::Compiles,
            (Backend::Cuda(CudaCompiler::DirectPtx), Some(_)) => Self::TurnedOff,
        }
    }
}

/// `stop`, which ended the NVRTC run a model took for want of direct PTX kernels, with why it
/// had none
fn refused_by_both(ptx: &str, stop: DeviceStop) -> DeviceStop {
    let both = |why: &dyn std::fmt::Display| {
        format!(
            "the direct PTX backend cannot run this model ({ptx}), and neither can NVRTC: {why}"
        )
    };
    match stop {
        DeviceStop::Load(why) => DeviceStop::Load(both(&why)),
        DeviceStop::Nvrtc(mut blocker) => {
            blocker.reason = both(&blocker.reason);
            DeviceStop::Nvrtc(blocker)
        }
        DeviceStop::Lowering(mut blocker) => {
            blocker.reason = both(&blocker.reason);
            DeviceStop::Lowering(blocker)
        }
        // these end a run NVRTC's kernels started, or one no compiler could have started
        stop @ (DeviceStop::Options(_)
        | DeviceStop::Device(_)
        | DeviceStop::Memory(_)
        | DeviceStop::Driver(_)
        | DeviceStop::Metadata(_)
        | DeviceStop::Request(_)
        | DeviceStop::InitView
        | DeviceStop::Evidence(_)
        | DeviceStop::Walk(_)
        | DeviceStop::Liveness(_)
        | DeviceStop::Claim(_)) => stop,
    }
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

fn uncompiled(error: LowerError) -> Refusal {
    match super::lower_decline(error) {
        Ok(reason) => Refusal::Uncompiled(compile_error(reason)),
        Err(stop) => damaged(stop),
    }
}

fn compiled(
    input: &CompilerInput<'_>,
    opts: CompileOptions,
    output: &mut report::Output,
) -> Result<CompiledPackage, Refusal> {
    let generating = Instant::now();
    let package = pipeline::compile(input, opts).map_err(uncompiled)?;
    output.generated(&package, generating.elapsed());
    Ok(package)
}

/// [`compiled`] beside tier 0's probe, which may settle the check first or outlast the time
/// compilation has
fn compiled_beside(
    input: &CompilerInput<'_>,
    opts: CompileOptions,
    tier0: &mut tier0::Race,
    output: &mut report::Output,
) -> Result<CompiledPackage, Unclaimed> {
    let generating = Instant::now();
    let watch = tier0::CompileWatch::new(tier0, output);
    let compiled = pipeline::compile_under(input, opts, &watch);
    if let Some(settled) = watch.into_settled() {
        return Err(Unclaimed::Settled(Box::new(settled)));
    }
    let package = compiled.map_err(|error| match error {
        ControlledError::Halted(Halt::Answered) => Unclaimed::Refused(Refusal::Damaged(
            "compilation halted as answered without a tier-0 answer".into(),
        )),
        ControlledError::Halted(Halt::Deadline) => Unclaimed::Deadline,
        ControlledError::Lower(error) => Unclaimed::Refused(uncompiled(error)),
    })?;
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
    if !store.has_code_dir() {
        return false;
    }
    let Ok(snap) = ready.snapshot() else {
        return false;
    };
    let Ok(input) = snap.compiler_input(CPU_REQUEST) else {
        return false;
    };
    let key = Engine::Jit.input_key(engines.cache, ready, &input, opts);
    let warm = key.as_ref().is_some_and(|k| k.has_cached_image(opts));
    engines.cpu_key = CacheKey::Computed(key);
    warm
}

/// Why a breadth-first check has no claim from the GPU
enum Unclaimed {
    Refused(Refusal),
    /// Tier 0's probe decided the check first
    Settled(Box<tier0::Settled>),
    /// Compilation ran out of time beside tier 0's probe, which only a preferred GPU races
    Deadline,
    /// The search ended, but the interpreter must search again before its claim is bound
    Rerun(MayInterpret, Fallback),
}

impl From<Refusal> for Unclaimed {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

pub(super) fn dispatch(
    ready: ReadyRun<'_, LiveEffects>,
    selection: Selection,
    plan: &DispatchPlan<'_>,
    opts: CompileOptions,
    mut engines: super::Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let (cuda, choice) = match Route::of(selection) {
        Route::Cpu(cpu) => return execute(ready, cpu, plan, opts, engines, output),
        Route::Device { cuda, choice } => (cuda, choice),
    };
    let backend = platform(cuda);
    match claim(&ready, cuda, choice, opts, plan, &mut engines, output) {
        Ok(claim) => {
            let (run, verified) = ready.accept_claim(claim)?;
            Ok(report::Completion::finished(run.finish(verified)?))
        }
        Err(Unclaimed::Settled(settled)) => *settled,
        Err(Unclaimed::Deadline) => deadline_from_gpu(ready, backend, plan, opts, engines, output),
        Err(Unclaimed::Rerun(may, why)) => interpret(ready, may, Some(why), output),
        Err(Unclaimed::Refused(refusal)) => match refusal.settle(choice, backend, output) {
            ControlFlow::Break(stop) => stop,
            ControlFlow::Continue(()) => execute(ready, Cpu::Auto, plan, opts, engines, output),
        },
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

/// The name of the device a check would run on, or why this machine has none
pub(super) fn probe_device(cuda: Cuda) -> Result<String, Blocker> {
    if let Some(b) = no_gpu_env() {
        return Err(b);
    }
    let device = cuda.device.unwrap_or(0);
    match platform(cuda) {
        Platform::Metal if device != 0 => Err(Blocker::new(
            Kind::Device,
            format!("--gpu-device {device}: Metal checks on the system's GPU, device 0"),
            "drop --gpu-device, which picks among NVIDIA GPUs",
        )
        .about(SubjectKind::Flag, GPU_DEVICE)),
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
            let devices = Driver::load()
                .and_then(|driver| driver.devices())
                .map_err(|e| unlisted(&e))?;
            pick_device(devices.into_iter().map(|d| d.name), device)
        }
    }
}

const GPU_DEVICE: &str = "--gpu-device";

/// Why the CUDA driver lists no GPU
fn unlisted(error: &DriverError) -> Blocker {
    match error {
        error if error.is_no_device() => none_visible(),
        DriverError::Call { .. } => Blocker::new(
            Kind::Device,
            format!("the CUDA driver cannot list the GPUs: {error}"),
            "check the NVIDIA driver: `nvidia-smi` should list the GPU, and its library should \
             match the loaded kernel module",
        ),
        DriverError::Missing(_)
        | DriverError::Symbol { .. }
        | DriverError::NoDevice { .. }
        | DriverError::Invalid { .. } => cpu_blocker(Kind::Device, error),
    }
}

fn none_visible() -> Blocker {
    Blocker::new(
        Kind::Device,
        "no NVIDIA GPU found (the CUDA driver sees none)",
        "check that CUDA_VISIBLE_DEVICES leaves a GPU visible and `nvidia-smi` lists it",
    )
    .about(SubjectKind::Env, "CUDA_VISIBLE_DEVICES")
}

/// Device `device` of `names`, the GPUs the CUDA driver lists
fn pick_device(
    names: impl ExactSizeIterator<Item = String>,
    device: u16,
) -> Result<String, Blocker> {
    let count = names.len();
    if count == 0 {
        return Err(none_visible());
    }
    names.skip(device.into()).next().ok_or_else(|| {
        let gpus = if count == 1 { "GPU" } else { "GPUs" };
        Blocker::new(
            Kind::Device,
            format!("{GPU_DEVICE} {device}: the CUDA driver sees {count} {gpus}, numbered from 0"),
            "pass a --gpu-device below the number of GPUs, which CUDA_VISIBLE_DEVICES narrows and \
             renumbers; `nvidia-smi -L` lists them",
        )
        .about(SubjectKind::Flag, GPU_DEVICE)
    })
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

/// The claim of `ready`'s search on the GPU `cuda` picks.
///
/// Pre-execution, capacity and known evidence-format refusals may retry on the CPU, since a GPU
/// model has no effects. Driver faults, metadata corruption and contradictory evidence are
/// [`Refusal::Damaged`]
fn claim<'a>(
    ready: &ReadyRun<'a, LiveEffects>,
    cuda: Cuda,
    choice: Choice,
    opts: CompileOptions,
    plan: &DispatchPlan<'_>,
    engines: &mut super::Engines<'_>,
    output: &mut report::Output,
) -> Result<BoundClaim<'a>, Unclaimed> {
    // the cheap blockers come before any probing of hardware or compilation
    if let Some(option) = plan.options.cpu_only.first().copied() {
        return Err(Refusal::Declined(cpu_only(option)).into());
    }
    if plan.options.spills_graph(ready.has_liveness()) {
        return Err(Refusal::Declined(live_spill()).into());
    }
    let registers = ready
        .prove_unused()
        .ok_or_else(|| Refusal::Uncompiled(finalizer_registers()))?;
    let seen = ready
        .prove_unused()
        .ok_or_else(|| Refusal::Uncompiled(finalizer_seen_states()))?;
    match choice {
        Choice::Required => {}
        Choice::Preferred => {
            if let Some(why) = no_gpu_env() {
                return Err(Refusal::Declined(why).into());
            }
            // a validated warm CPU .wscode image gives up the tier-0 probe before GPU or CPU
            // compilation starts so it never races tier 0 or hits WARPSPEC_COMPILE_MAX_MS
            if engines.tier0.is_running() && check_warm_cpu_image(ready, opts, engines) {
                engines.tier0.give_up_for_warm_cache();
            }
            if let Some(settled) = engines.tier0.look(output) {
                return Err(Unclaimed::Settled(Box::new(settled)));
            }
            probe_device(cuda).map_err(Refusal::Declined)?;
        }
    }
    let snapshot = ready
        .snapshot()
        .map_err(|e| Refusal::Uncompiled(unsupported(e)))?
        .clone();
    let input = snapshot
        .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
        .map_err(|e| Refusal::Uncompiled(unsupported(e)))?;
    let constraints = constraint_names(input.constraint_names()).map_err(Refusal::Uncompiled)?;
    let package = match choice {
        Choice::Preferred => compiled_beside(&input, opts, engines.tier0, output)?,
        Choice::Required => compiled(&input, opts, output)?,
    };
    let lir = package
        .lir()
        .ok_or_else(|| Refusal::Damaged(Mismatch::Package.to_string()))?;
    // initial VIEW evaluation errors have no fault record the GPU can report
    if lir.meta.view_init_error() {
        return Err(Refusal::Uncompiled(unsupported(DeviceStop::InitView)).into());
    }
    let bound = bind(ready, &input)?;
    let request = ready.packed_request(&bound, &package).map_err(damaged)?;
    if let Some(settled) = engines.tier0.look(output) {
        return Err(Unclaimed::Settled(Box::new(settled)));
    }
    // GPU kernel build and search take the check from here, so tier 0's probe stops beside it
    let starts = |output: &mut report::Output| engines.tier0.promote(output);
    let claim = on_device(
        cuda,
        &package,
        request,
        constraints,
        &plan.options.gpu,
        engines.cache,
        starts,
        output,
    )?;
    let may = match choice {
        Choice::Preferred => plan.interpreter().ok(),
        Choice::Required => None,
    };
    if let Some((may, why)) = super::before_decode(ready, &package, may) {
        return Err(Unclaimed::Rerun(may, why));
    }
    let claim = ready
        .bind_packed_claim(
            &bound,
            &package,
            claim,
            CompiledRegisters::Unused(registers),
            CompiledSeenStates::Unused(seen),
        )
        .map_err(damaged)?;
    Ok(claim)
}

fn classify_claim_stop(reason: &ClaimStop, options: &SearchOptions) -> Refusal {
    match reason {
        ClaimStop::Capacity { limit } => Refusal::Declined(options.full(*limit)),
        ClaimStop::Fork { .. } => Refusal::Declined(cpu_blocker(
            Kind::UnsupportedConstruct,
            "GPU successor multiplicity overflow",
        )),
        ClaimStop::Encoding { site, reason, .. } => Refusal::Declined(cpu_blocker(
            Kind::UnsupportedConstruct,
            match reason {
                Some(trap) => format!("GPU encoding overflow ({trap}) at site {site}"),
                None => format!("GPU encoding overflow at site {site}"),
            },
        )),
        ClaimStop::Refusal { reason, .. } | ClaimStop::Unsettled { reason, .. } => {
            Refusal::Declined(cpu_blocker(Kind::UnsupportedConstruct, reason.as_str()))
        }
        ClaimStop::Internal { message } => {
            Refusal::Damaged(format!("GPU search failed: {}", message.as_str()))
        }
    }
}

fn classify_device_stop(error: DeviceStop) -> Refusal {
    match error.decline_blocker() {
        Some(b) => Refusal::Declined(b),
        None => Refusal::Damaged(error.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::device::{Evidence, Metadata, Mismatch, WalkMismatch};
    use crate::dispatch::Plan;
    use std::num::NonZeroU64;
    use warpspec_abi::SiteRef;
    use warpspec_abi::stop::CapacityKind;
    use warpspec_abi::wire::claim::ClaimError;
    use warpspec_gpu::Inconsistency;
    use warpspec_gpu::trace::OrderedRecordError;

    #[test]
    fn the_gpu_device_numbers_the_gpus_the_driver_lists() {
        let gpus = ["NVIDIA GeForce RTX 5090", "NVIDIA A100-SXM4-80GB"];
        let pick = |count: usize, device| {
            pick_device(gpus[..count].iter().map(ToString::to_string), device)
        };
        assert_eq!(pick(2, 0).as_deref(), Ok(gpus[0]));
        assert_eq!(pick(2, 1).as_deref(), Ok(gpus[1]));
        for (count, device, seen) in [(2, 2, "sees 2 GPUs,"), (1, 3, "sees 1 GPU,")] {
            let past = pick(count, device).unwrap_err();
            assert_eq!(past.kind, Kind::Device);
            assert!(
                past.reason.contains(&format!("--gpu-device {device}")),
                "{past}"
            );
            assert!(past.reason.contains(seen), "{past}");
            assert!(past.hint.contains("CUDA_VISIBLE_DEVICES"), "{past}");
            assert_eq!(past.subject.unwrap().name, "--gpu-device");
        }
        assert_eq!(
            pick(0, 0).unwrap_err().subject.unwrap().name,
            "CUDA_VISIBLE_DEVICES"
        );
    }

    /// Only a search the default backend's direct PTX cannot build turns to NVRTC by itself
    #[test]
    fn only_the_default_cuda_backend_turns_to_nvrtc() {
        let ptx = Backend::Cuda(CudaCompiler::DirectPtx);
        let nvrtc = Backend::Cuda(CudaCompiler::Nvrtc);
        for (named, backend, live, remedy) in [
            (None, ptx, false, NvrtcRemedy::Compiles),
            (None, ptx, true, NvrtcRemedy::None),
            (Some(CudaBackend::Ptx), ptx, false, NvrtcRemedy::TurnedOff),
            (Some(CudaBackend::Ptx), ptx, true, NvrtcRemedy::None),
            (Some(CudaBackend::Nvrtc), nvrtc, false, NvrtcRemedy::None),
            (None, Backend::Metal, false, NvrtcRemedy::None),
        ] {
            let cuda = Cuda {
                compiler: named,
                ..Cuda::default()
            };
            assert_eq!(NvrtcRemedy::of(cuda, backend, live), remedy, "{named:?}");
        }
    }

    /// A model neither compiler takes is refused with both reasons, and with how to get the
    /// NVRTC it lacks
    #[test]
    fn a_model_neither_cuda_compiler_takes_names_both_reasons() {
        let missing = Blocker::new(Kind::Device, "no NVRTC", "pass --install-nvrtc")
            .about(SubjectKind::Flag, "--install-nvrtc");
        let stop = refused_by_both("too wide", DeviceStop::Nvrtc(Box::new(missing)));
        let Refusal::Declined(why) = classify_device_stop(stop) else {
            panic!("a missing NVRTC declines the check")
        };
        assert_eq!(why.kind, Kind::Device);
        assert_eq!(
            why.reason,
            "the direct PTX backend cannot run this model (too wide), and neither can NVRTC: \
             no NVRTC"
        );
        assert_eq!(why.hint, "pass --install-nvrtc");
        assert_eq!(why.subject.unwrap().name, "--install-nvrtc");

        let refused = refused_by_both("too wide", DeviceStop::Load("no 128 bits".into()));
        let Refusal::Declined(why) = classify_device_stop(refused) else {
            panic!("a refused model declines the check")
        };
        assert_eq!(why.kind, Kind::KernelCompile);
        assert!(why.reason.contains("too wide") && why.reason.ends_with("no 128 bits"));
    }

    /// A driver that sees no GPU is told apart from one that fails
    #[test]
    fn driver_failures_say_whether_any_gpu_is_visible() {
        let call = |code, name: &str| DriverError::Call {
            call: "cuInit",
            code,
            name: name.into(),
            text: "text".into(),
        };
        let none = unlisted(&call(100, "CUDA_ERROR_NO_DEVICE"));
        assert!(none.reason.contains("sees none"), "{none}");
        let broken = unlisted(&call(803, "CUDA_ERROR_SYSTEM_DRIVER_MISMATCH"));
        assert!(
            broken.reason.contains("CUDA_ERROR_SYSTEM_DRIVER_MISMATCH"),
            "{broken}"
        );
        assert!(broken.subject.is_none());
    }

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
                        effects: &effects,
                        tier0: &mut tier0::Race::without_probe(&effects),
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
                        let plan = plan.load(&ready).expect("options every engine has");
                        execute(ready, Cpu::Auto, &plan, req.compile, engines, &mut output)
                    });
                    let report::Completion::Answer(report::Answer::Finished(answer), _) = result?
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
                matches!(classify_device_stop(err), Refusal::Damaged(_)),
                "expected Damaged stop"
            );
        }
        let Refusal::Damaged(msg) = classify_claim_stop(
            &ClaimStop::Internal {
                message: "kernel fault".to_owned().try_into().unwrap(),
            },
            &SearchOptions::default(),
        ) else {
            panic!("expected Damaged stop");
        };
        assert_eq!(msg, "GPU search failed: kernel fault");
    }

    #[test]
    fn damaged_walks_stop_even_automatic_selection() {
        for choice in [Choice::Required, Choice::Preferred] {
            let settled = classify_device_stop(WalkMismatch::Replay.into()).settle(
                choice,
                Platform::Cuda,
                &mut report::Output::default(),
            );
            assert!(matches!(
                settled,
                ControlFlow::Break(Ok(report::Completion::RunnerFault(_)))
            ));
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
            let Refusal::Declined(b) = classify_device_stop(DeviceStop::Walk(why)) else {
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
            let Refusal::Declined(b) = classify_device_stop(DeviceStop::Evidence(evidence)) else {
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
            let Refusal::Declined(b) = classify_device_stop(err) else {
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
        let Refusal::Declined(cap) = classify_claim_stop(
            &ClaimStop::Capacity {
                limit: CapacityKind::TableFull,
            },
            &SearchOptions::default(),
        ) else {
            panic!("expected Declined for Capacity");
        };
        assert_eq!(cap.kind, Kind::Capacity);
        assert_eq!(
            cap.reason,
            "GPU search reached its table_full capacity limit"
        );
        let Refusal::Declined(enc) = classify_claim_stop(
            &ClaimStop::Encoding {
                stage: None,
                site: NonZeroU64::new(7).unwrap(),
                reason: None,
            },
            &SearchOptions::default(),
        ) else {
            panic!("expected Declined for Encoding");
        };
        assert_eq!(enc.kind, Kind::UnsupportedConstruct);
        assert_eq!(enc.reason, "GPU encoding overflow at site 7");
        let Refusal::Declined(enc_trap) = classify_claim_stop(
            &ClaimStop::Encoding {
                stage: None,
                site: NonZeroU64::new(9).unwrap(),
                reason: Some(warpspec_abi::TrapReason::Capacity),
            },
            &SearchOptions::default(),
        ) else {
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
        for choice in [Choice::Required, Choice::Preferred] {
            let mut output = report::Output::default();
            let settled = classify_device_stop(DeviceStop::Evidence(Evidence::OrderedRecord(
                OrderedRecordError::Length,
            )))
            .settle(choice, Platform::Cuda, &mut output);
            assert!(output.decline.is_none());
            assert!(matches!(
                settled,
                ControlFlow::Break(Ok(report::Completion::RunnerFault(_)))
            ));
        }
    }

    #[test]
    fn pruned_init_retries_on_cpu_only_in_automatic_mode() {
        use std::path::Path;
        use warpspec_interp::{RunConfig, StartupOutcome, Verdict, startup};

        let spec = Path::new("specs/regress/SpillAllPruned.tla");
        for backend in [Platform::Cuda, Platform::Metal] {
            for choice in [Choice::Required, Choice::Preferred] {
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
                        let options = Plan::default();
                        let plan = options.load(&ready).expect("options every engine has");
                        let mut race = crate::dispatch::tier0::Race::without_probe(&effects);
                        let engines = crate::dispatch::Engines {
                            cache: None,
                            effects: &effects,
                            tier0: &mut race,
                            cpu_key: crate::dispatch::CacheKey::Uncomputed,
                        };
                        let refusal = classify_device_stop(DeviceStop::Evidence(
                            Evidence::OrderedRecord(OrderedRecordError::PrunedInit),
                        ));
                        match refusal.settle(choice, backend, &mut output) {
                            ControlFlow::Break(stop) => stop,
                            ControlFlow::Continue(()) => execute(
                                ready,
                                Cpu::Auto,
                                &plan,
                                CompileOptions::default(),
                                engines,
                                &mut output,
                            ),
                        }
                    },
                );
                let decline = output.decline.as_ref().unwrap();
                assert_eq!(decline.backend, backend);
                assert_eq!(decline.stop_tag().kind(), StopKind::Runner);
                if choice == Choice::Required {
                    assert!(decline.is_refused());
                    assert!(matches!(result, Err(Stop::Unsupported(_))));
                    assert_eq!(decline.stop_tag().kind().exit_code(), 1);
                } else {
                    assert!(decline.is_fallback());
                    let Ok(report::Completion::Answer(report::Answer::Finished(done), _)) = result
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
