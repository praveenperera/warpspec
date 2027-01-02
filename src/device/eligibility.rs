//! Choose a device before search and keep its refusal separate from CPU selection
use super::{
<<<<<<< HEAD
    CPU_REQUEST, CacheKey, CpuOnly, DeviceRun, DeviceWork, DispatchPlan, Engine, Fallback,
    MayInterpret, Path, Plan, deadline_from_gpu, execute, interpret,
    places::{Places, placed},
    tier0,
||||||| 3e86a7b80
    CPU_REQUEST, CacheKey, CpuOnly, DispatchPlan, Engine, Fallback, MayInterpret, Path,
    deadline_from_gpu, execute, interpret, tier0,
=======
    CPU_REQUEST, CacheKey, CpuOnly, DispatchPlan, Fallback, MayInterpret, Path, deadline_from_gpu,
    execute, interpret, tier0,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};
use crate::{
    cache::{self, CodeUse, KernelSession, Store, key::Key},
    device::{
        Arch, Backend, BuildFor, Built, ConstraintNames, CudaCompiler, DeviceStop, Holds, Mismatch,
        SKIP_LIVENESS, SearchOptions, Sighting, Unsettled, WalkDecline, build_package, cpu_blocker,
        metal::Kept, run_package, toolchain::Toolchain,
    },
    nvrtc,
    report::{self, Hint},
    request::{self, Backend as Selection, Cpu, Cuda, CudaBackend},
};
use serde::Serialize;
use std::{ops::ControlFlow, path::Path as FsPath, sync::Arc, time::Instant};
use warpspec_abi::stop::StopKind;
use warpspec_abi::wire::claim::{ExitClaim, Request, SearchExit, Stop as ClaimStop};
use warpspec_abi::wire::{NonEmpty, StopDisposition, StopTag};
use warpspec_cuda::driver::{DeviceInfo, Driver, DriverError};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason,
    RuntimeUse,
    control::{ControlledError, Halt},
    lower::LowerError,
    survey::{JavaOverride, OverrideEffect},
};
use warpspec_interp::{
    self as interp, BoundClaim, BoundInput, CompiledRegisters, CompiledSeenStates, CompilerInput,
    LiveEffects, ReadyRun, Registers, SeenStates, StartupSnapshot, Stop, UnusedProof,
};
use warpspec_lir::{
    Blocker, VerifiedModule,
    gpu::{Kind, SubjectKind},
    meta::ViewMode,
};

#[derive(Serialize, clap::ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Platform {
    Cuda,
    Metal,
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
    /// The GPU searched and met a failure, which the CPU names in TLC's order
    CpuSettled,
}

/// How far a check got on the GPU before what kept it off
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    /// The model itself has no GPU search, whatever the machine or the options
    Compile,
    /// An option, the device or the search refused it
    Run,
}

/// What keeps a check off the GPU, the blocker to act on first
struct Blockers {
    /// Boxed, so a `Result` that carries the reasons stays small
    lead: Box<Blocker>,
    others: Vec<Blocker>,
}

impl Serialize for Blockers {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.all())
    }
}

impl Blockers {
    fn of(all: impl IntoIterator<Item = Blocker>) -> Option<Self> {
        let mut all = all.into_iter();
        Some(Self {
            lead: Box::new(all.next()?),
            others: all.collect(),
        })
    }

    fn all(&self) -> impl Iterator<Item = &Blocker> {
        std::iter::once(&*self.lead).chain(&self.others)
    }

    fn reasons(&self) -> String {
        let reasons: Vec<String> = self.all().map(placed).collect();
        reasons.join("; ")
    }

    /// Nothing in the spec or the flags lets a blocker without a hint run on the GPU, so the CPU
    /// is the way to run the check
    fn or_cpu(self) -> Self {
        Self {
            lead: Box::new(or_cpu(*self.lead)),
            others: self.others.into_iter().map(or_cpu).collect(),
        }
    }
}

impl From<Blocker> for Blockers {
    fn from(lead: Blocker) -> Self {
        Self {
            lead: Box::new(lead),
            others: Vec::new(),
        }
    }
}

impl From<[Blocker; 2]> for Blockers {
    fn from([lead, also]: [Blocker; 2]) -> Self {
        Self {
            lead: Box::new(lead),
            others: vec![also],
        }
    }
}

#[derive(Serialize)]
pub(crate) struct Decline {
    backend: Platform,
    outcome: Outcome,
    blockers: Blockers,
    #[serde(skip)]
    stage: Stage,
}

impl Decline {
    pub(crate) fn is_refused(&self) -> bool {
        self.outcome == Outcome::Refused
    }

    /// Whether the CPU took the check over
    pub(crate) fn went_to_cpu(&self) -> bool {
        match self.outcome {
            Outcome::CpuFallback | Outcome::CpuSettled => true,
            Outcome::Refused => false,
        }
    }

    /// How a report names this refusal, which leaves a check no answer
    pub(crate) fn stop_tag(&self) -> StopTag {
        match (&self.blockers.lead.kind, self.stage) {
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
        let hint = self.blockers.lead.hint.as_str();
        (!hint.is_empty()).then_some(hint)
    }

    pub(crate) fn note(&self) -> String {
        let (gpu, why) = (self.backend.label(), self.blockers.reasons());
        match self.outcome {
            Outcome::Refused | Outcome::CpuFallback => {
                format!("note: {gpu} GPU ineligible ({why}); falling back to CPU")
            }
            Outcome::CpuSettled => format!(
                "note: the {gpu} GPU search met a failure it cannot settle ({why}); the CPU settles it"
            ),
        }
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
    refuse(platform(cuda), why.into(), Stage::Run, output)
}

pub(super) fn mode_without_cpu(cuda: Cuda, why: &str, output: &mut report::Output) -> Stop {
    refuse(
        platform(cuda),
        Blocker::new(Kind::Mode, why.to_owned(), "").into(),
        Stage::Run,
        output,
    )
}

fn refuse(
    backend: Platform,
    blockers: Blockers,
    stage: Stage,
    output: &mut report::Output,
) -> Stop {
    let stop = Stop::Unsupported(blockers.reasons());
    output.decline = Some(Decline {
        backend,
        outcome: Outcome::Refused,
        blockers,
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
    /// The device met a failure that only a CPU search names as TLC would
    Unsettled(Unsettled),
    /// Neither CUDA compiler makes kernels for the model
    Unbuilt(Box<[Blocker; 2]>),
    /// The model has no GPU search, found before a device ran any of its code
    Uncompiled(Blockers),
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
    ) -> ControlFlow<Result<report::Completion, Stop>, OnCpu> {
        let (blockers, stage) = match self {
            Self::Damaged(message) => {
                return ControlFlow::Break(Ok(report::Completion::RunnerFault(message)));
            }
            // the GPU did search, so even `--gpu` has an answer to give
            Self::Unsettled(Unsettled { sighting, why }) => {
                output.decline = Some(Decline {
                    backend,
                    outcome: Outcome::CpuSettled,
                    blockers: Blockers::from(*why).or_cpu(),
                    stage: Stage::Run,
                });
                return ControlFlow::Continue(match sighting {
                    Sighting::Certain => OnCpu::MustFail(backend),
                    Sighting::Possible => OnCpu::Decides,
                });
            }
            Self::Declined(why) => (Blockers::from(why), Stage::Run),
            Self::Unbuilt(why) => (Blockers::from(*why), Stage::Run),
            Self::Uncompiled(why) => (why, Stage::Compile),
        };
        let blockers = blockers.or_cpu();
        match choice {
            Choice::Required => ControlFlow::Break(Err(refuse(backend, blockers, stage, output))),
            Choice::Preferred => {
                output.decline = Some(Decline {
                    backend,
                    outcome: Outcome::CpuFallback,
                    blockers,
                    stage,
                });
                ControlFlow::Continue(OnCpu::Decides)
            }
        }
    }
}

/// What the CPU's turn settles
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OnCpu {
    /// Its answer is the check's
    Decides,
    /// The GPU it took over from met a failure of the model, so an answer without one is a
    /// contradiction
    MustFail(Platform),
}

impl OnCpu {
    fn judge(self, done: report::Completion) -> report::Completion {
        match self {
            Self::MustFail(gpu) if done.passed() => report::Completion::RunnerFault(format!(
                "the {} GPU search met a failure and the CPU search passed",
                gpu.label()
            )),
            Self::MustFail(_) | Self::Decides => done,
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
                cpu: cpu @ (Cpu::Interp | Cpu::Jit),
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

/// The CPU engine `selection` names, which tries no GPU
pub(super) fn cpu_alone(selection: Selection) -> Option<Cpu> {
    match Route::of(selection) {
        Route::Cpu(cpu) => Some(cpu),
        Route::Device { .. } => None,
    }
}

/// The compiler and device a GPU run uses
pub(super) fn target(cuda: Cuda) -> Backend {
    target_on(platform(cuda), cuda)
}

/// The compiler a run on `platform` uses, whether or not this system has that GPU
pub(super) fn target_on(platform: Platform, cuda: Cuda) -> Backend {
    match (platform, cuda.compiler) {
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
    model: &Modeled<'_>,
    cache: Option<&Store>,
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
        ControlFlow::Continue(cpu) => on_cpu(ready, Cpu::Auto, output).map(|done| cpu.judge(done)),
    };
    let snapshot = match walk_snapshot(&ready, cpu_option) {
        Ok(snapshot) => snapshot,
        Err(refusal) => return unanswered(refusal, ready, output),
    };
    let input = match walk_input(&ready, &snapshot, model, backend) {
        Ok(input) => input,
        Err(refusal) => return unanswered(refusal, ready, output),
    };
    let walked = compiled(&ready, &input, model, backend, output).and_then(|package| {
        let walked = walks(&ready, cuda, &input, &package, model, cache, output)?;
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
<<<<<<< HEAD
        .accept_walk(&walked.bound, &package, walked.init, walked.claim)
||||||| 3e86a7b80
        .accept_walk(&walked.bound, &package, walked.init_generated, walked.claim)
=======
        .accept_walk(
            &walked.bound,
            &package,
            walked.init,
            walked.claim,
            None,
            &[],
        )
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        .map(report::Completion::finished)
}

/// What startup left for walks a GPU takes, before anything compiles
fn walk_snapshot(
    ready: &ReadyRun<'_, LiveEffects>,
    cpu_option: Option<CpuOnly>,
) -> Result<Arc<StartupSnapshot>, Refusal> {
    if let Some(why) = cpu_option.map(cpu_only).or_else(|| behavior_files(ready)) {
        return Err(Refusal::Declined(why));
    }
    snapshot(ready).map_err(|refusal| needs_runtime(ready).unwrap_or(refusal))
}

fn walk_input<'s>(
    ready: &ReadyRun<'_, LiveEffects>,
    snapshot: &'s StartupSnapshot,
    model: &Modeled<'_>,
    platform: Platform,
) -> Result<CompilerInput<'s>, Refusal> {
    let input = gpu_input(snapshot).map_err(|refusal| needs_runtime(ready).unwrap_or(refusal))?;
    if let Some(refusal) = needs_runtime(ready) {
        return Err(model
            .runtime_operators(ready, &input, platform)
            .map_or(refusal, Refusal::Uncompiled));
    }
    match walk_view(&input).or_else(|| walk_liveness(&input)) {
        Some(why) => Err(Refusal::Uncompiled(why.into())),
        None => Ok(input),
    }
}

fn needs_runtime(ready: &ReadyRun<'_, LiveEffects>) -> Option<Refusal> {
    walk_runtime(ready).map(|why| Refusal::Uncompiled(why.into()))
}

fn snapshot(ready: &ReadyRun<'_, LiveEffects>) -> Result<Arc<StartupSnapshot>, Refusal> {
    ready
        .snapshot()
        .cloned()
        .map_err(|e| Refusal::Uncompiled(unsupported(e).into()))
}

fn gpu_input(snapshot: &StartupSnapshot) -> Result<CompilerInput<'_>, Refusal> {
    snapshot
        .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
        .map_err(|e| Refusal::Uncompiled(unsupported(e).into()))
}

pub(super) fn behavior_files(ready: &ReadyRun<'_, LiveEffects>) -> Option<Blocker> {
    ready
        .writes_behavior_files()
        .then(|| cpu_blocker(Kind::Mode, "GPU walks do not emit behavior trace files"))
}

/// The interpreter owns initial and action PROPERTY checks, prints, draws and registers
pub(super) fn walk_runtime(ready: &ReadyRun<'_, LiveEffects>) -> Option<Blocker> {
    (ready.needs_tlc_runtime() || ready.refuses_draws() || ready.checks_properties()).then(|| {
        cpu_blocker(
            Kind::CpuOnlyBuiltin,
            "these walks require the interpreter for TLC runtime operations, properties or seeded draws",
        )
    })
}

/// A device's walks with the run they are bound to
struct Walked<'run, 's> {
    bound: BoundInput<'run, 's>,
    init: warpspec_interp::InitCount,
    claim: ExitClaim,
}

fn walks<'run, 's>(
    ready: &ReadyRun<'run, LiveEffects>,
    cuda: Cuda,
    input: &'s CompilerInput<'s>,
    package: &CompiledPackage,
    model: &Modeled<'_>,
    cache: Option<&Store>,
    output: &mut report::Output,
) -> Result<Walked<'run, 's>, Refusal> {
<<<<<<< HEAD
    let (bound, request) = walk_request(ready, input, package)?;
||||||| 3e86a7b80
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
=======
    let model = package
        .lir()
        .ok_or_else(|| Refusal::Damaged(Mismatch::Package.to_string()))?;
    let (generated, distinct) = model.meta.init_counts();
    let init = warpspec_interp::InitCount {
        generated,
        distinct,
    };
    let bound = bind(ready, input)?;
    let request = ready.walk_request(&bound, package).map_err(damaged)?;
    // walk admission reads no device, so its refusal names the walk rather than a missing GPU
    if !model.meta.walkable_init() {
        return Err(Refusal::Uncompiled(unsupported(WalkDecline::Initial)));
    }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    let claim = on_device(
        cuda,
        Asked {
            package,
            request,
            constraints: ConstraintNames::default(),
            options: &SearchOptions::default(),
        },
        (model, cache),
        |_| {},
        output,
    )?;
<<<<<<< HEAD
    let (generated, distinct) = lir(package)?.meta.init_counts();
    let init = warpspec_interp::InitCount {
        generated,
        distinct,
    };
    Ok(Walked { bound, init, claim })
}

/// The walks' request of `package`, which has an initial state a GPU can start from
fn walk_request<'run, 's>(
    ready: &ReadyRun<'run, LiveEffects>,
    input: &'s CompilerInput<'s>,
    package: &CompiledPackage,
) -> Result<(BoundInput<'run, 's>, Request), Refusal> {
    let bound = bind(ready, input)?;
    let request = ready.walk_request(&bound, package).map_err(damaged)?;
    // walk admission reads no device, so its refusal names the walk rather than a missing GPU
    if !lir(package)?.meta.walkable_init() {
        return Err(Refusal::Uncompiled(
            unsupported(WalkDecline::Initial).into(),
        ));
    }
    Ok((bound, request))
}

fn lir(package: &CompiledPackage) -> Result<&VerifiedModule, Refusal> {
    package
        .lir()
        .ok_or_else(|| Refusal::Damaged(Mismatch::Package.to_string()))
||||||| 3e86a7b80
    Ok(Walked {
        bound,
        init_generated,
        claim,
    })
=======
    Ok(Walked { bound, init, claim })
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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

/// A run a device is asked for, a search of it under `options`
struct Asked<'a> {
    package: &'a CompiledPackage,
    request: Request,
    constraints: ConstraintNames,
    options: &'a SearchOptions,
}

/// Runs what is asked on the device `cuda` picks and gives the claim of an answer, naming the
/// device in the report; `starts` runs once the device is found, right before its search
fn on_device(
    cuda: Cuda,
    Asked {
        package,
        request,
        constraints,
        options,
    }: Asked<'_>,
    caches: (&Modeled<'_>, Option<&Store>),
    starts: impl FnOnce(&mut report::Output),
    output: &mut report::Output,
) -> Result<ExitClaim, Refusal> {
    probe_device(platform(cuda), cuda.device).map_err(Refusal::Declined)?;
    starts(output);
    let started = Instant::now();
    let live = request.liveness;
    let holds = Holds::of(&request, lir(package)?.meta.view);
    let device = cuda.device.unwrap_or(0).into();
    let place = BuildFor::Device(device);
    let (kernels, ran) = with_kernels(cuda, place, live, caches, |target, toolchain| {
        run_package(
            (target, device),
            package,
            request.clone(),
            constraints.clone(),
            options,
            toolchain,
        )
    })?;
    let mut exit = ran.map_err(|stop| refused_run(stop, options, holds))?;
    if let SearchExit::Stopped(stop) = exit.claim().outcome() {
        return Err(classify_claim_stop(&stop.reason, options, holds));
    }
    let Some(name) = exit.device.take() else {
        return Err(Refusal::Damaged(
            "GPU search returned a claim without a device name".into(),
        ));
    };
    let search = exit.search.take();
    output.ran(
        Path::Device(DeviceRun {
            backend: kernels.backend,
            name,
            work: DeviceWork::Ran(search),
            instead_of_ptx: kernels.instead_of_ptx,
        }),
        started,
    );
    output.spent_building(exit.build());
    Ok(exit.into_claim())
}

/// Which kernels a device was given
struct Kernels {
    backend: Backend,
    /// Why NVRTC compiled them in place of direct PTX, when it did
    instead_of_ptx: Option<String>,
}

/// What `work` comes to with the kernels of the compiler `cuda` names, or NVRTC's where the
/// default direct PTX has none for the model on `place`; `live` says the model needs the
/// liveness pass
fn with_kernels<T>(
    cuda: Cuda,
    place: BuildFor,
    live: bool,
    (model, cache): (&Modeled<'_>, Option<&Store>),
    work: impl Fn(Backend, Toolchain<'_, KernelSession<'_>>) -> Result<T, DeviceStop>,
) -> Result<(Kernels, Result<T, DeviceStop>), Refusal> {
    let run = |target| {
        let toolchain = Toolchain {
            nvrtc: &|arch| nvrtc::find(&model.nvrtc_installs()?, arch, cuda.install),
            cache: cache.and_then(|store| store.kernel_session(target)),
        };
        work(target, toolchain)
    };
    let backend = target(cuda);
    let direct = |ran| {
        let kernels = Kernels {
            backend,
            instead_of_ptx: None,
        };
        Ok((kernels, ran))
    };
    let ptx = match run(backend) {
        Err(DeviceStop::Load(why)) => cpu_blocker(Kind::KernelCompile, why),
        Err(DeviceStop::Arch(why)) => cpu_blocker(Kind::Device, why),
        ran => return direct(ran),
    };
    // a real GPU's arch is no guess of the user's
    let or_arch = |hint: &str| match place {
        BuildFor::Device(_) => hint.to_owned(),
        BuildFor::Arch(arch) => {
            format!("{hint}; or set WARPSPEC_ARCH if the GPU is not {arch}")
        }
    };
    match NvrtcRemedy::of(cuda, backend, live) {
        NvrtcRemedy::Compiles => {
            let backend = Backend::Cuda(CudaCompiler::Nvrtc);
            let kernels = Kernels {
                backend,
                instead_of_ptx: Some(ptx.reason.clone()),
            };
            match run(backend) {
                Err(stop) => refused_by_both(ptx, stop, or_arch).map(|stop| (kernels, Err(stop))),
                ran => Ok((kernels, ran)),
            }
        }
        NvrtcRemedy::TurnedOff => {
            let hint = "unset WARPSPEC_CUDA_BACKEND (or set it to nvrtc) so the check can \
                        compile with NVRTC";
            Err(Refusal::Declined(
                Blocker::new(ptx.kind, ptx.reason, or_arch(hint))
                    .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND"),
            ))
        }
        NvrtcRemedy::NoPass => {
            let hint = "check on the CPU, as CUDA runs the liveness pass only with the direct PTX \
                        backend's kernels, which no NVRTC replaces";
            let skip = Blocker::new(
                Kind::Liveness,
                "the cfg's PROPERTIES need the liveness pass, which CUDA runs only with direct \
                 PTX's kernels, not NVRTC's",
                SKIP_LIVENESS,
            );
            let ptx = Blocker::new(ptx.kind, ptx.reason, or_arch(hint));
            Err(Refusal::Unbuilt(Box::new([ptx, skip])))
        }
        NvrtcRemedy::None => Err(Refusal::Declined(ptx)),
    }
}

/// What NVRTC could do about kernels `backend` did not load
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NvrtcRemedy {
    /// It compiles the model instead
    Compiles,
    /// It would if `WARPSPEC_CUDA_BACKEND` did not name direct PTX
    TurnedOff,
    /// Nothing for a model that needs the liveness pass, which has direct PTX's kernels alone.
    /// It compiles the model without its PROPERTIES
    NoPass,
    /// Nothing: it or Metal failed already, or is turned off and could not run the pass either
    None,
}

impl NvrtcRemedy {
    fn of(cuda: Cuda, backend: Backend, live: bool) -> Self {
        match (backend, cuda.compiler) {
            (Backend::Metal | Backend::Cuda(CudaCompiler::Nvrtc), _) => Self::None,
            (Backend::Cuda(CudaCompiler::DirectPtx), None) if live => Self::NoPass,
            (Backend::Cuda(CudaCompiler::DirectPtx), None) => Self::Compiles,
            (Backend::Cuda(CudaCompiler::DirectPtx), Some(_)) if live => Self::None,
            (Backend::Cuda(CudaCompiler::DirectPtx), Some(_)) => Self::TurnedOff,
        }
    }
}

/// Refuses a model direct PTX has no kernels for, as `ptx` says, when NVRTC made none either,
/// else gives back the `stop` of a run NVRTC's kernels started. A missing NVRTC comes first,
/// since its hint says how to get one
fn refused_by_both(
    mut ptx: Blocker,
    stop: DeviceStop,
    or_arch: impl Fn(&str) -> String,
) -> Result<DeviceStop, Refusal> {
    let nvrtc = match stop {
        DeviceStop::Nvrtc(missing) => {
            ptx.hint = or_arch(&missing.hint);
            return Err(Refusal::Unbuilt(Box::new([*missing, ptx])));
        }
        DeviceStop::Load(why) => cpu_blocker(Kind::KernelCompile, why),
        DeviceStop::Arch(why) => cpu_blocker(Kind::Device, why),
        DeviceStop::Lowering(why) => *why,
        stop @ (DeviceStop::Options(_)
        | DeviceStop::Device(_)
        | DeviceStop::Memory(_)
        | DeviceStop::GraphMemory(_)
        | DeviceStop::Driver(_)
        | DeviceStop::Metadata(_)
        | DeviceStop::Request(_)
        | DeviceStop::InitView
        | DeviceStop::Evidence(_)
        | DeviceStop::Walk(_)
        | DeviceStop::Liveness(_)
        | DeviceStop::Unsettled(_)
        | DeviceStop::Claim(_)) => return Ok(stop),
    };
    Err(Refusal::Unbuilt(Box::new([ptx, nvrtc])))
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
        blockers: or_cpu(
            cpu_blocker(Kind::Mode, super::COMPILE_DEADLINE_REASON)
                .about(SubjectKind::Env, "WARPSPEC_COMPILE_MAX_MS"),
        )
        .into(),
        stage: Stage::Run,
    }
}

/// How a check's model compiles for a GPU, with the sources that hold what a refusal names and the
/// cache its compiler may be installed in
pub(super) struct Modeled<'a> {
    pub(super) compile: CompileOptions,
    pub(super) spec: &'a FsPath,
    pub(super) libraries: interp::Options,
    /// The cache the check configures, whose directory also holds the NVRTC installs
    pub(super) cache: &'a request::Cache,
}

impl Modeled<'_> {
    fn nvrtc_installs(&self) -> Result<cache::Installs, Box<Blocker>> {
        cache::nvrtc_installs(self.cache).map_err(|e| Box::new(cpu_blocker(Kind::Device, e)))
    }

    /// Each TLC runtime operator the search of `input` applies, which no kernel runs
    fn runtime_operators(
        &self,
        ready: &ReadyRun<'_, LiveEffects>,
        input: &CompilerInput<'_>,
        platform: Platform,
    ) -> Option<Blockers> {
        let uses = RuntimeUse::all(input, self.compile);
        if uses.is_empty() {
            return None;
        }
        let places = Places::of(self.spec, ready.source_deps(), &self.libraries);
        Blockers::of(uses.iter().map(|used| {
            let mut why = runtime_operator(platform, used, input, &places);
            why.hint += ", or run with --cpu";
            why
        }))
    }

    fn refused(
        &self,
        ready: &ReadyRun<'_, LiveEffects>,
        input: &CompilerInput<'_>,
        platform: Platform,
        error: LowerError,
    ) -> Refusal {
        let reason = match super::lower_decline(error) {
            Ok(reason) => reason,
            Err(stop) => return damaged(stop),
        };
        let named = match &reason {
            DeclineReason::UnsupportedEffect { .. } => {
                self.runtime_operators(ready, input, platform)
            }
            _ => None,
        };
        Refusal::Uncompiled(named.unwrap_or_else(|| compile_error(reason).into()))
    }
}

/// The TLC runtime operator `used` names, which the kernels of `platform` do not run
pub(super) fn runtime_operator(
    platform: Platform,
    used: &RuntimeUse,
    input: &CompilerInput<'_>,
    places: &Places,
) -> Blocker {
    let catalog = used.operator.operator();
    let name = catalog.name;
    let does = match (used.operator, catalog.effect) {
        (JavaOverride::Print | JavaOverride::PrintT, _) => "prints as states are explored",
        (_, OverrideEffect::Write) => "writes a file as states are explored",
        (_, OverrideEffect::Process) => "runs a process as states are explored",
        (_, OverrideEffect::Read) => "reads the world outside the spec",
        (_, OverrideEffect::Registers) => "uses TLC's registers",
        (_, OverrideEffect::Random) => "draws from TLC's random source",
        (_, OverrideEffect::Names) => "makes model values",
        (_, OverrideEffect::State) => "reads the running search",
        (_, OverrideEffect::Pure) => "runs in Java",
    };
    let kernels = platform.title();
    let within: Vec<&str> = used
        .within
        .iter()
        .map(|id| &*input.program.ops[*id].name)
        .collect();
    Blocker::new(
        Kind::CpuOnlyBuiltin,
        format!(
            "`{name}` is a CPU-only runtime builtin: it {does}, which the {kernels} kernels do not"
        ),
        format!("remove the {name} calls"),
    )
    .about(SubjectKind::Operator, name)
    .at(places.call(name, &within))
}

fn compiled(
    ready: &ReadyRun<'_, LiveEffects>,
    input: &CompilerInput<'_>,
    model: &Modeled<'_>,
    platform: Platform,
    output: &mut report::Output,
) -> Result<CompiledPackage, Refusal> {
    let generating = Instant::now();
    let package = pipeline::compile(input, model.compile)
        .map_err(|error| model.refused(ready, input, platform, error))?;
    output.generated(&package, generating.elapsed());
    Ok(package)
}

/// [`compiled`] beside tier 0's probe, which may settle the check first or outlast the time
/// compilation has
fn compiled_beside(
    ready: &ReadyRun<'_, LiveEffects>,
    input: &CompilerInput<'_>,
    model: &Modeled<'_>,
    platform: Platform,
    tier0: &mut tier0::Race,
    output: &mut report::Output,
) -> Result<CompiledPackage, Unclaimed> {
    let generating = Instant::now();
    let watch = tier0::CompileWatch::new(tier0, output);
    let compiled = pipeline::compile_under(input, model.compile, &watch);
    if let Some(settled) = watch.into_settled() {
        return Err(Unclaimed::Settled(Box::new(settled)));
    }
    let package = compiled.map_err(|error| match error {
        ControlledError::Halted(Halt::Answered) => Unclaimed::Refused(Refusal::Damaged(
            "compilation halted as answered without a tier-0 answer".into(),
        )),
        ControlledError::Halted(Halt::Deadline) => Unclaimed::Deadline,
        ControlledError::Lower(error) => {
            Unclaimed::Refused(model.refused(ready, input, platform, error))
        }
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
    let key = crate::engine::input_key(engines.cache, ready, &input, opts);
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
    model: &Modeled<'_>,
    mut engines: super::Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let (cuda, choice) = match Route::of(selection) {
        Route::Cpu(cpu) => return execute(ready, cpu, plan, model.compile, engines, output),
        Route::Device { cuda, choice } => (cuda, choice),
    };
    let backend = platform(cuda);
    match claim(&ready, cuda, choice, model, plan, &mut engines, output) {
        Ok(claim) => {
            let (run, verified) = ready.accept_claim(claim)?;
            Ok(report::Completion::finished(run.finish(verified)?))
        }
        Err(Unclaimed::Settled(settled)) => *settled,
        Err(Unclaimed::Deadline) => {
            deadline_from_gpu(ready, backend, plan, model.compile, engines, output)
        }
        Err(Unclaimed::Rerun(may, why)) => interpret(ready, may, Some(why), output),
        Err(Unclaimed::Refused(refusal)) => match refusal.settle(choice, backend, output) {
            ControlFlow::Break(stop) => stop,
            ControlFlow::Continue(cpu) => {
                execute(ready, Cpu::Auto, plan, model.compile, engines, output)
                    .map(|done| cpu.judge(done))
            }
        },
    }
}

pub(super) fn unsupported(why: impl ToString) -> Blocker {
    cpu_blocker(Kind::UnsupportedConstruct, why)
}

/// Why the compiler declined the model, with what lets it compile
pub(super) fn compile_error(error: DeclineReason) -> Blocker {
    let hint = Hint::of_decline(&error);
    let mut blocker = decline_blocker(error);
    if let Some(hint) = hint {
        blocker.hint = hint.to_string();
    }
    blocker
}

fn decline_blocker(error: DeclineReason) -> Blocker {
    let kind = match &error {
        DeclineReason::UncompiledTemporal { name } => {
            return cpu_blocker(Kind::Liveness, &error).about(SubjectKind::Property, name);
        }
        DeclineReason::DeviceLiveness(why) => return why.blocker("GPU"),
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
        | DeclineReason::LayoutLimit { .. }
        | DeclineReason::StateWidth { .. } => Kind::Capacity,
        // no initial state exists to start a device search
        DeclineReason::InitialEvaluation => Kind::Mode,
        DeclineReason::UnsupportedEffect { .. } => Kind::CpuOnlyBuiltin,
        DeclineReason::UnsupportedFeature { .. }
        | DeclineReason::UnboundedSet { .. }
        | DeclineReason::IdentitySensitive { .. }
        | DeclineReason::StartupAdmission { .. }
        | DeclineReason::UnboundedRecursion { .. } => Kind::UnsupportedConstruct,
    };
    cpu_blocker(kind, error)
}

pub(crate) fn no_gpu_env() -> Option<Blocker> {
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

/// The CUDA driver and the device a check would run on
pub(crate) fn cuda_device() -> Result<(Driver, DeviceInfo), DriverError> {
    let driver = Driver::load()?;
    let first = driver
        .devices()?
        .into_iter()
        .next()
        .ok_or(DriverError::NoDevice {
            ordinal: 0,
            count: 0,
        })?;
    Ok((driver, first))
}

/// The name of the GPU of `platform` numbered `device` that a check would run on, or why this
/// machine has none
pub(crate) fn probe_device(platform: Platform, device: Option<u16>) -> Result<String, Blocker> {
    if let Some(b) = no_gpu_env() {
        return Err(b);
    }
    let device = device.unwrap_or(0);
    match platform {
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
        DriverError::Missing(_) => cpu_blocker(Kind::Device, error),
        error if error.is_no_device() => none_visible(),
        DriverError::Call { .. } => Blocker::new(
            Kind::Device,
            format!("the CUDA driver cannot list the GPUs: {error}"),
            "check the NVIDIA driver: `nvidia-smi` should list the GPU, and its library should \
             match the loaded kernel module",
        ),
        DriverError::Symbol { .. } | DriverError::NoDevice { .. } | DriverError::Invalid { .. } => {
            cpu_blocker(Kind::Device, error)
        }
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
    mut names: impl ExactSizeIterator<Item = String>,
    device: u16,
) -> Result<String, Blocker> {
    let count = names.len();
    if count == 0 {
        return Err(none_visible());
    }
    names.nth(device.into()).ok_or_else(|| {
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
    model: &Modeled<'_>,
    plan: &DispatchPlan<'_>,
    engines: &mut super::Engines<'_>,
    output: &mut report::Output,
) -> Result<BoundClaim<'a>, Unclaimed> {
    // the cheap blockers come before any probing of hardware or compilation
    let (registers, seen) = unused_by_finalizers(ready, plan.options)?;
    match choice {
        Choice::Required => {}
        Choice::Preferred => {
            if let Some(why) = no_gpu_env() {
                return Err(Refusal::Declined(why).into());
            }
            // a validated warm CPU .wscode image gives up the tier-0 probe before GPU or CPU
            // compilation starts so it never races tier 0 or hits WARPSPEC_COMPILE_MAX_MS
            if engines.tier0.is_running() && check_warm_cpu_image(ready, model.compile, engines) {
                engines.tier0.give_up_for_warm_cache();
            }
            if let Some(settled) = engines.tier0.look(output) {
                return Err(Unclaimed::Settled(Box::new(settled)));
            }
            probe_device(platform(cuda), cuda.device).map_err(Refusal::Declined)?;
        }
    }
    let snapshot = snapshot(ready)?;
    let input = gpu_input(&snapshot)?;
    let constraints = constraint_names(input.constraint_names())
        .map_err(|why| Refusal::Uncompiled(why.into()))?;
    let package = match choice {
        Choice::Preferred => {
            compiled_beside(ready, &input, model, platform(cuda), engines.tier0, output)?
        }
        Choice::Required => compiled(ready, &input, model, platform(cuda), output)?,
    };
    let (bound, request) = search_request(ready, &input, &package)?;
    if let Some(settled) = engines.tier0.look(output) {
        return Err(Unclaimed::Settled(Box::new(settled)));
    }
    // GPU kernel build and search take the check from here, so tier 0's probe stops beside it
    let starts = |output: &mut report::Output| engines.tier0.promote(output);
    let claim = on_device(
        cuda,
        Asked {
            package: &package,
            request,
            constraints,
            options: &plan.options.gpu,
        },
        (model, engines.cache),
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
            Default::default(),
        )
        .map_err(damaged)?;
    Ok(claim)
}

/// What a GPU search needs its finalizers to leave alone, once no option keeps it on the CPU
fn unused_by_finalizers<'run>(
    ready: &ReadyRun<'run, LiveEffects>,
    plan: &Plan,
) -> Result<(UnusedProof<'run, Registers>, UnusedProof<'run, SeenStates>), Refusal> {
    if let Some(option) = plan.cpu_only.first().copied() {
        return Err(Refusal::Declined(cpu_only(option)));
    }
    if plan.spills_graph(ready.has_liveness()) {
        return Err(Refusal::Declined(live_spill()));
    }
    let registers = ready
        .prove_unused()
        .ok_or_else(|| Refusal::Uncompiled(finalizer_registers().into()))?;
    let seen = ready
        .prove_unused()
        .ok_or_else(|| Refusal::Uncompiled(finalizer_seen_states().into()))?;
    Ok((registers, seen))
}

/// The search request of `package`, whose initial states a GPU can check
fn search_request<'run, 's>(
    ready: &ReadyRun<'run, LiveEffects>,
    input: &'s CompilerInput<'s>,
    package: &CompiledPackage,
) -> Result<(BoundInput<'run, 's>, Request), Refusal> {
    // initial VIEW evaluation errors have no fault record the GPU can report
    if lir(package)?.meta.view_init_error() {
        return Err(Refusal::Uncompiled(
            unsupported(DeviceStop::InitView).into(),
        ));
    }
    let bound = bind(ready, input)?;
    let request = ready.packed_request(&bound, package).map_err(damaged)?;
    Ok((bound, request))
}

/// What `--build-only` compiles the kernels of
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Work {
    Search,
    Walks,
}

/// Where `--build-only` left a check's code
pub(super) enum BuildStep {
    /// The GPU's kernels are built, which `output` reports
    Built,
    /// The GPU was asked for and builds nothing
    Ended(Result<report::Completion, Stop>),
    /// The CPU the check would run on builds it
    Cpu(Cpu),
}

/// Builds the kernels of the GPU the check of `ready` would run on, and runs none
pub(super) fn build(
    ready: &ReadyRun<'_, LiveEffects>,
    selection: Selection,
    work: Work,
    plan: &Plan,
    model: &Modeled<'_>,
    cache: Option<&Store>,
    output: &mut report::Output,
) -> BuildStep {
    let (cuda, choice) = match Route::of(selection) {
        Route::Cpu(cpu) => return BuildStep::Cpu(cpu),
        Route::Device { cuda, choice } => (cuda, choice),
    };
    match build_on_device(ready, cuda, work, plan, model, cache, output) {
        Ok(()) => BuildStep::Built,
        Err(refusal) => match refusal.settle(choice, platform(cuda), output) {
            ControlFlow::Break(stop) => BuildStep::Ended(stop),
            ControlFlow::Continue(OnCpu::Decides | OnCpu::MustFail(_)) => BuildStep::Cpu(Cpu::Auto),
        },
    }
}

fn build_on_device(
    ready: &ReadyRun<'_, LiveEffects>,
    cuda: Cuda,
    work: Work,
    plan: &Plan,
    model: &Modeled<'_>,
    cache: Option<&Store>,
    output: &mut report::Output,
) -> Result<(), Refusal> {
    let (place, name) = build_place(cuda).map_err(Refusal::Declined)?;
    let (package, request, constraints) = match work {
        Work::Search => {
            unused_by_finalizers(ready, plan)?;
            let snapshot = snapshot(ready)?;
            let input = gpu_input(&snapshot)?;
            let constraints = constraint_names(input.constraint_names())
                .map_err(|why| Refusal::Uncompiled(why.into()))?;
            let package = compiled(ready, &input, model, platform(cuda), output)?;
            let (_, request) = search_request(ready, &input, &package)?;
            (package, request, constraints)
        }
        Work::Walks => {
            let snapshot = walk_snapshot(ready, plan.cpu_only.first().copied())?;
            let input = walk_input(ready, &snapshot, model, platform(cuda))?;
            let package = compiled(ready, &input, model, platform(cuda), output)?;
            let (_, request) = walk_request(ready, &input, &package)?;
            (package, request, ConstraintNames::default())
        }
    };
    let live = request.liveness;
    let holds = Holds::of(&request, lir(&package)?.meta.view);
    let (kernels, built) = with_kernels(cuda, place, live, (model, cache), |target, toolchain| {
        build_package(
            (target, place),
            &package,
            request.clone(),
            constraints.clone(),
            &plan.gpu,
            toolchain,
        )
    })?;
    let built = built.map_err(|stop| refused_run(stop, &plan.gpu, holds))?;
    let (name, spent, code) = match &built {
        Built::Metal(built) => (built.device.clone(), built.spent, None),
        Built::Cuda(built) => {
            let code = built.directory.as_ref().map(|dir| {
                Key::parse(&built.key)
                    .map(|key| CodeUse {
                        key,
                        hit: built.cached,
                        dir: dir.clone(),
                    })
                    .ok_or_else(|| Refusal::Damaged(format!("the kernel key {}", built.key)))
            });
            (name, built.spent, code.transpose()?)
        }
    };
    output.spent_building(spent);
    output.start(Path::Device(DeviceRun {
        backend: kernels.backend,
        name,
        work: DeviceWork::Built(built_note(&built)),
        instead_of_ptx: kernels.instead_of_ptx,
    }));
    output.cached(code);
    Ok(())
}

/// What a build compiled and where it is
fn built_note(built: &Built) -> String {
    match built {
        Built::Metal(built) => match built.kept {
            Kept::Search => {
                "Metal compiles the model in-process on every check, so --build-only \
                             only confirmed that its MSL compiles; nothing was cached"
            }
            Kept::Walks => {
                "Metal compiles the model's MSL in-process on every check; \
                            --build-only confirmed that its simulation kernels compile and kept \
                            their pipelines in the cache, which the next --simulate check loads"
            }
            Kept::NoWalks => {
                "Metal compiles the model in-process on every check, so \
                              --build-only only confirmed that its simulation kernels compile; \
                              nothing was cached"
            }
        }
        .into(),
        Built::Cuda(built) => {
            let live = if built.live {
                " and its liveness kernels"
            } else {
                ""
            };
            let kept = built
                .directory
                .as_ref()
                .map(|dir| format!(", cached in {}", dir.display()))
                .unwrap_or_default();
            format!(
                "compiled the model's kernels{live} for {} with {}{kept}",
                built.arch, built.compiler
            )
        }
    }
}

/// What `--build-only` builds kernels for, and how a report names it
fn build_place(cuda: Cuda) -> Result<(BuildFor, String), Blocker> {
    if let Some(off) = no_gpu_env() {
        return Err(off);
    }
    let arch = match platform(cuda) {
        Platform::Metal => None,
        Platform::Cuda => arch_env(),
    };
    let Some(arch) = arch else {
        let name = probe_device(platform(cuda), cuda.device)?;
        return Ok((BuildFor::Device(cuda.device.unwrap_or(0).into()), name));
    };
    match Arch::parse(&arch) {
        Some(arch) => Ok((
            BuildFor::Arch(arch),
            "GPU not probed (WARPSPEC_ARCH)".into(),
        )),
        None => Err(Blocker::new(
            Kind::Device,
            format!("WARPSPEC_ARCH={arch} is not a PTX target such as sm_120"),
            "set WARPSPEC_ARCH to the GPU's compute capability as sm_XY, such as sm_120, or unset \
             it to probe the GPU",
        )
        .about(SubjectKind::Env, "WARPSPEC_ARCH")),
    }
}

/// The arch `WARPSPEC_ARCH` asks `--build-only` to build CUDA kernels for, without a GPU
pub(super) fn arch_env() -> Option<String> {
    std::env::var_os("WARPSPEC_ARCH")
        .filter(|arch| !arch.is_empty())
        .map(|arch| arch.to_string_lossy().into_owned())
}

fn classify_claim_stop(reason: &ClaimStop, options: &SearchOptions, holds: Holds) -> Refusal {
    match reason {
        ClaimStop::Capacity { limit } => Refusal::Declined(options.full(*limit, holds)),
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

/// What `stop` makes of a run sized by `options` that keeps `holds` on the device
fn refused_run(stop: DeviceStop, options: &SearchOptions, holds: Holds) -> Refusal {
    match stop {
        DeviceStop::Memory(why) => Refusal::Declined(options.unallocated(why, holds)),
        DeviceStop::Unsettled(unsettled) => Refusal::Unsettled(unsettled),
        stop => classify_device_stop(stop),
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
            (None, ptx, true, NvrtcRemedy::NoPass),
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

    /// A model neither compiler takes is refused with both reasons, a missing NVRTC's first with
    /// how to get it
    #[test]
    fn a_model_neither_cuda_compiler_takes_names_both_reasons() {
        let refused = |stop| {
            let ptx = cpu_blocker(Kind::KernelCompile, "too wide");
            let refusal = refused_by_both(ptx, stop, |hint| format!("{hint}; or another arch"));
            let Err(Refusal::Unbuilt(both)) = refusal else {
                panic!("both compilers refuse the model")
            };
            *both
        };
        let missing = Blocker::new(Kind::Device, "no NVRTC", "pass --install-nvrtc")
            .about(SubjectKind::Flag, "--install-nvrtc");
        let [lead, ptx] = refused(DeviceStop::Nvrtc(Box::new(missing)));
        assert_eq!(
            (lead.kind, lead.reason.as_str(), lead.hint.as_str()),
            (Kind::Device, "no NVRTC", "pass --install-nvrtc")
        );
        assert_eq!(
            (ptx.reason.as_str(), ptx.hint.as_str()),
            ("too wide", "pass --install-nvrtc; or another arch")
        );

        let [ptx, nvrtc] = refused(DeviceStop::Load("no 128 bits".into()));
        assert_eq!(ptx.reason, "too wide");
        assert_eq!(
            (nvrtc.kind, nvrtc.reason.as_str()),
            (Kind::KernelCompile, "no 128 bits")
        );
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
        use warpspec_gen::pipeline::types::{Budget, GenerationLimit};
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
        let blocker = compile_error(DeclineReason::UncompiledTemporal { name: "P".into() });
        assert_eq!(blocker.kind, Kind::Liveness);
        let subject = blocker.subject.unwrap();
        assert_eq!(subject.kind, SubjectKind::Property);
        assert_eq!(subject.name, "P");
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
            Holds::Keys,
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
                DeviceStop::GraphMemory("the graph does not fit".into()),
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
                blockers: b.into(),
                stage: Stage::Run,
            };
            assert_eq!(decline.stop_tag().kind(), expected_stop_kind);
        }
        let Refusal::Declined(cap) = classify_claim_stop(
            &ClaimStop::Capacity {
                limit: CapacityKind::TableFull,
            },
            &SearchOptions::default(),
            Holds::Keys,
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
            Holds::Keys,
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
            Holds::Keys,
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
            blockers: enc.into(),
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

    /// One pruned initial state, which violates Inv
    const VIOLATED: &str = "specs/regress/SpillAllPruned.tla";

    /// What a check of `spec` gives where its run on `backend` ended with `stop`
    fn after(
        spec: &str,
        stop: DeviceStop,
        choice: Choice,
        backend: Platform,
    ) -> (Result<report::Completion, Stop>, report::Output) {
        use warpspec_interp::{RunConfig, StartupOutcome, startup};

        let spec = std::path::Path::new(spec);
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
                match refused_run(stop, &SearchOptions::default(), Holds::Keys).settle(
                    choice,
                    backend,
                    &mut output,
                ) {
                    ControlFlow::Break(stop) => stop,
                    ControlFlow::Continue(cpu) => execute(
                        ready,
                        Cpu::Auto,
                        &plan,
                        CompileOptions::default(),
                        engines,
                        &mut output,
                    )
                    .map(|done| cpu.judge(done)),
                }
            },
        );
        (result, output)
    }

    fn violates_inv(result: Result<report::Completion, Stop>) {
        let Ok(report::Completion::Answer(report::Answer::Finished(done), _)) = result else {
            panic!("expected CPU answer")
        };
        let r = done.report;
        assert!(
            matches!(r.verdict, warpspec_interp::Verdict::Violated {invariant} if invariant == "Inv")
        );
        assert_eq!((r.stats.generated, r.stats.distinct), (1, 0));
        assert!(r.stats.init.is_none());
        assert_eq!(
            r.trace.unwrap().json["trace"],
            serde_json::json!([{"state":1,"action":"Initial predicate","pruned":true,"tla":{"x":"1"},"vars":{"x":1}}])
        );
    }

    fn pruned_init() -> DeviceStop {
        Evidence::OrderedRecord(OrderedRecordError::PrunedInit).into()
    }

    fn unsettled(sighting: Sighting) -> DeviceStop {
        DeviceStop::Unsettled(Unsettled {
            sighting,
            why: Box::new(pruned_init().decline_blocker().unwrap()),
        })
    }

    #[test]
    fn pruned_init_retries_on_cpu_only_in_automatic_mode() {
        for backend in [Platform::Cuda, Platform::Metal] {
            let (result, output) = after(VIOLATED, pruned_init(), Choice::Required, backend);
            let decline = output.decline.as_ref().unwrap();
            assert_eq!(decline.backend, backend);
            assert!(decline.is_refused());
            assert!(matches!(result, Err(Stop::Unsupported(_))));
            assert_eq!(decline.stop_tag().kind(), StopKind::Runner);
            assert_eq!(decline.stop_tag().kind().exit_code(), 1);

            let (result, output) = after(VIOLATED, pruned_init(), Choice::Preferred, backend);
            let decline = output.decline.as_ref().unwrap();
            assert_eq!(decline.backend, backend);
            assert_eq!(decline.outcome, Outcome::CpuFallback);
            violates_inv(result);
        }
    }

    #[test]
    fn the_cpu_settles_a_failure_the_gpu_met_under_either_choice() {
        for backend in [Platform::Cuda, Platform::Metal] {
            for choice in [Choice::Required, Choice::Preferred] {
                for sighting in [Sighting::Certain, Sighting::Possible] {
                    let (result, output) = after(VIOLATED, unsettled(sighting), choice, backend);
                    let decline = output.decline.as_ref().unwrap();
                    assert_eq!(decline.backend, backend);
                    assert_eq!(decline.outcome, Outcome::CpuSettled);
                    violates_inv(result);
                }
            }
        }
    }

    #[test]
    fn a_cpu_pass_contradicts_only_a_failure_certain_on_the_gpu() {
        let passes = "tests/specs/QuantShapes.tla";
        for choice in [Choice::Required, Choice::Preferred] {
            let (result, _) = after(
                passes,
                unsettled(Sighting::Certain),
                choice,
                Platform::Metal,
            );
            let Ok(report::Completion::RunnerFault(why)) = result else {
                panic!("expected a fault")
            };
            assert!(why.contains("the CPU search passed"), "{why}");

            let stop = unsettled(Sighting::Possible);
            let (result, _) = after(passes, stop, choice, Platform::Metal);
            assert!(result.unwrap().passed());
        }
    }
}
