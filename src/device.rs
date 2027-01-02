//! The one request and outcome boundary every GPU backend shares with the dispatcher
//!
//! Metal, CUDA through direct PTX and CUDA through NVRTC each run the plain breadth-first
//! search of `warpspec_gpu::bfs`, followed by the liveness pass of `warpspec_gpu::live` where the
//! cfg has PROPERTIES, or the random walks of `warpspec_gpu::sim` and, when one stops
//! at a check, the ordered trace walk of `warpspec_trace`. A [`DeviceRequest`] binds a run to
//! the supervisor's claim request and to the verified artifact before any kernel runs: a lowered
//! kernel's dialect, code and metadata for Metal and NVRTC, the verified module and its host
//! tables for direct PTX. The backend follows from that artifact, so a run never settles against
//! a model, compiler or options it was not admitted for. [`settle`] is the single owner that
//! turns what a search reported into the canonical [`ExitClaim`] or a typed [`DeviceStop`], and
//! [`settle_walks`] the one for walks
//!
//! [`ExitClaim`]: warpspec_abi::wire::claim::ExitClaim

use std::fmt;
use std::num::NonZeroU64;

use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::{Check, Request, Search};
use warpspec_cuda::Program;
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::meta::{ChecksRefusal, ModelMeta, check_model_checks};
use warpspec_lir::{Dialect, GpuModule, RunnableGpu, VerdictReady};

// each test crate that includes this boundary drives only its own backend's runner
#[allow(dead_code, unused_imports)]
#[path = "device/cuda.rs"]
pub mod cuda;
#[allow(dead_code, unused_imports)]
#[path = "device/metal.rs"]
pub mod metal;
#[path = "device/options.rs"]
mod options;
#[path = "device/result.rs"]
mod result;
#[path = "device/sim.rs"]
mod sim;
#[allow(dead_code)]
#[path = "device/toolchain.rs"]
pub mod toolchain;

#[allow(unused_imports)]
pub use options::{MetalLimits, MetalSizes, SearchOptions, Spill, Visited};
pub use result::{
    DeviceExit, DeviceStop, Disagreement, Evidence, GraphSize, LevelProgress, PassEnd, live_stop,
    settle, settle_with,
};

#[allow(unused_imports)]
pub use toolchain::{Arch, BuildFor};

#[allow(unused_imports)]
pub use sim::{WalkDecline, WalkMismatch, WalkRequest, settle_walks};

/// A blocker only another engine removes: nothing in the spec or the flags lets the model run on
/// the GPU, so its hint is empty and a front end that can name the CPU does
#[allow(dead_code)]
pub fn cpu_blocker(kind: warpspec_lir::gpu::Kind, why: impl ToString) -> warpspec_lir::Blocker {
    warpspec_lir::Blocker::new(kind, why.to_string(), "")
}

/// The GPU backend a run uses
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Apple's Metal, from MSL
    Metal,
    /// NVIDIA's CUDA, through the compiler that produced its kernels
    Cuda(CudaCompiler),
}

impl Backend {
    /// The backend that compiles a kernel lowered to `dialect`: MSL runs only on Metal and
    /// CUDA C++ only through NVRTC, so no request pairs a dialect with another backend
    pub fn of_dialect(dialect: Dialect) -> Self {
        match dialect {
            Dialect::Msl => Self::Metal,
            Dialect::Cuda => Self::Cuda(CudaCompiler::Nvrtc),
        }
    }
}

/// Which runner a request was handed to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runner {
    /// The Metal runner
    Metal,
    /// The CUDA runner, which compiles with the request's compiler
    Cuda,
}

/// How the CUDA kernels were compiled
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CudaCompiler {
    /// PTX emitted directly from the lowered IR
    DirectPtx,
    /// CUDA C++ compiled at run time by NVRTC
    Nvrtc,
}

/// Names of the cfg's constraints, in configuration order, which the model's metadata does
/// not carry and a failure on a constraint must name
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConstraintNames {
    /// `CONSTRAINT`
    pub state: Vec<NonEmpty>,
    /// `ACTION_CONSTRAINT`
    pub action: Vec<NonEmpty>,
}

/// Why a model's metadata cannot support a verdict
#[derive(Debug, PartialEq, Eq)]
pub enum Metadata {
    /// The initial-state evidence is malformed or incomplete
    Init(warpspec_lir::meta::InitError),
    /// The kernels skip or lack a check TLC makes
    Checks(ChecksRefusal),
    /// An invariant has no name to report it by
    UnnamedInvariant(usize),
    /// The model maps no slot to a TLC action, so no trace can name a step's action
    NoSlots,
}

impl From<ChecksRefusal> for Metadata {
    fn from(refusal: ChecksRefusal) -> Self {
        match refusal {
            ChecksRefusal::Init(e) => Self::Init(e),
            ChecksRefusal::SkippedPruned
            | ChecksRefusal::DroppedChecks
            | ChecksRefusal::MissingLiveness(_)
            | ChecksRefusal::PrunedLiveness
            | ChecksRefusal::SymmetryLiveness
            | ChecksRefusal::ViewLiveness
            | ChecksRefusal::SafetyTemporal => Self::Checks(refusal),
        }
    }
}

impl fmt::Display for Metadata {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Init(e) => write!(f, "{e}"),
            Self::Checks(r) => write!(f, "{r}"),
            Self::UnnamedInvariant(i) => write!(f, "invariant {} has no name", i + 1),
            Self::NoSlots => f.write_str("the model maps no slot to a TLC action"),
        }
    }
}

/// How the supervisor's request differs from the model the device runs
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// The runner does not answer this kind of search
    Search(Search),
    /// The request's state width is not the model's
    Words { request: u64, model: usize },
    /// The request checks deadlock where the model does not, or the other way round
    Deadlock { request: bool, model: bool },
    /// The request asks for temporal checks the model does not make, the model makes ones it
    /// does not ask for, or the run has no liveness pass to check the PROPERTIES with
    Liveness,
    /// The request was admitted for another backend than the runner's
    Backend { request: Backend, runner: Runner },
    /// The package was not compiled for a GPU verdict, so it has no verified GPU artifact
    Package,
    /// The runner was handed a model other than the verified one the request admitted
    Model,
    /// The request binds only the model's metadata, which no GPU runner runs: equal metadata
    /// does not make equal kernels
    Unbound,
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Search(s) => write!(f, "this GPU run does not answer {s:?}"),
            Self::Words { request, model } => write!(
                f,
                "the request has {request} words per state and the model {model}"
            ),
            Self::Deadlock { request, model } => write!(
                f,
                "the request checks deadlock {request} and the model {model}"
            ),
            Self::Liveness => f.write_str(
                "the GPU run does not check the PROPERTIES the request and the model name",
            ),
            Self::Backend { request, runner } => write!(
                f,
                "the request was admitted for {request:?}, not the {runner:?} runner"
            ),
            Self::Package => f.write_str("the package was not compiled for a GPU verdict"),
            Self::Model => f.write_str(
                "the runner's model is not the verified GPU artifact the request admitted",
            ),
            Self::Unbound => {
                f.write_str("the request admitted metadata alone, not a verified GPU artifact")
            }
        }
    }
}

/// What a request was admitted for
#[derive(Clone, Copy, Debug)]
enum Admitted<'m> {
    /// Metadata alone, which settles a device's report but binds no kernel code
    Meta(&'m ModelMeta),
    /// The verified artifact whose code and metadata a runner must run
    Runnable(&'m RunnableGpu),
    /// The verified module direct PTX emits from, with the host tables sealed from it
    Module(Module<'m>),
}

/// A verified GPU module and the host tables sealed from it, the artifact direct PTX runs:
/// only a sealed CUDA model gives one ([`cuda::sealed`]), so its tables are the module's
#[derive(Clone, Copy, Debug)]
pub struct Module<'m> {
    module: &'m GpuModule<VerdictReady>,
    meta: &'m ModelMeta,
}

/// The verified artifact a runner was handed, which [`DeviceRequest::binds`] matches against
/// the one the request admitted
#[derive(Clone, Copy, Debug)]
pub enum Artifact<'a> {
    /// A kernel lowered to `dialect`, with its code and host tables
    Lowered {
        dialect: Dialect,
        code: &'a str,
        meta: &'a ModelMeta,
    },
    /// A verified module and its host tables, for direct PTX
    Module(Module<'a>),
}

impl<'a> Artifact<'a> {
    /// The lowered artifact `gpu` is
    pub fn runnable(gpu: &'a RunnableGpu) -> Self {
        Self::Lowered {
            dialect: gpu.dialect(),
            code: gpu.code(),
            meta: gpu.meta(),
        }
    }
}

/// What a GPU run of an admitted artifact does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Runs {
    /// The plain breadth-first search
    Search,
    /// Random walks
    Walks,
}

impl Runs {
    /// The run that answers `search`, None where the GPU has none
    fn of(search: &Search) -> Option<Self> {
        match search {
            Search::Bfs => Some(Self::Search),
            Search::Simulate(_) | Search::Generate(_) => Some(Self::Walks),
            Search::Dfid { .. } | Search::Continue => None,
        }
    }
}

/// Most states an ordered trace walk keeps to find the failure TLC meets first, as many as
/// the CPU runner's trace search keeps by default. The walk holds every build it checks, so
/// without a bound a late failure in a large model could take all of the host's memory
const TRACE_LIMIT: NonZeroU64 = NonZeroU64::new(warpspec_trace::search::DEFAULT_LIMIT).unwrap();

/// A GPU run bound to the supervisor's request and to the model it was admitted for
#[derive(Debug)]
pub struct DeviceRequest<'m> {
    backend: Backend,
    claim: Request,
    admitted: Admitted<'m>,
    invariants: Vec<NonEmpty>,
    constraints: ConstraintNames,
    trace_limit: NonZeroU64,
}

impl<'m> DeviceRequest<'m> {
    /// Admits `claim` for the verified artifact `gpu`, before any kernel runs, as
    /// [`Self::new`] admits its metadata, on the one backend its dialect compiles on
    /// ([`Backend::of_dialect`]). A runner runs only the artifact whose dialect, code and
    /// metadata are this one's ([`Self::binds`])
    pub fn for_runnable(
        claim: Request,
        gpu: &'m RunnableGpu,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
    ) -> Result<Self, DeviceStop> {
        Self::admit(
            Backend::of_dialect(gpu.dialect()),
            claim,
            Admitted::Runnable(gpu),
            constraints,
            trace_limit,
            Runs::Search,
        )
    }

    /// Admits `claim` for CUDA through direct PTX, bound to the verified `module` and the
    /// host tables sealed from it, as [`Self::for_runnable`] binds a lowered kernel. A runner
    /// runs only that module with those tables ([`Self::binds`])
    pub fn for_module(
        claim: Request,
        module: Module<'m>,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
    ) -> Result<Self, DeviceStop> {
        Self::admit(
            Backend::Cuda(CudaCompiler::DirectPtx),
            claim,
            Admitted::Module(module),
            constraints,
            trace_limit,
            Runs::Search,
        )
    }

    /// Admits `claim` on `backend` for the model `meta`, before any kernel runs: the model
    /// must keep every check TLC makes, map its slots to TLC actions, name each invariant,
    /// carry the request's name, width and deadlock setting and make the temporal checks it
    /// asks for, and the request must be a breadth-first search. `trace_limit` bounds
    /// the states an ordered trace walk keeps. Metadata alone settles a device's report, but
    /// no GPU runner admits it: see [`Self::for_runnable`]
    pub fn new(
        backend: Backend,
        claim: Request,
        meta: &'m ModelMeta,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
    ) -> Result<Self, DeviceStop> {
        Self::admit(
            backend,
            claim,
            Admitted::Meta(meta),
            constraints,
            trace_limit,
            Runs::Search,
        )
    }

    // single owner of device request admission
    fn admit(
        backend: Backend,
        claim: Request,
        admitted: Admitted<'m>,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
        runs: Runs,
    ) -> Result<Self, DeviceStop> {
        use warpspec_abi::wire::claim::Encoding;
        let meta = admitted.meta();
        if let Some(module) = admitted.module() {
            let Encoding::Packed { artifact } = claim.encoding else {
                return Err(DeviceStop::Request(Mismatch::Model));
            };
            if module.origin() != Some((claim.startup, artifact)) {
                return Err(DeviceStop::Request(Mismatch::Model));
            }
        }
        check_model_checks(meta).map_err(|r| DeviceStop::Metadata(r.into()))?;
        // initial VIEW evaluation errors have no fault record the GPU can report
        if meta.view_init_error {
            return Err(DeviceStop::InitView);
        }
        // the ordered trace walk names each build's TLC action through this table
        if meta.tlc_action_ids.is_empty() {
            return Err(DeviceStop::Metadata(Metadata::NoSlots));
        }
        let invariants = meta
            .invariant_names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                NonEmpty::try_from(name.clone())
                    .map_err(|_| DeviceStop::Metadata(Metadata::UnnamedInvariant(i)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mismatch = (Runs::of(&claim.search) != Some(runs))
            .then(|| Mismatch::Search(claim.search.clone()))
            .or_else(|| (claim.model.as_str() != meta.name).then_some(Mismatch::Model))
            .or_else(|| {
                (claim.words.get() != meta.words as u64).then_some(Mismatch::Words {
                    request: claim.words.get(),
                    model: meta.words,
                })
            })
            .or_else(|| {
                (claim.deadlock != meta.check_deadlock).then_some(Mismatch::Deadlock {
                    request: claim.deadlock,
                    model: meta.check_deadlock,
                })
            })
            .or_else(|| {
                let live = meta.live_meta();
                // walks check no PROPERTY, not even one on the initial states or each step
                let checked = match runs {
                    Runs::Search => {
                        claim.liveness == live.is_some_and(|live| live.checks_temporal())
                    }
                    Runs::Walks => !claim.liveness && live.is_none(),
                };
                (!checked).then_some(Mismatch::Liveness)
            });
        if let Some(m) = mismatch {
            return Err(DeviceStop::Request(m));
        }
        Ok(Self {
            backend,
            claim,
            admitted,
            invariants,
            constraints,
            trace_limit,
        })
    }

    // walks on a lowered artifact, whose failures name no constraint
    fn for_walks(claim: Request, gpu: &'m RunnableGpu) -> Result<Self, DeviceStop> {
        Self::admit(
            Backend::of_dialect(gpu.dialect()),
            claim,
            Admitted::Runnable(gpu),
            ConstraintNames::default(),
            TRACE_LIMIT,
            Runs::Walks,
        )
    }

    fn module(&self) -> Option<&'m GpuModule<VerdictReady>> {
        self.admitted.module()
    }

    /// The backend the run uses
    pub fn backend(&self) -> Backend {
        self.backend
    }

    /// The supervisor's request every claim of this run binds to
    pub fn claim(&self) -> &Request {
        &self.claim
    }

    /// The model the run was admitted for
    pub fn meta(&self) -> &'m ModelMeta {
        self.admitted.meta()
    }

    /// Whether a runner may run `artifact` under this request: the request was admitted for
    /// a verified artifact of the same kind, and `artifact` has its dialect, kernel code and
    /// metadata, or its module and metadata. A request for metadata alone binds no artifact
    pub fn binds(&self, artifact: Artifact<'_>) -> Result<(), Mismatch> {
        let same = match (self.admitted, artifact) {
            (Admitted::Meta(_), _) => return Err(Mismatch::Unbound),
            (
                Admitted::Runnable(admitted),
                Artifact::Lowered {
                    dialect,
                    code,
                    meta,
                },
            ) => {
                admitted.dialect() == dialect && admitted.code() == code && admitted.meta() == meta
            }
            (Admitted::Module(admitted), Artifact::Module(handed)) => {
                admitted.module == handed.module && admitted.meta == handed.meta
            }
            (Admitted::Runnable(_), Artifact::Module(_))
            | (Admitted::Module(_), Artifact::Lowered { .. }) => false,
        };
        if same { Ok(()) } else { Err(Mismatch::Model) }
    }

    /// The most states an ordered trace walk keeps
    pub fn trace_limit(&self) -> NonZeroU64 {
        self.trace_limit
    }

    fn invariant(&self, index: usize) -> Result<Check, DeviceStop> {
        named(&self.invariants, index, Evidence::UnknownInvariant(index))
    }

    fn constraint(&self, index: u32) -> Result<Check, DeviceStop> {
        named(
            &self.constraints.state,
            index as usize,
            Evidence::UnnamedConstraint(index),
        )
    }

    fn action_constraint(&self, index: u32) -> Result<Check, DeviceStop> {
        named(
            &self.constraints.action,
            index as usize,
            Evidence::UnnamedActionConstraint(index),
        )
    }
}

impl<'m> Admitted<'m> {
    /// The verified module a runner runs, None for metadata alone
    fn module(self) -> Option<&'m GpuModule<VerdictReady>> {
        match self {
            Self::Meta(_) => None,
            Self::Runnable(gpu) => Some(gpu.module()),
            Self::Module(m) => Some(m.module),
        }
    }

    fn meta(self) -> &'m ModelMeta {
        match self {
            Self::Meta(meta) => meta,
            Self::Runnable(gpu) => gpu.meta(),
            Self::Module(m) => m.meta,
        }
    }
}

fn named(names: &[NonEmpty], index: usize, missing: Evidence) -> Result<Check, DeviceStop> {
    let name = names.get(index).ok_or(DeviceStop::Evidence(missing))?;
    let index = u32::try_from(index).map_err(|_| DeviceStop::Evidence(Evidence::Index))?;
    Ok(Check {
        index,
        name: name.clone(),
    })
}

/// The verified artifact a package supplies for one backend, lowered before any device is read
enum Artifacts {
    /// MSL, which the Metal runner compiles
    Metal(RunnableGpu),
    /// The sealed module direct PTX emits from
    Ptx(warpspec_cuda::Model),
    /// CUDA C++ for NVRTC, and the model sealed from it
    Nvrtc(RunnableGpu, warpspec_cuda::Model),
}

impl Artifacts {
    fn lower(target: Backend, package: &CompiledPackage) -> Result<Self, DeviceStop> {
        let runnable = |dialect| {
            package
                .runnable_gpu(dialect)
                .map_err(|b| DeviceStop::Lowering(Box::new(b)))
        };
        Ok(match target {
            Backend::Metal => Self::Metal(runnable(Dialect::Msl)?),
            Backend::Cuda(CudaCompiler::DirectPtx) => Self::Ptx(cuda::model(package)?),
            Backend::Cuda(CudaCompiler::Nvrtc) => {
                let gpu = runnable(Dialect::Cuda)?;
                let model = warpspec_cuda::Model::from_runnable(&gpu)
                    .map_err(|_| DeviceStop::Request(Mismatch::Model))?;
                Self::Nvrtc(gpu, model)
            }
        })
    }

    /// The search under `options` or the walks `claim` asks `target` for, admitted for this
    /// artifact of `package`
    fn admit(
        &self,
        target: Backend,
        package: &CompiledPackage,
        claim: Request,
        constraints: ConstraintNames,
        options: &SearchOptions,
    ) -> Result<Run<'_>, DeviceStop> {
        let runs = Runs::of(&claim.search)
            .ok_or_else(|| DeviceStop::Request(Mismatch::Search(claim.search.clone())))?;
        if !package.matches_request(&claim) {
            return Err(DeviceStop::Request(Mismatch::Model));
        }
        let admitted = match self {
            Self::Metal(gpu) | Self::Nvrtc(gpu, _) => Admitted::Runnable(gpu),
            Self::Ptx(model) => Admitted::Module(cuda::sealed(model)?),
        };
        let request = DeviceRequest::admit(
            target,
            claim,
            admitted,
            constraints,
            // preflight refuses --trace-limit until device search wires a user cap
            TRACE_LIMIT,
            runs,
        )?;
        Ok(match runs {
            Runs::Search => match options.refuses(request.meta()) {
                Some(why) => return Err(DeviceStop::Options(Box::new(why))),
                None => Run::Search(request),
            },
            Runs::Walks => Run::Walks(WalkRequest::admit(request)?),
        })
    }
}

/// A run admitted for the artifact it runs
enum Run<'m> {
    Search(DeviceRequest<'m>),
    Walks(WalkRequest<'m>),
}

/// Whether `target` would run `claim` under `options` on the package's artifact, as
/// [`run_package`] decides it before it reads any device
pub fn admit_package(
    target: Backend,
    package: &CompiledPackage,
    claim: Request,
    constraints: ConstraintNames,
    options: &SearchOptions,
) -> Result<(), DeviceStop> {
    Artifacts::lower(target, package)?
        .admit(target, package, claim, constraints, options)
        .map(drop)
}

/// Run only the verified artifact the package supplies for this target, on the GPU the CUDA
/// driver numbers `device`
pub fn run_package(
    (target, device): (Backend, usize),
    package: &CompiledPackage,
    claim: Request,
    constraints: ConstraintNames,
    options: &SearchOptions,
    toolchain: toolchain::Toolchain<'_, impl toolchain::KernelCache>,
) -> Result<DeviceExit, DeviceStop> {
    let artifacts = Artifacts::lower(target, package)?;
    let run = artifacts.admit(target, package, claim, constraints, options)?;
    match &artifacts {
        #[cfg(all(target_os = "macos", feature = "metal"))]
        Artifacts::Metal(gpu) => metal::with_pipelines(gpu, toolchain, |model| match &run {
            Run::Search(request) => metal::search(request, model, options),
            Run::Walks(request) => metal::walk(request, model),
        }),
        #[cfg(not(all(target_os = "macos", feature = "metal")))]
        Artifacts::Metal(gpu) => match &run {
            Run::Search(request) => metal::run(request, Some(gpu)),
            Run::Walks(request) => metal::walk(request, Some(gpu)),
        },
        Artifacts::Ptx(model) | Artifacts::Nvrtc(_, model) => match &run {
            Run::Search(request) => {
                let opts = options
                    .cuda(device, request.claim().deadlock)
                    .map_err(|why| DeviceStop::Options(Box::new(why)))?;
                cuda::run(request, model, &opts, toolchain)
            }
            Run::Walks(request) => cuda::walk(request, model, device, toolchain),
        },
    }
}

/// What a build that ran nothing compiled
#[derive(Clone, Debug)]
pub enum Built {
    Metal(metal::Built),
    Cuda(cuda::Built),
}

/// Compiles the kernels [`run_package`] would run for this target, for `place` where CUDA
/// compiles ahead of the GPU, and runs none of them
pub fn build_package(
    (target, place): (Backend, BuildFor),
    package: &CompiledPackage,
    claim: Request,
    constraints: ConstraintNames,
    options: &SearchOptions,
    toolchain: toolchain::Toolchain<'_, impl toolchain::KernelCache>,
) -> Result<Built, DeviceStop> {
    let artifacts = Artifacts::lower(target, package)?;
    let run = artifacts.admit(target, package, claim, constraints, options)?;
    match &artifacts {
        #[cfg(all(target_os = "macos", feature = "metal"))]
        Artifacts::Metal(gpu) => metal::with_pipelines(gpu, toolchain, |model| match &run {
            Run::Search(request) => metal::build_search(request, model, options),
            Run::Walks(request) => metal::build_walks(request, model),
        })
        .map(Built::Metal),
        #[cfg(not(all(target_os = "macos", feature = "metal")))]
        Artifacts::Metal(_) => Err(DeviceStop::Device(metal::UNAVAILABLE.into())),
        Artifacts::Ptx(model) | Artifacts::Nvrtc(_, model) => {
            let (request, program) = match &run {
                Run::Search(request) => {
                    let device = match place {
                        BuildFor::Device(device) => device,
                        BuildFor::Arch(_) => 0,
                    };
                    options
                        .cuda(device, request.claim().deadlock)
                        .map_err(|why| DeviceStop::Options(Box::new(why)))?;
                    (request, Program::Search)
                }
                Run::Walks(request) => (request.device(), Program::Simulate(request.rule())),
            };
            cuda::build_ahead(request, model, program, place, toolchain).map(Built::Cuda)
        }
    }
}
