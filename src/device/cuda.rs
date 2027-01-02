//! The CUDA runner: a verified model's breadth-first search on an NVIDIA GPU, settled
//! through [`super::settle_with`], and its random walks, settled through
//! [`super::settle_walks`]
//!
//! The runner takes a [`DeviceRequest`] bound to a verified artifact, a lowered CUDA C++
//! kernel for NVRTC ([`DeviceRequest::for_runnable`]) or a sealed module for direct PTX
//! ([`DeviceRequest::for_module`]), and the `warpspec_cuda::Model` sealed from that very
//! artifact, and refuses anything else before a kernel compiles. It compiles with exactly the
//! compiler the request admitted, runs `warpspec_cuda::search::verdict`, then
//! `warpspec_cuda::live` for a model with PROPERTIES, and hands the results to
//! [`super::settle_with`], which loads the ordered tracer only for an end the trace walk settles
//!
//! [`DeviceRequest`]: super::DeviceRequest
//! [`DeviceRequest::for_runnable`]: super::DeviceRequest::for_runnable
//! [`DeviceRequest::for_module`]: super::DeviceRequest::for_module

use super::toolchain::{Arch, BuildFor, BuildTarget, KernelCache, Toolchain};
use super::{
    Artifact, Backend, CudaCompiler, DeviceExit, DeviceRequest, DeviceStop, GraphSize, Metadata,
    Mismatch, Module, PassEnd, Runner, WalkRequest, live_stop, settle_walks, settle_with,
};
use std::{
    cell::Cell,
    path::PathBuf,
    time::{Duration, Instant},
};
use warpspec_cuda::{
    self as cuda, CacheDir, Kernels, Model, ModelRefusal, Program,
    compile::{CompileError, Compiler},
    live::{self, LiveKernels},
    search::{self, CompactOptions, Options},
    sim::Simulator,
    trace::Tracer,
};
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::Dialect;
use warpspec_lir::admission::Admitted;

/// The model of a package compiled for a GPU verdict, sealed from its verified module with
/// its own checks and root module name
pub fn model(package: &CompiledPackage) -> Result<Model, DeviceStop> {
    let module = package
        .gpu_module()
        .ok_or(DeviceStop::Request(Mismatch::Package))?;
    Model::from_module(module, package.name()).map_err(|refusal| {
        DeviceStop::Metadata(match refusal {
            ModelRefusal::Checks(r) => r.into(),
            ModelRefusal::NoSlots => Metadata::NoSlots,
        })
    })
}

/// The verified module and host tables `model` was sealed from, which direct PTX runs and
/// [`DeviceRequest::for_module`] binds
pub fn sealed(model: &Model) -> Result<Module<'_>, DeviceStop> {
    Ok(Module {
        module: model.module().ok_or(DeviceStop::Request(Mismatch::Model))?,
        meta: model.meta(),
    })
}

/// Compiles `model` with exactly the request's compiler and settles its search into the
/// canonical claim or a typed stop
pub fn run(
    request: &DeviceRequest<'_>,
    model: &Model,
    (opts, tier): (&Options, Option<&CompactOptions>),
    toolchain: Toolchain<'_, impl KernelCache>,
) -> Result<DeviceExit, DeviceStop> {
    let building = Instant::now();
    let kernels = build(request, model, opts, &toolchain)?;
    // a pass that cannot compile leaves the model to the CPU before the search runs
    let live = request
        .meta()
        .live()
        .then(|| {
            let target = BuildFor::Device(opts.device).open()?;
            build_live(model, &target, toolchain.directory())
        })
        .transpose()?;
    toolchain
        .finish(kernels.cache_written() || live.as_ref().is_some_and(LiveKernels::cache_written));
    let build = building.elapsed();
    let trace = Admitted::check(&kernels)?;
    settle_with(
        request,
        match tier {
            None => search::verdict(Admitted::check(&kernels)?, opts),
            Some(tier) => search::compact(Admitted::check(&kernels)?, opts, tier),
        },
        || Tracer::open(trace, opts.device).map(Box::new),
        |size| match &live {
            Some(live) => properties(live, size, opts),
            None => Err(DeviceStop::Request(Mismatch::Liveness)),
        },
    )
    .map(|exit| exit.built_in(build))
}

/// The liveness kernels of `model`, which are the PTX written from its sealed module whichever
/// compiler builds the search's
fn build_live(
    model: &Model,
    target: &BuildTarget,
    cache: Option<&CacheDir>,
) -> Result<LiveKernels, DeviceStop> {
    live::compile_direct_live(model, &target.arch().to_string(), cache).map_err(|e| uncompiled(&e))
}

/// Runs the liveness pass over the graph the model's search found
fn properties(
    kernels: &LiveKernels,
    size: GraphSize,
    opts: &Options,
) -> Result<PassEnd, DeviceStop> {
    let sized = live::Options {
        states: size.states,
        edges: size.edges,
        deadlock: opts.deadlock,
        device: opts.device,
    };
    let ran = live::run_cuda(Admitted::check(kernels)?, &sized).map_err(live_stop)?;
    Ok(ran.verdict.into())
}

/// Compiles the walks of `model` for device `device` with exactly the request's compiler and
/// settles them, compiling the trace kernels only for a failing behavior
pub fn walk(
    request: &WalkRequest<'_>,
    model: &Model,
    device: usize,
    toolchain: Toolchain<'_, impl KernelCache>,
) -> Result<DeviceExit, DeviceStop> {
    let grew = Cell::new(false);
    let load = |program| {
        let place = BuildFor::Device(device);
        let Compiled { kernels, .. } =
            compile(request.device(), model, program, place, &toolchain)?;
        grew.set(grew.get() || kernels.cache_written());
        Ok(kernels)
    };
    let building = Instant::now();
    let settled = load(Program::Simulate(request.rule())).and_then(|kernels| {
        let build = building.elapsed();
        let mut sim =
            Simulator::open(Admitted::check(&kernels)?, device).map_err(DeviceStop::of_search)?;
        settle_walks(request, &mut sim, || {
            let kernels = load(Program::Search)?;
            Tracer::open(Admitted::check(&kernels)?, device)
                .map(Box::new)
                .map_err(DeviceStop::of_search)
        })
        .map(|exit| exit.built_in(build))
    });
    toolchain.finish(grew.get());
    settled
}

/// Compile or load the admitted search binary without starting a search
pub fn build(
    request: &DeviceRequest<'_>,
    model: &Model,
    opts: &Options,
    toolchain: &Toolchain<'_, impl KernelCache>,
) -> Result<Kernels, DeviceStop> {
    if opts.deadlock != request.claim().deadlock {
        return Err(DeviceStop::Request(Mismatch::Deadlock {
            request: request.claim().deadlock,
            model: opts.deadlock,
        }));
    }
    let place = BuildFor::Device(opts.device);
    compile(request, model, Program::Search, place, toolchain).map(|c| c.kernels)
}

/// The kernels of a run that was only built, and where they are kept
#[derive(Clone, Debug)]
pub struct Built {
    pub arch: Arch,
    /// What compiled them, with the NVRTC library it was
    pub compiler: String,
    /// Whether the liveness pass's kernels are among them
    pub live: bool,
    /// The key they are cached under, in `directory` if anywhere
    pub key: String,
    pub directory: Option<PathBuf>,
    /// Whether every kernel came from the cache
    pub cached: bool,
    pub spent: Duration,
}

/// Compiles or loads what running `program` of the admitted model would, for `place`, and runs
/// none of it
pub fn build_ahead(
    request: &DeviceRequest<'_>,
    model: &Model,
    program: Program,
    place: BuildFor,
    toolchain: Toolchain<'_, impl KernelCache>,
) -> Result<Built, DeviceStop> {
    let Compiled {
        kernels,
        library,
        target,
    } = compile(request, model, program, place, &toolchain)?;
    let live = request
        .meta()
        .live()
        .then(|| build_live(model, &target, toolchain.directory()))
        .transpose()?;
    let live = live.as_ref();
    let built = Built {
        arch: target.arch(),
        compiler: match kernels.compiler() {
            compiler @ Compiler::DirectPtx => compiler.to_string(),
            compiler @ Compiler::Nvrtc(_) => format!("{compiler} ({library})"),
        },
        live: live.is_some(),
        key: kernels.key().to_owned(),
        directory: toolchain.directory().map(CacheDir::path),
        cached: kernels.cached() && live.is_none_or(LiveKernels::cached),
        spent: Duration::from_secs_f64(
            kernels.compile_s() + live.map_or(0.0, LiveKernels::compile_s),
        ),
    };
    toolchain.finish(kernels.cache_written() || live.is_some_and(LiveKernels::cache_written));
    Ok(built)
}

/// Kernels in hand for `target`, with the library that compiled them, empty for the built-in
/// emitter
struct Compiled {
    kernels: Kernels,
    library: String,
    target: BuildTarget,
}

/// Compiles or loads `program` of the admitted model for `place`, which is opened only once the
/// request binds
fn compile(
    request: &DeviceRequest<'_>,
    model: &Model,
    program: Program,
    place: BuildFor,
    toolchain: &Toolchain<'_, impl KernelCache>,
) -> Result<Compiled, DeviceStop> {
    let compiler = match request.backend() {
        Backend::Cuda(compiler) => compiler,
        other @ Backend::Metal => {
            return Err(DeviceStop::Request(Mismatch::Backend {
                request: other,
                runner: Runner::Cuda,
            }));
        }
    };
    let artifact = match compiler {
        CudaCompiler::DirectPtx => Artifact::Module(sealed(model)?),
        CudaCompiler::Nvrtc => Artifact::Lowered {
            dialect: Dialect::Cuda,
            code: model
                .try_cu()
                .map_err(|e| DeviceStop::Load(e.to_string()))?,
            meta: model.meta(),
        },
    };
    request.binds(artifact).map_err(DeviceStop::Request)?;
    let target = place.open()?;
    let arch = target.arch();
    let cache = toolchain.directory();
    let mut library = String::new();
    let kernels = match (compiler, &target) {
        (CudaCompiler::DirectPtx, BuildTarget::Device(device, _)) => {
            cuda::compile::compile_direct_for_device(model, program, device, cache)
        }
        (CudaCompiler::DirectPtx, BuildTarget::Arch(_)) => {
            cuda::compile::compile_direct_program(model, program, &arch.to_string(), cache)
        }
        (CudaCompiler::Nvrtc, _) => {
            let nvrtc = (toolchain.nvrtc)(arch).map_err(DeviceStop::Nvrtc)?;
            library = format!("{}, {}", nvrtc.path, nvrtc.source.name());
            cuda::compile_program(&nvrtc, model, program, &arch.to_string(), cache)
        }
    }
    .map_err(|e| uncompiled(&e))?;
    Ok(Compiled {
        kernels,
        library,
        target,
    })
}

fn uncompiled(error: &CompileError) -> DeviceStop {
    match error {
        CompileError::ArchTooOld { .. } | CompileError::UnsupportedArch { .. } => {
            DeviceStop::Arch(error.to_string())
        }
        CompileError::Compile { .. }
        | CompileError::Nvrtc(_)
        | CompileError::Driver(_)
        | CompileError::Direct(_)
        | CompileError::WideInteger { .. }
        | CompileError::IncompleteChecks(_) => DeviceStop::Load(error.to_string()),
    }
}
