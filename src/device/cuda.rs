//! The CUDA runner: a verified model's plain breadth-first search on an NVIDIA GPU, settled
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

use super::{
    Artifact, Backend, CudaCompiler, DeviceExit, DeviceRequest, DeviceStop, GraphSize, Metadata,
    Mismatch, Module, PassEnd, Runner, WalkRequest, live_stop, settle_walks, settle_with,
};
use std::cell::Cell;
use warpspec_cuda::{
    self as cuda, CacheDir, Kernels, Model, ModelRefusal, Program,
    driver::Driver,
    live::{self, LiveKernels},
    nvrtc::Nvrtc,
    search::{self, Options},
    sim::Simulator,
    trace::Tracer,
};
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::Dialect;

/// The device every package runs on
const DEVICE: usize = 0;

/// Cache access for one CUDA build, held until the compiler has finished writing
pub trait KernelCache {
    /// Directory for the selected compiler
    fn directory(&self) -> &CacheDir;

    /// Release the build's hold and apply the cache policy after a write
    fn written(self);
}

impl KernelCache for &CacheDir {
    fn directory(&self) -> &CacheDir {
        self
    }

    fn written(self) {}
}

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
    opts: &Options,
    cache: Option<impl KernelCache>,
) -> Result<DeviceExit, DeviceStop> {
    let kernels = build(
        request,
        model,
        opts,
        cache.as_ref().map(KernelCache::directory),
    )?;
    // a pass that cannot compile leaves the model to the CPU before the search runs
    let live = request
        .meta()
        .live()
        .then(|| {
            build_live(
                model,
                opts.device,
                cache.as_ref().map(KernelCache::directory),
            )
        })
        .transpose()?;
    if let Some(cache) = cache
        && (kernels.cache_written() || live.as_ref().is_some_and(LiveKernels::cache_written))
    {
        cache.written();
    }
    settle_with(
        request,
        search::verdict(&kernels, opts),
        || Tracer::open(&kernels, opts.device).map(Box::new),
        |size| match &live {
            Some(live) => properties(live, size, opts),
            None => Err(DeviceStop::Request(Mismatch::Liveness)),
        },
    )
}

/// The liveness kernels of `model`, which are the PTX written from its sealed module whichever
/// compiler builds the search's
fn build_live(
    model: &Model,
    device: usize,
    cache: Option<&CacheDir>,
) -> Result<LiveKernels, DeviceStop> {
    let device = Driver::load()
        .and_then(|driver| driver.device(device))
        .map_err(|e| DeviceStop::Device(e.to_string()))?;
    live::compile_direct_live(model, &device.arch(), cache)
        .map_err(|e| DeviceStop::Load(e.to_string()))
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
    let ran = live::run_cuda(kernels, &sized).map_err(live_stop)?;
    Ok(match ran.verdict {
        live::Verdict::Holds => PassEnd::Holds,
        live::Verdict::Temporal { check, walk, .. } => PassEnd::Cycle { check, walk },
        live::Verdict::AtomError(e) => PassEnd::atom_error(&e.atom),
        live::Verdict::InitialViolated(property) => PassEnd::initial(&property),
        live::Verdict::Unordered(why) => PassEnd::unordered(&why),
        live::Verdict::Stopped(_) => PassEnd::Contradicted,
    })
}

/// Compiles the walks of `model` with exactly the request's compiler and settles them, compiling
/// the trace kernels only for a failing behavior
pub fn walk(
    request: &WalkRequest<'_>,
    model: &Model,
    cache: Option<impl KernelCache>,
) -> Result<DeviceExit, DeviceStop> {
    let grew = Cell::new(false);
    let load = |program| {
        let dir = cache.as_ref().map(KernelCache::directory);
        let kernels = compile(request.device(), model, program, DEVICE, dir)?;
        grew.set(grew.get() || kernels.cache_written());
        Ok(kernels)
    };
    let settled = load(Program::Simulate(request.rule())).and_then(|kernels| {
        let mut sim = Simulator::open(&kernels, DEVICE).map_err(DeviceStop::of_search)?;
        settle_walks(request, &mut sim, || {
            let kernels = load(Program::Search)?;
            Tracer::open(&kernels, DEVICE)
                .map(Box::new)
                .map_err(DeviceStop::of_search)
        })
    });
    if let Some(cache) = cache
        && grew.get()
    {
        cache.written();
    }
    settled
}

/// Compile or load the admitted search binary without starting a search
pub fn build(
    request: &DeviceRequest<'_>,
    model: &Model,
    opts: &Options,
    cache: Option<&CacheDir>,
) -> Result<Kernels, DeviceStop> {
    if opts.deadlock != request.claim().deadlock {
        return Err(DeviceStop::Request(Mismatch::Deadlock {
            request: request.claim().deadlock,
            model: opts.deadlock,
        }));
    }
    if opts.compact.is_some() || opts.spill.is_some() {
        return Err(DeviceStop::Request(Mismatch::Storage));
    }
    compile(request, model, Program::Search, opts.device, cache)
}

/// Compiles or loads `program` of the admitted model for device `index`
fn compile(
    request: &DeviceRequest<'_>,
    model: &Model,
    program: Program,
    index: usize,
    cache: Option<&CacheDir>,
) -> Result<Kernels, DeviceStop> {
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
    let device = Driver::load()
        .and_then(|driver| driver.device(index))
        .map_err(|e| DeviceStop::Device(e.to_string()))?;
    match compiler {
        CudaCompiler::DirectPtx => {
            cuda::compile::compile_direct_for_device(model, program, &device, cache)
        }
        CudaCompiler::Nvrtc => {
            let nvrtc = Nvrtc::for_device(&device).map_err(|e| DeviceStop::Load(e.to_string()))?;
            cuda::compile_program(&nvrtc, model, program, &device.arch(), cache)
        }
    }
    .map_err(|e| DeviceStop::Load(e.to_string()))
}
