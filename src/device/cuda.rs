//! The CUDA runner: a verified model's plain breadth-first search on an NVIDIA GPU, settled
//! through [`super::settle_with`]
//!
//! The runner takes a [`DeviceRequest`] bound to a verified artifact, a lowered CUDA C++
//! kernel for NVRTC ([`DeviceRequest::for_runnable`]) or a sealed module for direct PTX
//! ([`DeviceRequest::for_module`]), and the `warpspec_cuda::Model` sealed from that very
//! artifact, and refuses anything else before a kernel compiles. It compiles with exactly the
//! compiler the request admitted, runs `warpspec_cuda::search::verdict` and hands the result to
//! [`super::settle_with`], which loads the ordered tracer only for an end the trace walk settles
//!
//! [`DeviceRequest`]: super::DeviceRequest
//! [`DeviceRequest::for_runnable`]: super::DeviceRequest::for_runnable
//! [`DeviceRequest::for_module`]: super::DeviceRequest::for_module

use super::{
    Artifact, Backend, CudaCompiler, DeviceExit, DeviceRequest, DeviceStop, Metadata, Mismatch,
    Module, Runner, settle_with,
};
use warpspec_cuda::{
    self as cuda, CacheDir, Model, ModelRefusal,
    driver::Driver,
    nvrtc::Nvrtc,
    search::{self, Options},
    trace::Tracer,
};
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_lir::Dialect;

/// The model of a package compiled for a GPU verdict, sealed from its verified module with
/// its own checks, named `name` in reports
pub fn model(package: &CompiledPackage, name: &str) -> Result<Model, DeviceStop> {
    let module = package
        .gpu_module()
        .ok_or(DeviceStop::Request(Mismatch::Package))?;
    Model::from_module(module, name).map_err(|refusal| {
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
    cache: Option<&CacheDir>,
) -> Result<DeviceExit, DeviceStop> {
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
    if request.claim().model.as_str() != model.meta().name {
        return Err(DeviceStop::Request(Mismatch::Model));
    }
    if opts.deadlock != request.claim().deadlock {
        return Err(DeviceStop::Request(Mismatch::Deadlock {
            request: request.claim().deadlock,
            model: opts.deadlock,
        }));
    }
    if model.meta().live() {
        return Err(DeviceStop::Request(Mismatch::Liveness));
    }
    if opts.compact.is_some() || opts.spill.is_some() {
        return Err(DeviceStop::Request(Mismatch::Storage));
    }
    let arch = Driver::load()
        .and_then(|driver| driver.device(opts.device))
        .map_err(|e| DeviceStop::Device(e.to_string()))?
        .arch();
    let kernels = match compiler {
        CudaCompiler::DirectPtx => cuda::compile_direct(model, &arch, cache),
        CudaCompiler::Nvrtc => {
            let nvrtc = Nvrtc::load().map_err(|e| DeviceStop::Load(e.to_string()))?;
            cuda::compile(&nvrtc, model, &arch, cache)
        }
    }
    .map_err(|e| DeviceStop::Load(e.to_string()))?;
    settle_with(request, search::verdict(&kernels, opts), || {
        Tracer::open(&kernels, opts.device).map(Box::new)
    })
}
