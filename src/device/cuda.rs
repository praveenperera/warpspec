//! Plain CUDA search and ordered replay for a single admitted model

use super::{Backend, CudaCompiler, DeviceExit, DeviceRequest, DeviceStop, Evidence, settle};
use warpspec_cuda::{
    self as cuda, CacheDir, Model,
    driver::Driver,
    nvrtc::Nvrtc,
    search::{self, Options, SearchError},
    trace::Tracer,
};
use warpspec_gen::pipeline::CompiledPackage;

/// Accept only a package compiled for a GPU verdict
pub fn model(package: &CompiledPackage, name: &str) -> Result<Model, DeviceStop> {
    let module = package
        .gpu_module()
        .ok_or(DeviceStop::Evidence(Evidence::Ordered(
            "CUDA needs a GPU verdict package",
        )))?;
    Ok(Model::from_module(module, name))
}

/// Compile with exactly the requested compiler and settle the search against the same model
pub fn run(
    request: &DeviceRequest<'_>,
    model: &Model,
    opts: &Options,
    cache: Option<&CacheDir>,
) -> Result<DeviceExit, DeviceStop> {
    let Backend::Cuda(compiler) = request.backend() else {
        return Err(DeviceStop::Evidence(Evidence::Ordered(
            "expected a CUDA request",
        )));
    };
    if !std::ptr::eq(request.meta(), model.meta())
        || request.claim().model.as_str() != model.meta().name
    {
        return Err(DeviceStop::Evidence(Evidence::Ordered(
            "CUDA request belongs to another model",
        )));
    }
    if opts.deadlock != request.claim().deadlock {
        return Err(DeviceStop::Request(super::Mismatch::Deadlock {
            request: request.claim().deadlock,
            model: opts.deadlock,
        }));
    }
    if opts.compact.is_some() || opts.spill.is_some() || model.meta().live() {
        return Err(DeviceStop::Evidence(Evidence::Ordered(
            "CUDA requires plain safety BFS",
        )));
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
    let mut tracer = Tracer::open(&kernels, opts.device).map_err(|e| match e {
        SearchError::Device(m) => DeviceStop::Device(m),
        SearchError::Load(m) => DeviceStop::Load(m),
        SearchError::Capacity(m) => DeviceStop::Memory(m),
        SearchError::Checks(r) => DeviceStop::Metadata(r.into()),
        SearchError::Init(e) => DeviceStop::Metadata(super::Metadata::Init(e)),
        SearchError::Inconsistent(i) => DeviceStop::Evidence(Evidence::Device(i)),
        SearchError::Stopped(m) | SearchError::CapacityLimit { message: m, .. } => {
            DeviceStop::Driver(m)
        }
    })?;
    settle(request, search::verdict(&kernels, opts), &mut tracer)
}
