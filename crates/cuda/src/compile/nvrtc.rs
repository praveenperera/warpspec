//! Kernels compiled from CUDA C++ with NVRTC

use std::time::Instant;

use warpspec_cachefile::CacheDir;
use warpspec_lir::gpu::IntegerLimit;
use warpspec_lir::{Dialect, kernel_constants};
use warpspec_trace::GENERATOR_CONTRACT_HASH;

use crate::compile::cache::Producer;
use crate::compile::error::CompileError;
use crate::compile::{Compiler, Kernels};
use crate::nvrtc::{Nvrtc, NvrtcError};
use crate::{Model, Program};

/// The widest integer NVRTC compiles here, the lowering's own limit for the code it gives it
pub(super) const NVRTC_LIMIT: IntegerLimit = Dialect::Cuda.integer_limit();

/// NVRTC's options for `arch`
pub fn options(arch: &str) -> Vec<String> {
    let mut o = vec![
        format!("--gpu-architecture={arch}"),
        "-std=c++17".to_string(),
    ];
    // the lowering writes __int128 for values wider than 64 bits, which NVRTC takes only
    // when asked
    if NVRTC_LIMIT == IntegerLimit::Bits128 {
        o.push("--device-int128".to_string());
    }
    o
}

/// Whether NVRTC, whose widest integers are `limit`, compiles `model`, refused before NVRTC
/// meets an `__int128` it would fail on with a log that reads like a fault in the model
pub(super) fn fits_nvrtc(model: &Model, limit: IntegerLimit) -> Result<(), CompileError> {
    let bits = model.meta().int_bits;
    if limit.holds(bits) {
        Ok(())
    } else {
        Err(CompileError::WideInteger { bits, limit })
    }
}

/// Whether `model` is complete and fits NVRTC's integer width `limit`, checked before
/// touching the cache or invoking NVRTC
pub(super) fn check_nvrtc_model(model: &Model, limit: IntegerLimit) -> Result<(), CompileError> {
    warpspec_gpu::check_model_checks(model.meta()).map_err(CompileError::IncompleteChecks)?;
    fits_nvrtc(model, limit)
}

/// The search kernels of `model` for `arch` (such as `sm_120`): from `cache`, a directory,
/// when it holds them, else compiled with `nvrtc` and stored there
pub fn compile(
    nvrtc: &Nvrtc,
    model: &Model,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    compile_program(nvrtc, model, Program::Search, arch, cache)
}

/// `compile`, for the kernels `program` names
pub fn compile_program(
    nvrtc: &Nvrtc,
    model: &Model,
    program: Program,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    check_nvrtc_model(model, NVRTC_LIMIT)?;
    let start = Instant::now();
    let version = format!("{}.{}", nvrtc.version.0, nvrtc.version.1);
    let meta = model.meta();
    let module = model.module().ok_or_else(|| CompileError::Compile {
        log: "missing verified module".into(),
    })?;
    let digest =
        warpspec_lir::wire::module_digest(module).map_err(|log| CompileError::Compile { log })?;
    let src = model
        .program_source(program)
        .map_err(|e| CompileError::Compile { log: e.to_string() })?;
    let opts = options(arch);
    let producer = Producer::Nvrtc {
        version: &version,
        options: &opts,
        source: &src,
    };
    let key = producer.key(
        arch,
        program,
        &meta.name,
        &digest,
        GENERATOR_CONTRACT_HASH,
        &kernel_constants(Dialect::Cuda),
    );
    let ((cubin, ptx), cache) = producer.cached(cache, &key, arch, || {
        // a target this NVRTC dropped fails here with what it does support, rather than as a
        // compile error that reads like a fault in the model; an NVRTC that cannot list its
        // targets leaves the check to the compile
        if let (Some(cap), Ok(supported)) = (capability(arch), nvrtc.supported_archs())
            && !supported.contains(&cap)
        {
            return Err(CompileError::UnsupportedArch {
                arch: arch.to_string(),
                nvrtc: version.clone(),
                supported,
            });
        }
        let out = nvrtc
            .compile(&src, &format!("{}.cu", model.meta().name), &opts)
            .map_err(|e| match e {
                NvrtcError::Compile { log } => CompileError::Compile { log },
                e => CompileError::Nvrtc(e),
            })?;
        Ok((out.cubin, out.ptx))
    })?;
    Ok(Kernels {
        model: model.clone(),
        program,
        arch: arch.to_string(),
        cubin,
        ptx,
        key,
        cache,
        compile_s: start.elapsed().as_secs_f64(),
        compiler: Compiler::Nvrtc(version),
    })
}

/// The compute capability a target names, such as 120 for `sm_120`, `compute_120` or
/// `sm_120a`
pub(super) fn capability(arch: &str) -> Option<u32> {
    let rest = arch
        .strip_prefix("sm_")
        .or_else(|| arch.strip_prefix("compute_"))?;
    let digits = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..digits].parse().ok()
}
