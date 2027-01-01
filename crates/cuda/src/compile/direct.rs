//! Direct PTX kernels, assembled by the driver when a device is at hand

use std::time::Instant;

use warpspec_cachefile::CacheDir;
use warpspec_lir::gpu::Blocker;
use warpspec_ptx::Target;
use warpspec_trace::GENERATOR_CONTRACT_HASH;

use crate::compile::cache::Producer;
use crate::compile::error::CompileError;
use crate::compile::{Compiler, Kernels};
use crate::driver::Device;
use crate::{Model, Program};

/// Direct PTX compilation of [`Program::Search`] from a sealed [`Model`] without re-parsing
/// CUDA source
pub fn compile_direct(
    model: &Model,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    compile_direct_program(model, Program::Search, arch, cache)
}

/// Direct PTX compilation of `program` from a sealed [`Model`], keyed by its verified IR
/// rather than generated source
pub fn compile_direct_program(
    model: &Model,
    program: Program,
    arch: &str,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    direct(model, program, arch, None, cache)
}

/// Compile a binary for the device's real architecture with the driver's PTX compiler.
/// This does not load a module, allocate search buffers or launch a kernel
pub fn compile_direct_for_device(
    model: &Model,
    program: Program,
    device: &Device,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    direct(model, program, &device.arch(), Some(device), cache)
}

pub(super) fn direct(
    model: &Model,
    program: Program,
    arch: &str,
    device: Option<&Device>,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    let lir = model.module().ok_or_else(|| {
        CompileError::Direct(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the model has no sealed GPU module",
        ))
    })?;
    let start = Instant::now();
    let target = target(arch)?;
    let meta = model.meta();
    // validate the IR against the host metadata before touching the cache so a mismatched
    // module never receives cached kernels; a verdict module kept its pruned checks
    agrees(&lir.meta, meta).map_err(CompileError::Direct)?;
    let ir_digest = warpspec_lir::wire::module_digest(lir)
        .map_err(|why| CompileError::Direct(Blocker::construct(warpspec_ptx::BACKEND, why)))?;

    let driver = device
        .map(Device::compiler_version)
        .transpose()
        .map_err(CompileError::Driver)?;
    let producer = Producer::Direct { driver };
    let key = producer.key(
        arch,
        program,
        &meta.name,
        &ir_digest,
        GENERATOR_CONTRACT_HASH,
    );
    let ((cubin, ptx), cache) = producer.cached(cache, &key, arch, || {
        let ptx = match program {
            Program::Search => warpspec_ptx::emit(lir, target),
            Program::Simulate(rule) => warpspec_ptx::emit_simulation(lir, rule, target),
        }
        .map_err(CompileError::Direct)?;
        let cubin = device
            .map(|d| d.assemble(&ptx))
            .transpose()
            .map_err(CompileError::Driver)?;
        Ok((cubin, Some(ptx)))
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
        compiler: Compiler::DirectPtx,
    })
}

/// Whether the typed module agrees with the metadata the host runs it by:
/// the state's width, and the VIEW and `INIT_ERROR`, since the host stops after Init by the
/// metadata's, and the dense key's width, which sizes the bitmap the kernels set bits in
pub(super) fn agrees(
    ir: &warpspec_lir::ir::Meta,
    meta: &warpspec_lir::meta::ModelMeta,
) -> Result<(), Blocker> {
    let pruned = warpspec_gpu::check_model_checks(meta)
        .map_err(|refusal| refusal.into_blocker(warpspec_ptx::BACKEND))?;
    if ir.words != meta.words as u64 {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            format!(
                "the IR has {} words per state and the metadata {}",
                ir.words, meta.words
            ),
        ));
    }
    if (ir.view, ir.view_init_error()) != (meta.view, meta.view_init_error) {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the IR's VIEW and its metadata's disagree",
        ));
    }
    if ir.symmetry != meta.symmetry {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            "the IR's SYMMETRY and its metadata's disagree",
        ));
    }
    match pruned {
        None => {
            if ir.pruned_checks {
                return Err(Blocker::construct(
                    warpspec_ptx::BACKEND,
                    "the IR checks pruned states, but the metadata reports none",
                ));
            }
        }
        Some(codes) => {
            if !ir.pruned_checks || !ir.pruned_lowered {
                return Err(Blocker::construct(
                    warpspec_ptx::BACKEND,
                    "the metadata requires pruned-state checks, but the IR does not carry them",
                ));
            }
            if ir.pruned_property != codes.property
                || ir.pruned_truncated != codes.truncated
                || ir.init_pruned != codes.init
            {
                return Err(Blocker::construct(
                    warpspec_ptx::BACKEND,
                    "the IR's pruned-state codes and its metadata's disagree",
                ));
            }
        }
    }
    if ir.dense_key_bits != meta.dense_key_bits {
        return Err(Blocker::construct(
            warpspec_ptx::BACKEND,
            format!(
                "the IR's dense key has {} bits and the metadata's {}",
                ir.dense_key_bits, meta.dense_key_bits
            ),
        ));
    }
    Ok(())
}

/// The direct PTX emitter's target for `arch`, or [`CompileError::ArchTooOld`]
pub(crate) fn target(arch: &str) -> Result<Target, CompileError> {
    Target::parse(arch).ok_or_else(|| CompileError::ArchTooOld {
        arch: arch.to_string(),
    })
}
