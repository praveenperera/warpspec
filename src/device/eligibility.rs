//! Choose a device before search and keep its refusal separate from CPU selection
use super::{Path, execute};
use crate::{
    device::{Backend, CudaCompiler, DeviceStop, Metadata, Mismatch, run_package},
    report,
    request::{Backend as Selection, Cpu, CudaBackend},
    runner::canonical,
};
use serde::Serialize;
use std::time::Instant;
use warpspec_abi::wire::claim::{SearchExit, Stop as ClaimStop};
use warpspec_gen::pipeline::{
    self, CheckKind, CompileOptions, CompileRequest, CompileTarget, DeclineReason,
    lower::LowerError,
};
use warpspec_interp::{
    BoundClaim, CompiledRegisters, CompiledSeenStates, ReadyRun, Recorded, Stop,
};
use warpspec_lir::{
    Blocker,
    gpu::{Kind, SubjectKind},
};

#[derive(Serialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
enum Platform {
    Metal,
    Cuda,
}
#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Outcome {
    Refused,
    CpuFallback,
}
#[derive(Serialize)]
pub(crate) struct Decline {
    backend: Platform,
    outcome: Outcome,
    blockers: [Blocker; 1],
}

fn blocker(kind: Kind, why: impl ToString) -> Blocker {
    Blocker::new(kind, why.to_string(), "run with --cpu")
}

fn platform(cuda: Option<CudaBackend>) -> Platform {
    if cfg!(target_os = "macos") && cuda.is_none() {
        Platform::Metal
    } else {
        Platform::Cuda
    }
}

pub(super) fn mode(cuda: Option<CudaBackend>, why: &str, output: &mut report::Output) -> Stop {
    refuse(platform(cuda), blocker(Kind::Mode, why), output)
}

fn refuse(backend: Platform, why: Blocker, output: &mut report::Output) -> Stop {
    let stop = Stop::Unsupported(why.reason.clone());
    output.decline = Some(Decline {
        backend,
        outcome: Outcome::Refused,
        blockers: [why],
    });
    stop
}

pub(super) fn dispatch(
    ready: ReadyRun<'_, Recorded>,
    selection: Selection,
    bounded: bool,
    opts: CompileOptions,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let (cuda, forced) = match selection {
        Selection::Cpu(cpu) => return execute(ready, cpu, bounded, opts, output),
        Selection::Automatic {
            cpu: Cpu::Auto,
            cuda,
        } => (cuda, false),
        Selection::Automatic { cpu, .. } => return execute(ready, cpu, bounded, opts, output),
        Selection::Gpu { cuda } => (cuda, true),
    };
    let backend = platform(cuda);
    let target = match (backend, cuda) {
        (_, Some(CudaBackend::Oxide)) => {
            Err(blocker(Kind::Mode, "unsupported CUDA compiler: oxide")
                .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND"))
        }
        (Platform::Metal, _) => Ok(Backend::Metal),
        (Platform::Cuda, Some(CudaBackend::Nvrtc)) => Ok(Backend::Cuda(CudaCompiler::Nvrtc)),
        (Platform::Cuda, _) => Ok(Backend::Cuda(CudaCompiler::DirectPtx)),
    };
    match target.and_then(|target| attempt(&ready, target, bounded, opts, output)) {
        Ok(claim) => {
            let (run, verified) = ready.accept_claim(claim?)?;
            Ok(report::Completion::finished(run.finish(verified)?))
        }
        Err(why) if forced => Err(refuse(backend, why, output)),
        Err(why) => {
            output.decline = Some(Decline {
                backend,
                outcome: Outcome::CpuFallback,
                blockers: [why],
            });
            execute(ready, Cpu::Auto, bounded, opts, output)
        }
    }
}

fn unsupported(why: impl ToString) -> Blocker {
    blocker(Kind::UnsupportedConstruct, why)
}

fn compile_error(error: DeclineReason) -> Blocker {
    let kind = match &error {
        DeclineReason::UncompiledCheck {
            kind: CheckKind::Temporal,
            name,
        } => return blocker(Kind::Liveness, &error).about(SubjectKind::Property, name),
        DeclineReason::ResourceLimit { .. } | DeclineReason::LayoutLimit { .. } => Kind::Capacity,
        DeclineReason::UnsupportedEffect { .. } => Kind::CpuOnlyBuiltin,
        _ => Kind::UnsupportedConstruct,
    };
    blocker(kind, error)
}

// only declines may retry on CPU; a claim the supervisor rejects must stop
fn attempt<'a>(
    ready: &ReadyRun<'a, Recorded>,
    target: Backend,
    bounded: bool,
    opts: CompileOptions,
    output: &mut report::Output,
) -> Result<Result<BoundClaim<'a>, Stop>, Blocker> {
    if bounded {
        return Err(blocker(
            Kind::Mode,
            "fixed table capacity or parallel search",
        ));
    }
    let snapshot = ready.snapshot().map_err(unsupported)?.clone();
    let input = snapshot
        .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
        .map_err(unsupported)?;
    let package = match pipeline::compile(&input, opts) {
        Ok(package) => package,
        Err(LowerError::Declined(reason)) => return Err(compile_error(reason)),
        Err(LowerError::Internal(error)) => {
            return Ok(Err(Stop::Unsupported(format!("compiler defect: {error}"))));
        }
    };
    let model = package
        .lir()
        .ok_or_else(|| unsupported(Mismatch::Package))?;
    if model.meta.view {
        return Err(unsupported("GPU search does not support VIEW"));
    }
    let registers = ready
        .prove_unused()
        .ok_or_else(|| unsupported("finalizers need registers"))?;
    let seen = ready
        .prove_unused()
        .ok_or_else(|| unsupported("finalizers need seen states"))?;
    let bound = ready
        .bind_input(&input)
        .ok_or_else(|| unsupported("compiler input belongs to another run"))?;
    let words = model.meta.words;
    let request = ready
        .claim_request_words(&bound, words)
        .map_err(|e| unsupported(e.message()))?;
    let started = Instant::now();
    let exit = run_package(target, &package, request).map_err(device_error)?;
    if let SearchExit::Stopped(stop) = exit.claim().outcome() {
        let kind = match stop.reason {
            ClaimStop::Capacity { .. } | ClaimStop::Encoding { .. } => Kind::Capacity,
            ClaimStop::Internal { .. } => Kind::Device,
            ClaimStop::Refusal { .. } => Kind::UnsupportedConstruct,
        };
        return Err(blocker(
            kind,
            format!("GPU search stopped: {:?}", stop.reason),
        ));
    }
    let name = exit
        .device
        .clone()
        .ok_or_else(|| blocker(Kind::Device, "missing device name"))?;
    output.start_at(Path::Device(target, name), started);
    Ok(ready.bind_packed_claim(
        &bound,
        words,
        exit.into_claim(),
        CompiledRegisters::Unused(registers),
        CompiledSeenStates::Unused(seen),
        |state| canonical(package.layout(), &input.startup.tree, state),
    ))
}

fn device_error(error: DeviceStop) -> Blocker {
    let kind = match error {
        DeviceStop::Device(_) | DeviceStop::Driver(_) => Kind::Device,
        DeviceStop::Lowering(b) => return *b,
        DeviceStop::Load(_) => Kind::KernelCompile,
        DeviceStop::Memory(_) => Kind::Capacity,
        DeviceStop::Request(Mismatch::Liveness) => Kind::Liveness,
        DeviceStop::Metadata(Metadata::Checks(checks)) => return checks.into_blocker("GPU"),
        DeviceStop::Metadata(_)
        | DeviceStop::Request(_)
        | DeviceStop::Claim(_)
        | DeviceStop::Evidence(_) => Kind::UnsupportedConstruct,
    };
    blocker(kind, error)
}
