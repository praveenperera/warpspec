//! Shared CUDA test setup and the all-pruned initial-state fixture

#[path = "../../src/device.rs"]
pub mod device;
#[path = "../support/pipeline.rs"]
pub mod pipeline;

use device::CudaCompiler;
use warpspec_abi::wire::claim::UnkeyedInit;
use warpspec_cuda::{
    CacheDir, CompileError, Kernels, Model, Program, StepRule,
    compile::compile_direct_for_device,
    compile_program,
    driver::{Device, Driver},
    nvrtc::Nvrtc,
    search::{self, CompactOptions, Options, SpillConfig},
    trace::Tracer,
};
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget};
use warpspec_lir::admission::{Admitted, Refusal, Simulate};
use warpspec_lir::{GpuModule, ir::VisitOp, meta::InitCutoff, pruned::Decoder, verify};
use warpspec_trace::{Failure, InvKind, Val, reconstruct_first_invariant, render};

/// Require the first GPU assigned to the test process
pub fn device() -> Device {
    Driver::load().unwrap().device(0).expect("CUDA device 0")
}

/// Size the queues for the small test models
pub fn options(model: &Model) -> Options {
    Options {
        device: 0,
        slots: 1024,
        max_slots: 1024,
        frontier: 64,
        max_frontier: 64,
        batch: 1,
        deadlock: model.meta().check_deadlock,
        fit_frontier: false,
        levels: false,
        progress: None,
        dense: false,
    }
}

/// Compile using only the specified backend for the assigned device
pub fn compile(
    dev: &Device,
    backend: CudaCompiler,
    model: &Model,
    program: Program,
    cache: Option<&CacheDir>,
) -> Result<Kernels, CompileError> {
    match backend {
        CudaCompiler::DirectPtx => compile_direct_for_device(model, program, dev, cache),
        CudaCompiler::Nvrtc => compile_program(
            &Nvrtc::for_device(dev).map_err(CompileError::Nvrtc)?,
            model,
            program,
            &dev.arch(),
            cache,
        ),
    }
}

/// Run the verified SpillAllPruned model and return its display trace
pub fn initial(dev: &Device, backend: CudaCompiler) -> Result<serde_json::Value, CompileError> {
    let source = include_str!("../../specs/regress/SpillAllPruned.tla");
    let cfg = include_str!("../../specs/regress/SpillAllPruned.cfg");
    // give the generator one reachable parent to prove Next, then remove that
    // extra seed before verification so the device sees only the pruned Init
    let seed = source.replace("Init == x = 1", r"Init == x \in 0..1");
    let package = pipeline::Fixture::load("SpillAllPruned", &seed, cfg)
        .unwrap()
        .compile(
            CompileRequest::verdict(CompileTarget::Gpu),
            CompileOptions::default(),
        )
        .unwrap();
    let mut ir = package.lir().unwrap().clone().into_module();
    assert_eq!(ir.meta.init_generated, 2);
    assert_eq!(ir.meta.init_at, [0, 1]);
    assert_eq!(ir.meta.checks.pruned_codes().unwrap().init, [1]);
    ir.meta.init.clear();
    ir.meta.init_generated = 1;
    ir.meta.init_at = vec![0];
    let [UnkeyedInit::Pruned { at, state }] = ir.meta.unkeyed_init.as_mut_slice() else {
        panic!("the pruned Init state has no words")
    };
    assert_eq!((*at, state.as_slice()), (1, &[1][..]));
    *at = 0;
    let verified = verify(ir).unwrap();
    let decoder = Decoder::new(verified.module()).unwrap();
    let module = GpuModule::try_from(verified).unwrap();
    let model = Model::from_module(module, "SpillAllPruned").unwrap();
    let kernels = compile(dev, backend, &model, Program::Search, None)?;
    let simulation = compile(
        dev,
        backend,
        &model,
        Program::Simulate(StepRule::Successor),
        None,
    )?;
    assert_eq!(
        Admitted::<Simulate, _>::check(&simulation).unwrap_err(),
        Refusal::NoInitialState
    );
    let initial = model.meta().first_init_failure(&[], &[]).unwrap().unwrap();
    assert_eq!(
        initial.stop.init,
        Some(InitCutoff {
            generated: 1,
            distinct: 0
        })
    );
    assert_eq!(initial.stop.err, search::ERR_INVARIANT);
    let opts = options(&model);
    let dir = tempfile::tempdir().unwrap();
    let plain = search::verdict(Admitted::check(&kernels).unwrap(), &opts).unwrap();
    assert_eq!(plain.stop(), Some(initial.stop));
    for spill in [
        None,
        Some(SpillConfig {
            dir: dir.path().into(),
            ram: 1,
            threads: 1,
        }),
    ] {
        let tier = CompactOptions {
            buckets: 1024,
            spill,
        };
        let out = search::compact(Admitted::check(&kernels).unwrap(), &opts, &tier).unwrap();
        assert_eq!(out.stop(), Some(initial.stop));
    }
    let mut tracer = Tracer::open(Admitted::check(&kernels).unwrap(), 0).unwrap();
    let first = reconstruct_first_invariant(&mut tracer, &|code| code == 1, 10).unwrap();
    assert_eq!(first.code, initial.stop.inv);
    assert_eq!(first.path, warpspec_trace::pruned_init(0));
    let [VisitOp::Int(x)] = decoder.init_var(0, 0) else {
        panic!("missing pruned x")
    };
    assert_eq!(*x, 1);
    let Some(warpspec_abi::InvFailure::Violated(name)) = model.meta().inv_failure(first.code)
    else {
        panic!("expected a false invariant")
    };
    assert_eq!(name, "Inv");
    let failure = Failure::Invariant {
        code: first.code,
        name,
        kind: InvKind::Violated,
    };
    Ok(render(
        package.layout(),
        &first.path,
        &failure,
        Some(&[Val::Int(*x)]),
    )
    .unwrap()
    .json)
}
