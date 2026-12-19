//! A compiled CUDA verdict is bound to the startup that requested it

#[path = "../src/device.rs"]
pub mod device;
#[path = "support/pipeline.rs"]
mod pipeline;

use device::{Backend, CudaCompiler, DeviceRequest, DeviceStop, Evidence, cuda};
use std::{fs, num::NonZeroU64};
use warpspec_abi::wire::claim::{Request, Search};
use warpspec_cuda::{CacheDir, Model, compile_direct, search::Options};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, EffectGrant, ProbePlatform,
};
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, Limits, RunConfig, StartupOutcome, Verdict, startup,
};

const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);
const RING: &str = "---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Safe == x < 2
Keep == x < 2
Step == x' < 2
====
";
const CFG: &str = "INIT Init\nNEXT Next\n";

fn options(model: &Model) -> Options {
    Options {
        device: 0,
        slots: 1024,
        max_slots: 1024,
        frontier: 128,
        max_frontier: 128,
        batch: 1,
        deadlock: model.meta().check_deadlock,
        fit_frontier: false,
        compact: None,
        spill: None,
        threads: 1,
        levels: false,
        progress: None,
        dense: false,
    }
}

fn request(model: &Model, compiler: CudaCompiler, claim: Request) -> DeviceRequest<'_> {
    DeviceRequest::new(
        Backend::Cuda(compiler),
        claim,
        model.meta(),
        Default::default(),
        NonZeroU64::new(100).unwrap(),
    )
    .unwrap()
}

#[test]
fn only_the_admitted_gpu_model_can_use_its_kernels() {
    let fixture = pipeline::Fixture::load("Ring", RING, CFG).unwrap();
    for target in [
        CompileRequest::probe(ProbePlatform::Gpu),
        CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)),
    ] {
        let package = fixture.compile(target, Default::default()).unwrap();
        assert!(matches!(
            cuda::model(&package, "Ring"),
            Err(DeviceStop::Evidence(Evidence::Ordered(_)))
        ));
    }
    let package = fixture.compile(GPU, Default::default()).unwrap();
    let model = cuda::model(&package, "Ring").unwrap();
    let other = cuda::model(&package, "Other").unwrap();
    let changed = pipeline::Fixture::load("Ring", &RING.replace("% 3", "% 4"), CFG)
        .unwrap()
        .compile(GPU, Default::default())
        .unwrap();
    let mixed = cuda::model(&changed, "Ring").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let cache = CacheDir::root(dir.path());
    let direct = compile_direct(&model, "sm_89", Some(&cache)).unwrap();
    assert!(direct.ptx().is_some());
    assert_ne!(
        direct.key(),
        compile_direct(&mixed, "sm_89", Some(&cache)).unwrap().key()
    );
    assert!(
        compile_direct(&model, "sm_89", Some(&cache))
            .unwrap()
            .cached()
    );
    assert_ne!(
        direct.key(),
        compile_direct(&other, "sm_89", Some(&cache)).unwrap().key()
    );
    for compiler in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
        let claim = Request {
            model: "Ring".to_string().try_into().unwrap(),
            words: NonZeroU64::MIN,
            deadlock: model.meta().check_deadlock,
            liveness: false,
            search: Search::Bfs,
        };
        let admitted = request(&model, compiler, claim);

        assert!(matches!(
            cuda::run(&admitted, &mixed, &options(&model), Some(&cache)),
            Err(DeviceStop::Evidence(Evidence::Ordered(_)))
        ));
        let mut opts = options(&model);
        opts.deadlock = !opts.deadlock;
        assert!(matches!(
            cuda::run(&admitted, &model, &opts, Some(&cache)),
            Err(DeviceStop::Request(device::Mismatch::Deadlock { .. }))
        ));
    }
}

#[test]
fn both_cuda_compilers_settle_only_complete_evidence() {
    if std::env::var_os("HOMEBASED_JOB_DIR").is_none() {
        eprintln!("CUDA requires a GPU queue job");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Ring.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(&spec, RING).unwrap();
    let cache = CacheDir::root(dir.path());
    for compiler in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
        for extra in [
            "",
            "INVARIANT Safe",
            "INVARIANT Safe\nCONSTRAINT Keep",
            "INVARIANT Safe\nACTION_CONSTRAINT Step",
        ] {
            fs::write(&cfg, format!("{CFG}{extra}\n")).unwrap();
            startup(
                &spec,
                &cfg,
                RunConfig::recorded(Default::default(), Limits::default()),
                |out| {
                    let StartupOutcome::Ready(ready) = out else {
                        panic!("expected search")
                    };
                    let snap = ready.snapshot().unwrap().clone();
                    let input = snap.compiler_input(GPU).unwrap();
                    let package = compiler::compile(&input, Default::default()).unwrap();
                    let bound = ready.bind_input(&input).unwrap();
                    let claim = ready.claim_request(&bound)?;
                    let model = cuda::model(&package, claim.model.as_str()).unwrap();
                    let admitted = request(&model, compiler, claim);
                    let result = cuda::run(&admitted, &model, &options(&model), Some(&cache));
                    if !extra.is_empty() {
                        assert!(
                            matches!(result, Err(DeviceStop::Evidence(Evidence::Trace(_)))),
                            "{compiler:?} {extra}: {result:?}"
                        );
                        return Ok(());
                    }
                    let exit = result.unwrap_or_else(|e| panic!("{compiler:?}: {e}"));
                    let bound_exit = ready.bind_claim(
                        &bound,
                        exit.into_claim(),
                        CompiledRegisters::Supplied(vec![]),
                        CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    )?;
                    let (searched, verified) = ready.accept_claim(bound_exit)?;
                    let report = searched.finish(verified)?.report;
                    assert_eq!(report.verdict, Verdict::Passed);
                    assert_eq!(
                        (
                            report.stats.generated,
                            report.stats.distinct,
                            report.stats.depth
                        ),
                        (4, 3, 3)
                    );
                    Ok(())
                },
            )
            .unwrap();
        }
    }
}
