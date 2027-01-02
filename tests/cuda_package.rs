//! A compiled CUDA verdict is bound to the startup that requested it
//!
//! Direct PTX binds the verified module and the host tables sealed from it, NVRTC the CUDA C++
//! artifact lowered from it, and the runner refuses any other model, compiler or options before
//! a kernel compiles; those refusals run on every host. The searches run on an NVIDIA GPU
//! only, so they are ignored by default and run through the GPU queue with `--ignored`: each
//! compiler settles TLC's verdict, counts and counterexample, which the reference machine
//! verifies

#[path = "../src/device.rs"]
pub mod device;
#[path = "support/pipeline.rs"]
mod pipeline;
#[path = "support/toolchain.rs"]
mod toolchain;

use device::{
    Backend, ConstraintNames, CudaCompiler, DeviceRequest, DeviceStop, Mismatch, Runner, cuda,
};
use std::{fs, num::NonZeroU64};
use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::{BfsExit, Request, Search, SearchExit};
use warpspec_cuda::{CacheDir, Model, compile_direct, search::Options};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, FinalReport, Limits, RunConfig, StartupOutcome, Verdict,
    startup,
};
use warpspec_lir::{Dialect, RunnableGpu};

const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);

/// A three-state ring: TLC passes it with 4 generated, 3 distinct states, depth 3, and fails
/// `Safe` at `x = 2`, kept or pruned by `Keep` or `Step`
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

fn names(names: &[&str]) -> Vec<NonEmpty> {
    names
        .iter()
        .map(|n| NonEmpty::try_from((*n).to_owned()).unwrap())
        .collect()
}

fn trace_limit() -> NonZeroU64 {
    NonZeroU64::new(100).unwrap()
}

/// The artifact one compiler runs, sealed from a package compiled for a GPU verdict
struct Sealed {
    model: Model,
    /// The lowered CUDA C++ NVRTC compiles, None for direct PTX
    runnable: Option<RunnableGpu>,
}

impl Sealed {
    fn new(package: &CompiledPackage, compiler: CudaCompiler) -> Self {
        match compiler {
            CudaCompiler::DirectPtx => Self {
                model: cuda::model(package).unwrap(),
                runnable: None,
            },
            CudaCompiler::Nvrtc => {
                let runnable = package.runnable_gpu(Dialect::Cuda).unwrap();
                Self {
                    model: Model::from_runnable(&runnable).unwrap(),
                    runnable: Some(runnable),
                }
            }
        }
    }

    /// `claim` admitted for this artifact, as startup would admit it
    fn request(&self, claim: Request, constraints: ConstraintNames) -> DeviceRequest<'_> {
        match &self.runnable {
            None => DeviceRequest::for_module(
                claim,
                cuda::sealed(&self.model).unwrap(),
                constraints,
                trace_limit(),
            ),
            Some(gpu) => DeviceRequest::for_runnable(claim, gpu, constraints, trace_limit()),
        }
        .unwrap()
    }
}

fn claim(model: &Model) -> Request {
    let (startup, artifact) = model.module().unwrap().origin().unwrap();
    Request {
        startup,
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Packed { artifact },
        model: model.meta().name.clone().try_into().unwrap(),
        words: NonZeroU64::MIN,
        deadlock: model.meta().check_deadlock,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    }
}

fn refused(exit: Result<device::DeviceExit, DeviceStop>) -> Mismatch {
    match exit {
        Err(DeviceStop::Request(m)) => m,
        other => panic!("expected a refused request, got {other:?}"),
    }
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
            cuda::model(&package),
            Err(DeviceStop::Request(Mismatch::Package))
        ));
    }
    let package = fixture.compile(GPU, Default::default()).unwrap();
    let model = cuda::model(&package).unwrap();
    let other = Model::from_module(package.gpu_module().unwrap(), "Other").unwrap();
    let changed = pipeline::Fixture::load("Ring", &RING.replace("% 3", "% 4"), CFG)
        .unwrap()
        .compile(GPU, Default::default())
        .unwrap();
    let mixed = cuda::model(&changed).unwrap();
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
        let sealed = Sealed::new(&package, compiler);
        let admitted = sealed.request(claim(&model), Default::default());
        assert_eq!(admitted.backend(), Backend::Cuda(compiler));
        // other kernels, and the same module under another name, are another model
        for handed in [&mixed, &other] {
            assert_eq!(
                refused(cuda::run(
                    &admitted,
                    handed,
                    &options(handed),
                    toolchain::installed(Some(&cache))
                )),
                Mismatch::Model,
                "{compiler:?}"
            );
        }
        let mut opts = options(&model);
        opts.deadlock = !opts.deadlock;
        assert_eq!(
            refused(cuda::run(
                &admitted,
                &sealed.model,
                &opts,
                toolchain::installed(Some(&cache))
            )),
            Mismatch::Deadlock {
                request: model.meta().check_deadlock,
                model: !model.meta().check_deadlock,
            }
        );
    }
    // an MSL artifact admits a Metal request, which the CUDA runner refuses
    let msl = package.runnable_gpu(Dialect::Msl).unwrap();
    let metal = DeviceRequest::for_runnable(claim(&model), &msl, Default::default(), trace_limit())
        .unwrap();
    assert_eq!(metal.backend(), Backend::Metal);
    assert_eq!(
        refused(cuda::run(
            &metal,
            &model,
            &options(&model),
            toolchain::installed(Some(&cache))
        )),
        Mismatch::Backend {
            request: Backend::Metal,
            runner: Runner::Cuda,
        }
    );
}

/// What TLC gives for the ring under `extra`: its verdict, its counts and the `x` values of
/// its counterexample
struct Tlc {
    extra: &'static str,
    state: &'static [&'static str],
    action: &'static [&'static str],
    verdict: Verdict,
    counts: (u64, u64, u64),
    trace: &'static [&'static str],
}

/// Confirmed with TLC: a pass, and `Safe` failing at the kept `x = 2` and at `x = 2` pruned by
/// a `CONSTRAINT` or an `ACTION_CONSTRAINT`, each exit 12 with the trace `x = 0, 1, 2`
fn tlc() -> [Tlc; 4] {
    let safe = || Verdict::Violated {
        invariant: "Safe".into(),
    };
    let trace: &[&str] = &["x = 0", "x = 1", "x = 2"];
    [
        Tlc {
            extra: "",
            state: &[],
            action: &[],
            verdict: Verdict::Passed,
            counts: (4, 3, 3),
            trace: &[],
        },
        Tlc {
            extra: "INVARIANT Safe",
            state: &[],
            action: &[],
            verdict: safe(),
            counts: (3, 3, 3),
            trace,
        },
        Tlc {
            extra: "INVARIANT Safe\nCONSTRAINT Keep",
            state: &["Keep"],
            action: &[],
            verdict: safe(),
            counts: (3, 2, 2),
            trace,
        },
        Tlc {
            extra: "INVARIANT Safe\nACTION_CONSTRAINT Step",
            state: &[],
            action: &["Step"],
            verdict: safe(),
            counts: (3, 2, 2),
            trace,
        },
    ]
}

fn trace_states(report: &FinalReport) -> Vec<&str> {
    report.report.trace.as_ref().map_or_else(Vec::new, |t| {
        t.text.lines().filter(|l| l.starts_with("x = ")).collect()
    })
}

#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
fn both_cuda_compilers_settle_tlc_verdicts_and_traces() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Ring.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(&spec, RING).unwrap();
    let cache = CacheDir::root(dir.path());
    for compiler in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
        for case in tlc() {
            fs::write(&cfg, format!("{CFG}{}\n", case.extra)).unwrap();
            let report = startup(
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
                    let claim = ready.packed_request(&bound, &package)?;
                    let sealed = Sealed::new(&package, compiler);
                    let constraints = ConstraintNames {
                        state: names(case.state),
                        action: names(case.action),
                    };
                    let admitted = sealed.request(claim, constraints);
                    let exit = cuda::run(
                        &admitted,
                        &sealed.model,
                        &options(&sealed.model),
                        toolchain::installed(Some(&cache)),
                    )
                    .unwrap_or_else(|e| panic!("{compiler:?} {}: {e}", case.extra));
                    let failed = matches!(
                        exit.claim().outcome(),
                        SearchExit::Bfs(BfsExit::ExpansionFailure(_))
                    );
                    assert_eq!(
                        failed,
                        !case.trace.is_empty(),
                        "{compiler:?} {}",
                        case.extra
                    );
                    let bound_exit = ready.bind_packed_claim(
                        &bound,
                        &package,
                        exit.into_claim(),
                        CompiledRegisters::Supplied(vec![]),
                        CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                        Default::default(),
                    )?;
                    let (searched, verified) = ready.accept_claim(bound_exit)?;
                    searched.finish(verified)
                },
            )
            .unwrap_or_else(|e| panic!("{compiler:?} {}: {e:?}", case.extra));
            let label = format!("{compiler:?} {}", case.extra);
            assert_eq!(report.report.verdict, case.verdict, "{label}");
            let s = &report.report.stats;
            assert_eq!((s.generated, s.distinct, s.depth), case.counts, "{label}");
            assert_eq!(trace_states(&report), case.trace, "{label}");
        }
    }
}
