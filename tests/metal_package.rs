//! A real spec compiled for the GPU, sealed as a Metal model, searched on Apple silicon and
//! settled through the one device boundary, whose claim the reference machine then verifies
//!
//! Each run goes startup → `pipeline::compile` (`CompileTarget::Gpu`) →
//! `CompiledPackage::runnable_gpu(.., Dialect::Msl)` → `warpspec_metal::Model::from_runnable`
//! → the Metal runner → `ReadyRun::accept_claim`. The expected counts are TLC's. A run the
//! device cannot settle gives a typed stop, never a pass or a partial answer, and a request
//! or model the runner was not admitted for is refused before a kernel compiles. Hosts without
//! Metal compile this file too and check that the runner stops there with a typed reason

// the boundary serves every backend's runner and tests, more than a host without Metal reads
#[allow(dead_code, unused_imports)]
#[path = "../src/device.rs"]
mod device;
#[path = "support/pipeline.rs"]
mod pipeline;

use std::num::NonZeroU64;

use device::{Backend, ConstraintNames, DeviceRequest, DeviceStop};
use pipeline::Fixture;
use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::{Request, Search};
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, CompiledPackage};
use warpspec_lir::{Dialect, RunnableGpu};

const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);

/// A three-state ring: TLC generates 4 states, 3 distinct, to depth 3 under `Inv`; `Small`
/// fails at `x = 2`, kept or, under `CONSTRAINT Keep`, pruned
const RING: &str = "---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 3
Small == x < 2
Keep == x < 2
====
";

const RING_PASS: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

fn package(name: &str, tla: &str, cfg: &str, request: CompileRequest) -> CompiledPackage {
    Fixture::load(name, tla, cfg)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn runnable(name: &str, tla: &str, cfg: &str) -> RunnableGpu {
    package(name, tla, cfg, GPU)
        .runnable_gpu(name, Dialect::Msl)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The supervisor's request for a breadth-first search of `gpu`, as startup would make it
fn claim_request(gpu: &RunnableGpu) -> Request {
    let meta = gpu.meta();
    Request {
        model: meta.name.clone().try_into().unwrap(),
        words: NonZeroU64::new(meta.words as u64).unwrap(),
        deadlock: meta.check_deadlock,
        liveness: false,
        search: Search::Bfs,
    }
}

fn constraints(state: &[&str]) -> ConstraintNames {
    ConstraintNames {
        state: state
            .iter()
            .map(|n| NonEmpty::try_from((*n).to_owned()).unwrap())
            .collect(),
        action: Vec::new(),
    }
}

fn trace_limit() -> NonZeroU64 {
    NonZeroU64::new(10_000).unwrap()
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
#[test]
fn a_host_without_metal_stops_with_a_typed_device_reason() {
    let gpu = runnable("Ring", RING, RING_PASS);
    let request = DeviceRequest::new(
        Backend::Metal,
        claim_request(&gpu),
        gpu.meta(),
        constraints(&[]),
        trace_limit(),
    )
    .unwrap();
    match device::metal::run(&request, &gpu) {
        Err(DeviceStop::Device(_)) => {}
        other => panic!("expected a device stop, got {other:?}"),
    }
}

#[cfg(all(target_os = "macos", feature = "metal"))]
mod metal {
    use std::path::Path;

    use warpspec_abi::CapacityKind;
    use warpspec_abi::search_counts::WorkerStop;
    use warpspec_abi::wire::claim::{
        BfsExit, EngineStop, ExitClaim, Progress, SearchExit, Stop as ClaimStop,
    };
    use warpspec_cachefile::CacheDir;
    use warpspec_gen::pipeline::{EffectGrant, ProbePlatform};
    use warpspec_interp::{
        CompiledRegisters, CompiledSeenStates, FinalReport, Limits, Options as InterpOptions,
        RunConfig, StartupOutcome, Verdict, startup,
    };
    use warpspec_lir::gpu::Kind;
    use warpspec_metal::Model;
    use warpspec_metal::bfs::MIN_SLOTS_LOG2;
    use warpspec_metal::runtime::ArchiveUse;

    use super::device::metal::{MetalRun, Options, run_reporting};
    use super::device::{CudaCompiler, Evidence, Mismatch};
    use super::*;

    /// One step from `x = 0` to a hundred states, more than a frontier of 64 holds
    const FAN: &str = "---- MODULE Fan ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \\in 0..99
====
";

    /// A two-state flip, a second passing program: TLC generates 3 states, 2 distinct, to
    /// depth 2
    const FLIP: &str = "---- MODULE Flip ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x \\in {0, 1}
====
";

    const RING_KEPT: &str = "INIT Init\nNEXT Next\nINVARIANT Small\n";
    const RING_PRUNED: &str = "INIT Init\nNEXT Next\nINVARIANT Small\nCONSTRAINT Keep\n";
    const FAN_CFG: &str = "INIT Init\nNEXT Next\n";

    /// What a run gave: the settled claim the reference machine verified into its report, or
    /// the typed stop, with how the binary archive served the search
    struct Checked {
        settled: Result<(ExitClaim, FinalReport), DeviceStop>,
        /// A stop as the canonical claim of a run with no answer
        stopped: Option<ExitClaim>,
        archive: Option<ArchiveUse>,
    }

    /// A small fixed table and frontier, which the ring and the fan's Init fit
    fn small() -> Options {
        Options::fixed(MIN_SLOTS_LOG2, 64)
    }

    /// Starts `tla` under `cfg`, compiles it for the GPU from the started run's own snapshot,
    /// searches it on Metal and has the reference machine verify the claim
    fn check(
        name: &str,
        tla: &str,
        cfg: &str,
        state_constraints: &[&str],
        opts: &Options,
        cache: Option<&Path>,
    ) -> Checked {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join(format!("{name}.tla"));
        let config = dir.path().join(format!("{name}.cfg"));
        std::fs::write(&spec, tla).unwrap();
        std::fs::write(&config, cfg).unwrap();
        startup(
            &spec,
            &config,
            RunConfig::recorded(InterpOptions::default(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("{name}: startup settled the check");
                };
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot.compiler_input(GPU).unwrap();
                let pkg = warpspec_gen::pipeline::compile(&input, Default::default())
                    .unwrap_or_else(|e| panic!("{name}: {e}"));
                let gpu = pkg.runnable_gpu(name, Dialect::Msl).unwrap();
                let mut model = Model::from_runnable(&gpu).unwrap();
                model.set_pipeline_cache(cache.map(CacheDir::root));
                let bound = ready.bind_input(&input).unwrap();
                let request = DeviceRequest::new(
                    Backend::Metal,
                    ready.claim_request(&bound)?,
                    model.meta(),
                    constraints(state_constraints),
                    trace_limit(),
                )
                .unwrap();
                let MetalRun { exit, archive } = run_reporting(&request, &model, opts);
                let exit = match exit {
                    Ok(exit) => exit,
                    Err(stop) => {
                        return Ok(Checked {
                            stopped: Some(stop.claim(&request).unwrap()),
                            settled: Err(stop),
                            archive,
                        });
                    }
                };
                let claim = exit.claim().clone();
                let registers = ready.prove_unused().map_or_else(
                    || CompiledRegisters::Supplied(vec![]),
                    CompiledRegisters::Unused,
                );
                let seen = CompiledSeenStates::Unused(ready.prove_unused().unwrap());
                let bound_claim = ready.bind_claim(&bound, exit.into_claim(), registers, seen)?;
                let (searched, verified) = ready.accept_claim(bound_claim)?;
                let report = searched.finish(verified)?;
                Ok(Checked {
                    settled: Ok((claim, report)),
                    stopped: None,
                    archive,
                })
            },
        )
        .unwrap_or_else(|stop| panic!("{name}: {stop:?}"))
    }

    fn verified(c: &Checked) -> &(ExitClaim, FinalReport) {
        match &c.settled {
            Ok(v) => v,
            Err(stop) => panic!("expected a verified claim, got {stop:?}"),
        }
    }

    /// The no-answer claim a stop gives: no totals, only its reason
    fn stop_reason(c: &Checked) -> &ClaimStop {
        match c.stopped.as_ref().map(ExitClaim::outcome) {
            Some(SearchExit::Stopped(EngineStop {
                reason,
                progress: Progress::Unavailable,
            })) => reason,
            other => panic!("expected a stopped claim, got {other:?}"),
        }
    }

    fn assert_counts(report: &FinalReport, generated: u64, distinct: u64, depth: u64) {
        let s = &report.report.stats;
        assert_eq!(
            (s.generated, s.distinct, s.depth),
            (generated, distinct, depth),
            "generated, distinct, depth"
        );
    }

    #[test]
    fn a_passing_ring_claims_tlc_totals_the_reference_machine_accepts() {
        let c = check("Ring", RING, RING_PASS, &[], &small(), None);
        let (claim, report) = verified(&c);
        assert_eq!(
            claim.outcome(),
            &SearchExit::Bfs(BfsExit::Finished {
                totals: WorkerStop {
                    initial: 1,
                    generated: 4,
                    distinct: 3,
                    queue: 0,
                    diameter: 3,
                },
                roots: 1,
            })
        );
        assert_eq!(report.report.verdict, Verdict::Passed);
        // TLC: 4 states generated, 3 distinct states found, depth 3
        assert_counts(report, 4, 3, 3);
        assert_eq!(c.archive, Some(ArchiveUse::Off));
    }

    /// TLC fails `Small` at `x = 2` after 3 generated and 3 distinct states, depth 3. The
    /// Metal tracer has no ordered build records to settle that with, so the run stops with
    /// typed evidence rather than guess which failure TLC meets first
    #[test]
    fn a_kept_violation_stops_without_ordered_build_evidence() {
        let c = check("Ring", RING, RING_KEPT, &[], &small(), None);
        match &c.settled {
            Err(DeviceStop::Evidence(Evidence::Trace(_))) => {}
            Err(other) => panic!("expected missing ordered evidence, got {other:?}"),
            Ok((claim, _)) => panic!("expected a stop, got the claim {claim:?}"),
        }
        assert!(matches!(stop_reason(&c), ClaimStop::Refusal { .. }));
        assert!(matches!(c.archive, Some(ArchiveUse::Off)));
    }

    /// TLC fails `Small` on the pruned successor `x = 2` after 3 generated and 2 distinct
    /// states, depth 2; as for a kept failure, the run stops with typed evidence
    #[test]
    fn a_pruned_violation_stops_without_ordered_build_evidence() {
        let c = check("Ring", RING, RING_PRUNED, &["Keep"], &small(), None);
        match &c.settled {
            Err(DeviceStop::Evidence(Evidence::Trace(_))) => {}
            Err(other) => panic!("expected missing ordered evidence, got {other:?}"),
            Ok((claim, _)) => panic!("expected a stop, got the claim {claim:?}"),
        }
        assert!(matches!(stop_reason(&c), ClaimStop::Refusal { .. }));
    }

    /// A full frontier claims a capacity stop with no totals, and the counts it reached only
    /// as a diagnostic; TLC's answer for the fan is a pass, which no stop may claim
    #[test]
    fn a_full_frontier_claims_a_capacity_stop_and_no_answer() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("Fan.tla");
        let config = dir.path().join("Fan.cfg");
        std::fs::write(&spec, FAN).unwrap();
        std::fs::write(&config, FAN_CFG).unwrap();
        let (claim, progress) = startup(
            &spec,
            &config,
            RunConfig::recorded(InterpOptions::default(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("Fan: startup settled the check");
                };
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot.compiler_input(GPU).unwrap();
                let pkg = warpspec_gen::pipeline::compile(&input, Default::default()).unwrap();
                let model =
                    Model::from_runnable(&pkg.runnable_gpu("Fan", Dialect::Msl).unwrap()).unwrap();
                let bound = ready.bind_input(&input).unwrap();
                let request = DeviceRequest::new(
                    Backend::Metal,
                    ready.claim_request(&bound)?,
                    model.meta(),
                    constraints(&[]),
                    trace_limit(),
                )
                .unwrap();
                let exit = run_reporting(&request, &model, &small()).exit.unwrap();
                Ok((exit.claim().clone(), exit.progress().copied()))
            },
        )
        .unwrap();
        assert_eq!(
            claim.outcome(),
            &SearchExit::Stopped(EngineStop {
                reason: ClaimStop::Capacity {
                    limit: CapacityKind::FrontierFull,
                },
                progress: Progress::Unavailable,
            })
        );
        // the seed level's one state, read only as a diagnostic
        assert_eq!(progress.expect("partial counts").diagnostic().init, 1);
    }

    /// Options the Metal table cannot take stop the run with a typed memory stop before it
    /// compiles a kernel
    #[test]
    fn options_the_device_cannot_take_are_a_typed_stop() {
        let mut opts = small();
        opts.slots_log2 = MIN_SLOTS_LOG2 - 1;
        let c = check("Ring", RING, RING_PASS, &[], &opts, None);
        assert!(
            matches!(c.settled, Err(DeviceStop::Memory(_))),
            "{:?}",
            c.settled.err()
        );
        assert!(matches!(stop_reason(&c), ClaimStop::Internal { .. }));
        assert_eq!(c.archive, None);
    }

    #[test]
    fn cpu_probe_and_cuda_artifacts_never_become_metal_models() {
        let cpu = package(
            "Ring",
            RING,
            RING_PASS,
            CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime)),
        );
        assert_eq!(
            cpu.runnable_gpu("Ring", Dialect::Msl).unwrap_err().kind,
            Kind::UnsupportedConstruct
        );
        let probe = package(
            "Ring",
            RING,
            RING_PASS,
            CompileRequest::probe(ProbePlatform::Gpu),
        );
        assert!(probe.lir().is_none());
        assert_eq!(
            probe.runnable_gpu("Ring", Dialect::Msl).unwrap_err().kind,
            Kind::UnsupportedConstruct
        );
        let cuda = package("Ring", RING, RING_PASS, GPU)
            .runnable_gpu("Ring", Dialect::Cuda)
            .unwrap();
        let mismatch = Model::from_runnable(&cuda).unwrap_err();
        assert_eq!(
            (mismatch.expected, mismatch.actual),
            (Dialect::Msl, Dialect::Cuda)
        );
    }

    /// A request admitted for CUDA, for another model's metadata, or a model no compiler
    /// verified is refused before any kernel compiles
    #[test]
    fn a_mismatched_request_is_refused_before_any_kernel_runs() {
        let ring = runnable("Ring", RING, RING_PASS);
        let fan = runnable("Fan", FAN, FAN_CFG);
        let model = Model::from_runnable(&ring).unwrap();

        let cuda = DeviceRequest::new(
            Backend::Cuda(CudaCompiler::DirectPtx),
            claim_request(&ring),
            ring.meta(),
            constraints(&[]),
            trace_limit(),
        )
        .unwrap();
        let run = run_reporting(&cuda, &model, &small());
        assert!(
            matches!(
                run.exit,
                Err(DeviceStop::Request(Mismatch::Backend {
                    request: Backend::Cuda(CudaCompiler::DirectPtx),
                    runner: Backend::Metal,
                }))
            ),
            "{:?}",
            run.exit
        );
        assert_eq!(run.archive, None);
        let nvrtc = DeviceRequest::new(
            Backend::Cuda(CudaCompiler::Nvrtc),
            claim_request(&ring),
            ring.meta(),
            constraints(&[]),
            trace_limit(),
        )
        .unwrap();
        let run = run_reporting(&nvrtc, &model, &small());
        assert!(
            matches!(
                run.exit,
                Err(DeviceStop::Request(Mismatch::Backend {
                    request: Backend::Cuda(CudaCompiler::Nvrtc),
                    runner: Backend::Metal,
                }))
            ),
            "{:?}",
            run.exit
        );
        assert_eq!(run.archive, None);

        let other = DeviceRequest::new(
            Backend::Metal,
            claim_request(&fan),
            fan.meta(),
            constraints(&[]),
            trace_limit(),
        )
        .unwrap();
        let run = run_reporting(&other, &model, &small());
        assert!(
            matches!(run.exit, Err(DeviceStop::Request(Mismatch::Model))),
            "{:?}",
            run.exit
        );
        assert_eq!(run.archive, None);

        let golden = Model::golden_ewd998(3).unwrap();
        let unverified = DeviceRequest::new(
            Backend::Metal,
            Request {
                model: golden.meta().name.clone().try_into().unwrap(),
                words: NonZeroU64::new(1).unwrap(),
                deadlock: golden.meta().check_deadlock,
                liveness: false,
                search: Search::Bfs,
            },
            golden.meta(),
            constraints(&[]),
            trace_limit(),
        )
        .unwrap();
        let run = run_reporting(&unverified, &golden, &small());
        assert!(
            matches!(run.exit, Err(DeviceStop::Request(Mismatch::Model))),
            "{:?}",
            run.exit
        );
        assert_eq!(run.archive, None);
    }

    /// The same sealed model loads every pipeline from the archive its first run stored, with
    /// the same verified claim; another model's program never reads that archive
    #[test]
    fn a_repeated_run_reuses_its_pipeline_archive_and_another_model_does_not() {
        let cache = tempfile::tempdir().unwrap();
        let first = check("Ring", RING, RING_PASS, &[], &small(), Some(cache.path()));
        let second = check("Ring", RING, RING_PASS, &[], &small(), Some(cache.path()));
        let other = check("Flip", FLIP, RING_PASS, &[], &small(), Some(cache.path()));

        match first.archive {
            Some(ArchiveUse::On {
                loaded: false,
                hits: 0,
                misses,
                stored: true,
            }) if misses > 0 => {}
            other => panic!("a cold first run, got {other:?}"),
        }
        match second.archive {
            Some(ArchiveUse::On {
                loaded: true,
                hits,
                misses: 0,
                ..
            }) if hits > 0 => {}
            other => panic!("a warm second run, got {other:?}"),
        }
        // each startup names its run afresh, so only the outcomes compare
        assert_eq!(verified(&first).0.outcome(), verified(&second).0.outcome());
        assert_counts(&verified(&second).1, 4, 3, 3);

        // TLC: 3 states generated, 2 distinct states found, depth 2
        assert_counts(&verified(&other).1, 3, 2, 2);
        match other.archive {
            Some(ArchiveUse::On {
                loaded: false,
                hits: 0,
                ..
            }) => {}
            other => panic!("a separate archive for another model, got {other:?}"),
        }
    }
}
