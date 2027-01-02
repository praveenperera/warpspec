//! Compile the source and configuration together, keeping imports relative to the module

#[path = "../../../../tests/support/pipeline.rs"]
pub mod fixture;

use fixture::{CompileError, StartupError};
use std::path::Path;
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, CompiledPackage,
    EffectGrant, ProbePlatform,
};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
use warpspec_lir::{ProbeModule, VerifiedModule};

/// A recorded search may stop before or during compilation
#[derive(Debug)]
pub enum Failure {
    Startup(StartupError),
    Compile(CompileError),
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Startup(e) => e.fmt(f),
            Self::Compile(e) => e.fmt(f),
        }
    }
}

/// A CPU search that must keep all active checks
pub const VERDICT: CompileRequest =
    CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

/// Compile the original files, never a replacement when startup or lowering declines
pub fn compile(
    spec: &str,
    cfg: Option<&str>,
    request: CompileRequest,
    options: CompileOptions,
) -> Result<CompiledPackage, Failure> {
    compile_with(spec, cfg, None, request, Options::default(), options)
}

fn compile_with(
    spec: &str,
    cfg: Option<&str>,
    isolated_imports: Option<&[&str]>,
    request: CompileRequest,
    interp_options: Options,
    options: CompileOptions,
) -> Result<CompiledPackage, Failure> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let spec = root.join(spec).with_extension("tla");
    let cfg = cfg.map_or_else(
        || spec.with_extension("cfg"),
        |name| spec.with_file_name(name).with_extension("cfg"),
    );
    let (_staged, spec, cfg) = if let Some(imports) = isolated_imports {
        let tmp = tempfile::tempdir().expect("stage isolated imports");
        let src_dir = spec.parent().expect("spec directory");
        let spec_dst = tmp.path().join(spec.file_name().expect("spec filename"));
        let cfg_dst = tmp.path().join(cfg.file_name().expect("cfg filename"));
        std::fs::copy(&spec, &spec_dst).expect("copy spec");
        std::fs::copy(&cfg, &cfg_dst).expect("copy cfg");
        for extra in imports {
            std::fs::copy(src_dir.join(extra), tmp.path().join(extra))
                .expect("copy isolated import");
        }
        (Some(tmp), spec_dst, cfg_dst)
    } else {
        (None, spec, cfg)
    };
    let snapshot = startup(
        &spec,
        &cfg,
        RunConfig::recorded(interp_options, Limits::default()),
        |outcome| {
            let ready = match outcome {
                StartupOutcome::Ready(ready) => ready,
                StartupOutcome::Settled(report) => {
                    return Ok(Err(StartupError::Settled(Box::new(report))));
                }
            };
            Ok(ready
                .snapshot()
                .cloned()
                .map_err(|why| StartupError::Declined(why.clone())))
        },
    )
    .map_err(StartupError::Stopped)
    .flatten()
    .map_err(Failure::Startup)?;
    let input = snapshot
        .compiler_input(request)
        .map_err(CompileError::Input)
        .map_err(Failure::Compile)?;
    pipeline::compile(&input, options)
        .map_err(CompileError::Compile)
        .map_err(Failure::Compile)
}

/// The compiled artifact and slot names that catalog callers can use on any thread
pub struct CatalogPackage {
    artifact: CompiledArtifact,
    layout: CatalogLayout,
}

impl CatalogPackage {
    pub fn lir(&self) -> Option<&VerifiedModule> {
        match &self.artifact {
            CompiledArtifact::Verdict(module) => Some(module),
            CompiledArtifact::Probe(_) => None,
        }
    }

    pub fn layout(&self) -> &CatalogLayout {
        &self.layout
    }
}

/// The part of a catalog layout needed to name trace slots
pub struct CatalogLayout(Vec<String>);

impl CatalogLayout {
    pub fn slot_names(&self) -> &[String] {
        &self.0
    }
}

/// Compile the catalog model `name` for `request` and return its artifact and slot names
pub fn package(name: &str, request: CompileRequest) -> Result<CatalogPackage, Failure> {
    with_package(name, request, |package| CatalogPackage {
        artifact: package.artifact().clone(),
        layout: CatalogLayout(package.layout().slot_names().to_vec()),
    })
}

/// Compile the catalog model `name` and use the package on the compiling thread
pub fn with_package<T: Send>(
    name: &str,
    request: CompileRequest,
    use_package: impl FnOnce(&CompiledPackage) -> T + Send,
) -> Result<T, Failure> {
    let (spec, cfg) = files(name);
    let interp_options = Options {
        skip_liveness: matches!(
            name,
            "voting" | "german_control" | "german_data" | "german_cmp"
        ),
        ..Options::default()
    };
    let options = CompileOptions {
        int_bits: matches!(name, "ewd998_n4" | "ewd998big_n4" | "ewd998p5_n4").then_some(6),
        ..Default::default()
    };
    let compile = |isolated_imports| {
        compile_with(
            spec,
            cfg,
            isolated_imports,
            request,
            interp_options,
            options,
        )
        .map(|package| use_package(&package))
    };
    if name == "trace_hanoi" {
        // keep any local Java override for Bits out of the fixture, matching xtask's catalog
        let isolated_imports = Some(&["Hanoi.tla", "Bits.tla"][..]);
        // unrolled Hanoi specialization exceeds the default debug test-thread stack
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(32 << 20)
                .spawn_scoped(scope, || compile(isolated_imports))
                .expect("start Hanoi fixture compiler")
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        })
    } else {
        compile(None)
    }
}

/// A verified verdict module from the named source
pub fn module(name: &str) -> VerifiedModule {
    with_package(name, VERDICT, |package| {
        package.lir().expect("verdict request").clone()
    })
    .unwrap_or_else(|why| panic!("{name}: {why}"))
}

/// A probe compiled without permission to perform effects
pub fn probe(name: &str) -> ProbeModule {
    try_probe(name).unwrap_or_else(|why| panic!("{name}: {why}"))
}

/// Keep lowering errors separate so the catalog run can report all open models
pub fn try_probe(name: &str) -> Result<ProbeModule, Failure> {
    with_package(name, CompileRequest::probe(ProbePlatform::Cpu), |package| {
        let CompiledArtifact::Probe(module) = package.artifact() else {
            panic!("{name}: expected probe code")
        };
        module.clone()
    })
}

// the checked-in rustc models do not always share a name with their module or configuration
fn files(name: &str) -> (&'static str, Option<&'static str>) {
    let stem = match name {
        "inv_bound_kept" => "specs/regress/InvBoundKept",
        "ewd998_n3" => return ("specs/ewd998/EWD998", Some("EWD998_N3_safety")),
        "ewd998_n4" => return ("specs/ewd998/EWD998", Some("EWD998_N4_safety")),
        "ewd998big_n2" => return ("specs/ewd998/MC_EWD998_big", Some("MC_EWD998_big_N2")),
        "ewd998big_n4" => return ("specs/ewd998/MC_EWD998_big", Some("MC_EWD998_big_N4")),
        "ewd998p5_n4" => return ("specs/ewd998/MC_EWD998_big", Some("MC_EWD998_p5_N4")),
        "lm_c6" => "specs/lamport_mutex/MCLamportMutex",
        "lm_c7" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_c7")),
        "lm_c8" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_c8")),
        "lm_c9" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_c9")),
        "lm_c10" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_c10")),
        "lm_n4c3" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_n4_c3")),
        "lm_n4c4" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_n4_c4")),
        "lm_n4c5" => return ("specs/lamport_mutex/MCLamportMutex", Some("MC_n4_c5")),
        "pc_r2" => "specs/paxos_commit/PaxosCommit",
        "pc_a4" => return ("specs/paxos_commit/PaxosCommit", Some("PaxosCommit_a4")),
        "pc_r3" => return ("specs/paxos_commit/PaxosCommit", Some("PaxosCommit_rm3")),
        "kvs_small" => return ("specs/kvs/MCKVS", Some("MCKVSSafetySmall")),
        "kvs_medium" => return ("specs/kvs/MCKVS", Some("MCKVSSafetyMedium")),
        "kvs_large" => return ("specs/kvs/MCKVS", Some("MCKVSSafetyLarge")),
        "kvs_medium_nosym" => return ("specs/kvs/MCKVS", Some("MCKVSSafetyMediumNoSym")),
        "voting" => "specs/sym/Paxos/MCVoting",
        "german_control" => "specs/sym/GermanProtocol/MCGermanControl",
        "german_data" => "specs/sym/GermanProtocol/MCGermanData",
        "german_cmp" => "specs/sym/GermanProtocol/MCGermanCMPWithMutex",
        "trace_diehard" => "crates/gen/fixtures/examples/DieHard",
        "trace_mcdieharder" => "crates/gen/fixtures/examples/MCDieHarder",
        "trace_missionaries" => "crates/gen/fixtures/examples/MissionariesAndCannibals",
        "trace_deadlock" => "specs/regress/TraceDeadlock",
        "trace_rich" => "specs/regress/TraceRich",
        "trace_values" => "specs/regress/TraceValues",
        "trace_wideseq" => "specs/regress/TraceWideSeq",
        "trace_twoinv" => "specs/regress/TraceTwoInv",
        "continue_all" => "specs/regress/ContinueAll",
        "trace_overflow" => "specs/regress/TraceOverflow",
        "trace_familycut" => "specs/regress/FamilyCut",
        "trace_widedead" => "specs/regress/WideThenDead",
        "trace_initinv" => return ("specs/regress/WideThenDead", Some("WideThenDeadInit")),
        "trace_widenext" => return ("specs/regress/WideThenDead", Some("WideThenDeadNext")),
        "trace_deadinv" => "specs/regress/DeadBeforeInv",
        "trace_samelevel" => "specs/regress/SameLevel",
        "trace_invdepths" => "specs/regress/TraceInvDepths",
        "live_stayslow" => return ("specs/regress/LiveCounter", Some("LiveCounterStaysLow")),
        "live_weak" => return ("specs/regress/LiveStrong", Some("LiveWeak")),
        "live_idle" => "specs/regress/LiveIdle",
        "live_strong" => "specs/regress/LiveStrong",
        "live_unfair" => return ("specs/regress/LiveCounter", Some("LiveCounterUnfair")),
        "live_eachdone" => return ("specs/regress/LiveTerm", Some("LiveTermEachDone")),
        "live_loop" => "specs/regress/LiveLoop",
        "live_anglestutter" => return ("specs/regress/LiveReview", Some("LiveReviewAngleStutter")),
        "live_square_order" => "specs/regress/LiveSquareOrder",
        "live_source_atom" => "specs/regress/LiveSourceAtom",
        "live_counter" => "specs/regress/LiveCounter",
        "live_counter_action" => return ("specs/regress/LiveCounter", Some("LiveCounterAction")),
        "live_counter_init" => return ("specs/regress/LiveCounter", Some("LiveCounterInit")),
        "live_term" => "specs/regress/LiveTerm",
        "live_review_enabled" => return ("specs/regress/LiveReview", Some("LiveReviewEnabled")),
        "live_review_mixed" => return ("specs/regress/LiveReview", Some("LiveReviewMixed")),
        "live_strong_only" => return ("specs/regress/LiveStrong", Some("LiveStrongOnly")),
        "live_action_order" => "specs/regress/LiveActionOrder",
        "live_pure_order" => "specs/regress/LivePureOrder",
        "live_init_order" => "specs/regress/LiveInitOrder",
        "live_init_replay" => "specs/regress/LiveInitReplay",
        "live_init_prune_div" => "specs/regress/LiveInitPruneDiv",
        "live_safety_order" => "specs/regress/LiveSafetyOrder",
        "live_safety_order_dead" => {
            return ("specs/regress/LiveSafetyOrder", Some("LiveSafetyOrderDead"));
        }
        "live_fair_walk" => "specs/regress/LiveFairWalk",
        "live_ewd998_atd" => "crates/gen/fixtures/examples/AsyncTerminationDetection",
        "live_aba_asyn_byz" => "crates/gen/fixtures/examples/aba_asyn_byz",
        "trace_pruned" => "specs/regress/TracePruned",
        "trace_pruned_init" => return ("specs/regress/PrunedStart", Some("PrunedStartInv")),
        "pruned_unshown" => "specs/regress/PrunedUnshown",
        "pruned_kept_trace" => "specs/regress/PrunedKeptTrace",
        "trace_constraint_fault" => "specs/regress/TraceConstraintFault",
        "pruned_seq_prop" => "specs/regress/PrunedSeqProp",
        "init_prop_error" => "specs/regress/InitPropError",
        "init_prop_error_pruned" => {
            return ("specs/regress/InitPropError", Some("InitPropErrorPruned"));
        }
        "seq_cap_enabled" => "specs/regress/SeqCapEnabled",
        "pruned_seq_guard_fold" => {
            return ("specs/regress/PrunedSeqGuard", Some("PrunedSeqGuardFold"));
        }
        "pruned_seq_guard_fork" => {
            return ("specs/regress/PrunedSeqGuard", Some("PrunedSeqGuardFork"));
        }
        "pruned_seq_guard_elem" => {
            return ("specs/regress/PrunedSeqGuard", Some("PrunedSeqGuardElem"));
        }
        "spill_all_pruned" => "specs/regress/SpillAllPruned",
        "spill_full_pruned" => "specs/regress/SpillFullPruned",
        "view_init_error" => return ("specs/regress/ViewEvalError", Some("ViewEvalErrorInit")),
        "view_init_inv" => return ("specs/regress/ViewEvalError", Some("ViewEvalErrorInitInv")),
        "sym_sparse" => "specs/regress/SymSparse",
        "sym_wide_seq" => "specs/regress/SymWideSeq",
        "sym_wide_split" => "specs/regress/SymWideSplit",
        "trace_hanoi" => "crates/gen/fixtures/examples/MC",
        "init_order_gpu" => "crates/ptx/fixtures/InitOrderGpu",
        "init_order_pruned" => "crates/ptx/fixtures/InitOrderPruned",
        "pruning_fault" => "crates/ptx/fixtures/PruningFault",
        "pruned_wrap" => "crates/ptx/fixtures/PrunedWrap",
        "numbered_misfit" => "crates/ptx/fixtures/NumberedMisfit",
        "fork_violation" => "crates/ptx/fixtures/ForkViolation",
        "ordered_trace" => "crates/ptx/fixtures/OrderedTrace",
        _ => panic!("unknown model {name}"),
    };
    (stem, None)
}
