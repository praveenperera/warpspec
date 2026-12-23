//! File-backed specs need their import directories as well as their configuration

use std::path::Path;
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, CompiledPackage,
    EffectGrant, ProbePlatform, lower::LowerError,
};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
use warpspec_lir::{Blocker, Dialect, Lowered, ProbeModule, VerifiedModule};

/// The CPU artifact is also the input to host tests of the two GPU emitters
pub const VERDICT: CompileRequest =
    CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

enum Case {
    Standard,
    IntBits(u32),
    SafetyOnly,
    Isolated(&'static [&'static str]),
}

/// Resolve the checked-in spec and configuration, not the generated Rust
fn sources(name: &str) -> (&'static str, &'static str, &'static str, Case) {
    use Case::{IntBits, Isolated, SafetyOnly, Standard};
    const REGRESS: &str = "specs/regress";
    const EXAMPLES: &str = "crates/gen/fixtures/examples";
    const PTX: &str = "crates/ptx/fixtures";
    const MUTEX: &str = "specs/lamport_mutex";
    const EWD: &str = "specs/ewd998";
    const PAXOS: &str = "specs/paxos_commit";
    const KVS: &str = "specs/kvs";
    const GERMAN: &str = "specs/sym/GermanProtocol";
    let paired = |dir, stem| (dir, stem, stem, Standard);
    match name {
        "ewd998_n3" => (EWD, "EWD998", "EWD998_N3_safety", Standard),
        "ewd998_n4" => (EWD, "EWD998", "EWD998_N4_safety", IntBits(6)),
        "ewd998big_n2" => (EWD, "MC_EWD998_big", "MC_EWD998_big_N2", Standard),
        "ewd998big_n4" => (EWD, "MC_EWD998_big", "MC_EWD998_big_N4", IntBits(6)),
        "ewd998p5_n4" => (EWD, "MC_EWD998_big", "MC_EWD998_p5_N4", IntBits(6)),
        "lm_c6" => paired(MUTEX, "MCLamportMutex"),
        "lm_c7" => (MUTEX, "MCLamportMutex", "MC_c7", Standard),
        "lm_c8" => (MUTEX, "MCLamportMutex", "MC_c8", Standard),
        "lm_c9" => (MUTEX, "MCLamportMutex", "MC_c9", Standard),
        "lm_c10" => (MUTEX, "MCLamportMutex", "MC_c10", Standard),
        "lm_n4c3" => (MUTEX, "MCLamportMutex", "MC_n4_c3", Standard),
        "lm_n4c4" => (MUTEX, "MCLamportMutex", "MC_n4_c4", Standard),
        "lm_n4c5" => (MUTEX, "MCLamportMutex", "MC_n4_c5", Standard),
        "pc_r2" => paired(PAXOS, "PaxosCommit"),
        "pc_a4" => (PAXOS, "PaxosCommit", "PaxosCommit_a4", Standard),
        "pc_r3" => (PAXOS, "PaxosCommit", "PaxosCommit_rm3", Standard),
        "kvs_small" => (KVS, "MCKVS", "MCKVSSafetySmall", Standard),
        "kvs_medium" => (KVS, "MCKVS", "MCKVSSafetyMedium", Standard),
        "kvs_large" => (KVS, "MCKVS", "MCKVSSafetyLarge", Standard),
        "kvs_medium_nosym" => (KVS, "MCKVS", "MCKVSSafetyMediumNoSym", Standard),
        "voting" => ("specs/sym/Paxos", "MCVoting", "MCVoting", SafetyOnly),
        "german_control" => (GERMAN, "MCGermanControl", "MCGermanControl", SafetyOnly),
        "german_data" => (GERMAN, "MCGermanData", "MCGermanData", SafetyOnly),
        "german_cmp" => (
            GERMAN,
            "MCGermanCMPWithMutex",
            "MCGermanCMPWithMutex",
            SafetyOnly,
        ),
        "trace_diehard" => paired(EXAMPLES, "DieHard"),
        "trace_mcdieharder" => paired(EXAMPLES, "MCDieHarder"),
        "trace_missionaries" => paired(EXAMPLES, "MissionariesAndCannibals"),
        "trace_deadlock" => paired(REGRESS, "TraceDeadlock"),
        "trace_rich" => paired(REGRESS, "TraceRich"),
        "trace_values" => paired(REGRESS, "TraceValues"),
        "trace_wideseq" => paired(REGRESS, "TraceWideSeq"),
        "trace_twoinv" => paired(REGRESS, "TraceTwoInv"),
        "continue_all" => paired(REGRESS, "ContinueAll"),
        "trace_overflow" => paired(REGRESS, "TraceOverflow"),
        "trace_familycut" => paired(REGRESS, "FamilyCut"),
        "trace_widedead" => paired(REGRESS, "WideThenDead"),
        "trace_initinv" => (REGRESS, "WideThenDead", "WideThenDeadInit", Standard),
        "trace_widenext" => (REGRESS, "WideThenDead", "WideThenDeadNext", Standard),
        "trace_deadinv" => paired(REGRESS, "DeadBeforeInv"),
        "trace_samelevel" => paired(REGRESS, "SameLevel"),
        "trace_invdepths" => paired(REGRESS, "TraceInvDepths"),
        "live_stayslow" => (REGRESS, "LiveCounter", "LiveCounterStaysLow", Standard),
        "live_weak" => (REGRESS, "LiveStrong", "LiveWeak", Standard),
        "live_idle" => paired(REGRESS, "LiveIdle"),
        "live_strong" => paired(REGRESS, "LiveStrong"),
        "live_unfair" => (REGRESS, "LiveCounter", "LiveCounterUnfair", Standard),
        "live_eachdone" => (REGRESS, "LiveTerm", "LiveTermEachDone", Standard),
        "live_loop" => paired(REGRESS, "LiveLoop"),
        "live_anglestutter" => (REGRESS, "LiveReview", "LiveReviewAngleStutter", Standard),
        "live_square_order" => paired(REGRESS, "LiveSquareOrder"),
        "live_source_atom" => paired(REGRESS, "LiveSourceAtom"),
        "live_counter" => paired(REGRESS, "LiveCounter"),
        "live_counter_action" => (REGRESS, "LiveCounter", "LiveCounterAction", Standard),
        "live_counter_init" => (REGRESS, "LiveCounter", "LiveCounterInit", Standard),
        "live_term" => paired(REGRESS, "LiveTerm"),
        "live_review_enabled" => (REGRESS, "LiveReview", "LiveReviewEnabled", Standard),
        "live_review_mixed" => (REGRESS, "LiveReview", "LiveReviewMixed", Standard),
        "live_strong_only" => (REGRESS, "LiveStrong", "LiveStrongOnly", Standard),
        "live_action_order" => paired(REGRESS, "LiveActionOrder"),
        "live_pure_order" => paired(REGRESS, "LivePureOrder"),
        "live_init_order" => paired(REGRESS, "LiveInitOrder"),
        "live_init_replay" => paired(REGRESS, "LiveInitReplay"),
        "live_init_prune_div" => paired(REGRESS, "LiveInitPruneDiv"),
        "live_safety_order" => paired(REGRESS, "LiveSafetyOrder"),
        "live_safety_order_dead" => (REGRESS, "LiveSafetyOrder", "LiveSafetyOrderDead", Standard),
        "live_fair_walk" => paired(REGRESS, "LiveFairWalk"),
        "live_ewd998_atd" => paired(EXAMPLES, "AsyncTerminationDetection"),
        "live_aba_asyn_byz" => paired(EXAMPLES, "aba_asyn_byz"),
        "trace_pruned" => paired(REGRESS, "TracePruned"),
        "trace_pruned_init" => (REGRESS, "PrunedStart", "PrunedStartInv", Standard),
        "pruned_unshown" => paired(REGRESS, "PrunedUnshown"),
        "pruned_kept_trace" => paired(REGRESS, "PrunedKeptTrace"),
        "trace_constraint_fault" => paired(REGRESS, "TraceConstraintFault"),
        "pruned_seq_prop" => paired(REGRESS, "PrunedSeqProp"),
        "init_prop_error" => paired(REGRESS, "InitPropError"),
        "init_prop_error_pruned" => (REGRESS, "InitPropError", "InitPropErrorPruned", Standard),
        "seq_cap_enabled" => paired(REGRESS, "SeqCapEnabled"),
        "pruned_seq_guard_fold" => (REGRESS, "PrunedSeqGuard", "PrunedSeqGuardFold", Standard),
        "pruned_seq_guard_fork" => (REGRESS, "PrunedSeqGuard", "PrunedSeqGuardFork", Standard),
        "pruned_seq_guard_elem" => (REGRESS, "PrunedSeqGuard", "PrunedSeqGuardElem", Standard),
        "spill_all_pruned" => paired(REGRESS, "SpillAllPruned"),
        "spill_full_pruned" => paired(REGRESS, "SpillFullPruned"),
        "view_init_error" => (REGRESS, "ViewEvalError", "ViewEvalErrorInit", Standard),
        "view_init_inv" => (REGRESS, "ViewEvalError", "ViewEvalErrorInitInv", Standard),
        "sym_sparse" => paired(REGRESS, "SymSparse"),
        "sym_wide_seq" => paired(REGRESS, "SymWideSeq"),
        "sym_wide_split" => paired(REGRESS, "SymWideSplit"),
        "trace_hanoi" => (EXAMPLES, "MC", "MC", Isolated(&["Hanoi.tla", "Bits.tla"])),
        "abi_faults" => (PTX, "AbiFaults", "AbiFaults", IntBits(4)),
        "cardinality_fault" => paired(PTX, "CardinalityFault"),
        "fork_fault" => paired(PTX, "ForkFault"),
        "fork_violation" => paired(PTX, "ForkViolation"),
        "lazy_union" => paired(PTX, "LazyUnion"),
        "membership_guards" => paired(PTX, "MembershipGuards"),
        "normalized_fn" => paired(PTX, "NormalizedFn"),
        "pruned_cup" => paired(PTX, "PrunedCup"),
        "pruned_family" => paired(PTX, "PrunedFamily"),
        "sim_pruned_copies" => paired(PTX, "SimPrunedCopies"),
        "swap_keys" => paired(PTX, "SwapKeys"),
        "wide_fork" => paired(PTX, "WideFork"),
        "sum_count" => (
            "crates/ptx/fixtures/count_only",
            "SumCount",
            "SumCount",
            Standard,
        ),
        _ => panic!("unknown LIR test input: {name}"),
    }
}

/// Compile a file-backed input with the same bounds and active checks as its source case
pub fn compile(name: &str, request: CompileRequest) -> CompiledPackage {
    try_compile(name, request).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// [`compile`], keeping why the pipeline declines the check
pub fn try_compile(name: &str, request: CompileRequest) -> Result<CompiledPackage, LowerError> {
    let (dir, spec, cfg, case) = sources(name);
    let spec = format!("{spec}.tla");
    let cfg = format!("{cfg}.cfg");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(dir);
    // keep the Java override for Bits out of Hanoi's imports
    let isolated = if let Case::Isolated(imports) = case {
        let dir = tempfile::tempdir().unwrap();
        for file in [spec.as_str(), cfg.as_str()]
            .into_iter()
            .chain(imports.iter().copied())
        {
            std::fs::copy(root.join(file), dir.path().join(file)).unwrap();
        }
        Some(dir)
    } else {
        None
    };
    let dir = isolated
        .as_ref()
        .map_or(root.as_path(), tempfile::TempDir::path);
    let options = Options {
        skip_liveness: matches!(case, Case::SafetyOnly),
        ..Options::default()
    };
    let bounds = CompileOptions {
        int_bits: if let Case::IntBits(bits) = case {
            Some(bits)
        } else {
            None
        },
        ..CompileOptions::default()
    };
    let snap = startup(
        &dir.join(spec),
        &dir.join(cfg),
        RunConfig::recorded(options, Limits::default()),
        |outcome| {
            let ready = match outcome {
                StartupOutcome::Ready(ready) => ready,
                StartupOutcome::Settled(report) => {
                    panic!("{name}: startup verdict: {:?}", report.verdict)
                }
            };
            let snap = ready
                .snapshot()
                .unwrap_or_else(|e| panic!("{name}: snapshot: {e}"));
            Ok(snap.clone())
        },
    )
    .unwrap_or_else(|e| panic!("{name}: startup: {e:?}"));
    let input = snap
        .compiler_input(request)
        .unwrap_or_else(|e| panic!("{name}: compiler input: {e}"));
    pipeline::compile(&input, bounds)
}

/// Keep all verdict checks
pub fn module(name: &str) -> VerifiedModule {
    compile(name, VERDICT)
        .lir()
        .expect("verdict artifact")
        .clone()
}

/// Request probe code without converting a declined verdict to a probe
pub fn probe(name: &str) -> ProbeModule {
    let package = compile(name, CompileRequest::probe(ProbePlatform::Cpu));
    let CompiledArtifact::Probe(m) = package.artifact() else {
        panic!("{name}: expected a probe")
    };
    m.clone()
}

/// Emit the verified model for a host dialect test
pub fn gpu(name: &str, dialect: Dialect) -> Result<Lowered, Blocker> {
    warpspec_lir::lower_module(module(name), name, dialect)
}

/// Emit a non-verdict probe for a host dialect test
pub fn gpu_probe(name: &str, dialect: Dialect) -> Result<Lowered<warpspec_lir::Probe>, Blocker> {
    warpspec_lir::lower_module_skipping_pruned_checks(probe(name), name, dialect)
}
