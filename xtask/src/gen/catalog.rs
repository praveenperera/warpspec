use color_eyre::eyre::{Result, WrapErr};
use std::{fs, path::Path};
use tempfile::TempDir;

/// One model `model/gen/` holds: what the generator reads and the flags it gets
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenModel {
    /// The model's name, which is its file stem and its kernels' prefix
    pub name: &'static str,
    /// Its spec directory under `specs/`
    pub dir: &'static str,
    /// The spec module
    pub spec: &'static str,
    /// The cfg
    pub cfg: &'static str,
    /// Shared CLI and Metal fixture options; `--int-bits` widens a leaf whose range has an unbounded side
    /// after a run reported encoding overflow
    pub extra: &'static [&'static str],
    /// When present, stage only the spec, cfg and these imported modules
    pub isolated_imports: Option<&'static [&'static str]>,
}

const fn m(
    name: &'static str,
    (dir, spec): Source,
    cfg: &'static str,
    extra: &'static [&'static str],
) -> GenModel {
    GenModel {
        name,
        dir,
        spec,
        cfg,
        extra,
        isolated_imports: None,
    }
}

const WIDE: &[&str] = &["--int-bits", "6"];
const SAFETY: &[&str] = &["--skip-liveness"];

type Source = (&'static str, &'static str);
const EWD: Source = ("ewd998", "EWD998.tla");
const BIG: Source = ("ewd998", "MC_EWD998_big.tla");
const LM: Source = ("lamport_mutex", "MCLamportMutex.tla");
const PAXOS: Source = ("paxos_commit", "PaxosCommit.tla");
const KVS: Source = ("kvs", "MCKVS.tla");
const EXAMPLES: &str = "../crates/gen/fixtures/examples";

macro_rules! regress {
    ($name:literal, $spec:literal) => {
        regress!($name, $spec, $spec)
    };
    ($name:literal, $spec:literal, $cfg:literal) => {
        m(
            $name,
            ("regress", concat!($spec, ".tla")),
            concat!($cfg, ".cfg"),
            &[],
        )
    };
}

/// Every model in `model/gen/`, in generation order
pub const GEN_MODELS: &[GenModel] = &[
    m("ewd998_n3", EWD, "EWD998_N3_safety.cfg", &[]),
    m("ewd998_n4", EWD, "EWD998_N4_safety.cfg", WIDE),
    m("ewd998big_n2", BIG, "MC_EWD998_big_N2.cfg", &[]),
    m("ewd998big_n4", BIG, "MC_EWD998_big_N4.cfg", WIDE),
    m("ewd998p5_n4", BIG, "MC_EWD998_p5_N4.cfg", WIDE),
    m("lm_c6", LM, "MCLamportMutex.cfg", &[]),
    m("lm_c7", LM, "MC_c7.cfg", &[]),
    m("lm_c8", LM, "MC_c8.cfg", &[]),
    m("lm_c9", LM, "MC_c9.cfg", &[]),
    m("lm_c10", LM, "MC_c10.cfg", &[]),
    m("lm_n4c3", LM, "MC_n4_c3.cfg", &[]),
    m("lm_n4c4", LM, "MC_n4_c4.cfg", &[]),
    m("lm_n4c5", LM, "MC_n4_c5.cfg", &[]),
    m("pc_r2", PAXOS, "PaxosCommit.cfg", &[]),
    m("pc_a4", PAXOS, "PaxosCommit_a4.cfg", &[]),
    m("pc_r3", PAXOS, "PaxosCommit_rm3.cfg", &[]),
    m("kvs_small", KVS, "MCKVSSafetySmall.cfg", &[]),
    m("kvs_medium", KVS, "MCKVSSafetyMedium.cfg", &[]),
    m("kvs_large", KVS, "MCKVSSafetyLarge.cfg", &[]),
    m("kvs_medium_nosym", KVS, "MCKVSSafetyMediumNoSym.cfg", &[]),
    m(
        "voting",
        ("sym/Paxos", "MCVoting.tla"),
        "MCVoting.cfg",
        SAFETY,
    ),
    m(
        "german_control",
        ("sym/GermanProtocol", "MCGermanControl.tla"),
        "MCGermanControl.cfg",
        SAFETY,
    ),
    m(
        "german_data",
        ("sym/GermanProtocol", "MCGermanData.tla"),
        "MCGermanData.cfg",
        SAFETY,
    ),
    m(
        "german_cmp",
        ("sym/GermanProtocol", "MCGermanCMPWithMutex.tla"),
        "MCGermanCMPWithMutex.cfg",
        SAFETY,
    ),
    // counterexample trace fixtures (host/src/trace.rs tests)
    m(
        "trace_diehard",
        (EXAMPLES, "DieHard.tla"),
        "DieHard.cfg",
        &[],
    ),
    m(
        "trace_mcdieharder",
        (EXAMPLES, "MCDieHarder.tla"),
        "MCDieHarder.cfg",
        &[],
    ),
    m(
        "trace_missionaries",
        (EXAMPLES, "MissionariesAndCannibals.tla"),
        "MissionariesAndCannibals.cfg",
        &[],
    ),
    // keep any local Java override for Bits out of the fixture
    GenModel {
        name: "trace_hanoi",
        dir: EXAMPLES,
        spec: "MC.tla",
        cfg: "MC.cfg",
        extra: &[],
        isolated_imports: Some(&["Hanoi.tla", "Bits.tla"]),
    },
    regress!("trace_deadlock", "TraceDeadlock"),
    regress!("trace_rich", "TraceRich"),
    regress!("trace_values", "TraceValues"),
    regress!("trace_wideseq", "TraceWideSeq"),
    regress!("trace_twoinv", "TraceTwoInv"),
    regress!("continue_all", "ContinueAll"),
    regress!("trace_overflow", "TraceOverflow"),
    regress!("trace_familycut", "FamilyCut"),
    regress!("trace_widedead", "WideThenDead"),
    regress!("trace_initinv", "WideThenDead", "WideThenDeadInit"),
    regress!("trace_widenext", "WideThenDead", "WideThenDeadNext"),
    regress!("trace_deadinv", "DeadBeforeInv"),
    regress!("trace_samelevel", "SameLevel"),
    regress!("trace_invdepths", "TraceInvDepths"),
    // liveness counterexample fixtures (host/src/liveness.rs tests)
    regress!("live_stayslow", "LiveCounter", "LiveCounterStaysLow"),
    regress!("live_weak", "LiveStrong", "LiveWeak"),
    regress!("live_idle", "LiveIdle"),
    regress!("live_strong", "LiveStrong"),
    regress!("live_unfair", "LiveCounter", "LiveCounterUnfair"),
    regress!("live_eachdone", "LiveTerm", "LiveTermEachDone"),
    regress!("live_loop", "LiveLoop"),
    regress!("live_anglestutter", "LiveReview", "LiveReviewAngleStutter"),
    regress!("live_square_order", "LiveSquareOrder"),
    regress!("live_source_atom", "LiveSourceAtom"),
    // the coloring pass's fixtures (host/src/fair.rs) besides the ones above
    regress!("live_counter", "LiveCounter"),
    regress!("live_counter_action", "LiveCounter", "LiveCounterAction"),
    regress!("live_counter_init", "LiveCounter", "LiveCounterInit"),
    regress!("live_term", "LiveTerm"),
    regress!("live_review_enabled", "LiveReview", "LiveReviewEnabled"),
    regress!("live_review_mixed", "LiveReview", "LiveReviewMixed"),
    regress!("live_strong_only", "LiveStrong", "LiveStrongOnly"),
    regress!("live_action_order", "LiveActionOrder"),
    regress!("live_pure_order", "LivePureOrder"),
    regress!("live_init_order", "LiveInitOrder"),
    regress!("live_init_replay", "LiveInitReplay"),
    regress!("live_init_prune_div", "LiveInitPruneDiv"),
    regress!("live_safety_order", "LiveSafetyOrder"),
    regress!(
        "live_safety_order_dead",
        "LiveSafetyOrder",
        "LiveSafetyOrderDead"
    ),
    regress!("live_fair_walk", "LiveFairWalk"),
    m(
        "live_ewd998_atd",
        (EXAMPLES, "AsyncTerminationDetection.tla"),
        "AsyncTerminationDetection.cfg",
        &[],
    ),
    m(
        "live_aba_asyn_byz",
        (EXAMPLES, "aba_asyn_byz.tla"),
        "aba_asyn_byz.cfg",
        &[],
    ),
    regress!("trace_pruned", "TracePruned"),
    regress!("trace_pruned_init", "PrunedStart", "PrunedStartInv"),
    regress!("pruned_unshown", "PrunedUnshown"),
    regress!("pruned_kept_trace", "PrunedKeptTrace"),
    regress!("trace_constraint_fault", "TraceConstraintFault"),
    regress!("pruned_seq_prop", "PrunedSeqProp"),
    regress!("init_prop_error", "InitPropError"),
    regress!(
        "init_prop_error_pruned",
        "InitPropError",
        "InitPropErrorPruned"
    ),
    regress!("seq_cap_enabled", "SeqCapEnabled"),
    regress!(
        "pruned_seq_guard_fold",
        "PrunedSeqGuard",
        "PrunedSeqGuardFold"
    ),
    regress!(
        "pruned_seq_guard_fork",
        "PrunedSeqGuard",
        "PrunedSeqGuardFork"
    ),
    regress!(
        "pruned_seq_guard_elem",
        "PrunedSeqGuard",
        "PrunedSeqGuardElem"
    ),
    regress!("spill_all_pruned", "SpillAllPruned"),
    regress!("spill_full_pruned", "SpillFullPruned"),
    regress!("view_init_error", "ViewEvalError", "ViewEvalErrorInit"),
    regress!("view_init_inv", "ViewEvalError", "ViewEvalErrorInitInv"),
    regress!("sym_sparse", "SymSparse"),
    regress!("sym_wide_seq", "SymWideSeq"),
    regress!("sym_wide_split", "SymWideSplit"),
];
impl GenModel {
    /// Isolate the declared sources from Toolbox Java overrides
    pub fn stage_sources(&self, source: &Path) -> Result<Option<TempDir>> {
        let Some(imports) = self.isolated_imports else {
            return Ok(None);
        };
        let dir = tempfile::tempdir()?;
        for file in [self.spec, self.cfg]
            .into_iter()
            .chain(imports.iter().copied())
        {
            let path = source.join(file);
            fs::copy(&path, dir.path().join(file))
                .wrap_err_with(|| format!("{}: copying {}", self.name, path.display()))?;
        }
        Ok(Some(dir))
    }
}
