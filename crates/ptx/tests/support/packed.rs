// Packed scalar inputs shared by the assembler and host simulator
#![allow(dead_code)]

#[path = "../../../../tests/support/pipeline.rs"]
mod pipeline;

use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use pipeline::Fixture;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, DeclineReason, EffectGrant,
    ProbePlatform, compile, lower::LowerError,
};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, Stop, startup};
use warpspec_lir::{GpuModule, ProbeModule, VerifiedModule};

// the compiler accepts CPU requests; GPU eligibility is checked on the verified LIR
const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
const PROBE: CompileRequest = CompileRequest::probe(ProbePlatform::Cpu);

const WALK: &str = r#"---- MODULE Walk ----
EXTENDS Naturals
CONSTANT N, Step
VARIABLE x
Init == x = 0
Next == \/ x + 1 < N /\ x' = x + 1
        \/ x % 5 = 0 /\ x' \in N..(N+Step)
Keep == x < N
Small == x < N + Step
====
"#;

fn walk(n: u32, step: u32) -> Fixture {
    let cfg = format!(
        "CONSTANT N = {n}\nCONSTANT Step = {step}\nINIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Small\n"
    );
    Fixture::load("Walk", WALK, &cfg).unwrap()
}

/// Compile a verdict and a probe from the same startup
pub fn pair(n: u32, step: u32) -> (VerifiedModule, ProbeModule) {
    let fixture = walk(n, step);
    let verdict = fixture.compile(VERDICT, Default::default()).unwrap();
    let probe = fixture.compile(PROBE, Default::default()).unwrap();
    let CompiledArtifact::Probe(m) = probe.artifact() else {
        panic!("expected a probe")
    };
    (verdict.lir().unwrap().clone(), m.clone())
}

// retain the catalog's module/config pairs without reading generated Rust
fn source(name: &str) -> (PathBuf, PathBuf) {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let stem: String = name
        .split('_')
        .map(|part| part[..1].to_ascii_uppercase() + &part[1..])
        .collect();
    let (dir, spec, cfg) = match name {
        "ewd998_n3" => ("ewd998", "EWD998", "EWD998_N3_safety"),
        "ewd998_n4" => ("ewd998", "EWD998", "EWD998_N4_safety"),
        "ewd998big_n2" => ("ewd998", "MC_EWD998_big", "MC_EWD998_big_N2"),
        "ewd998big_n4" => ("ewd998", "MC_EWD998_big", "MC_EWD998_big_N4"),
        "ewd998p5_n4" => ("ewd998", "MC_EWD998_big", "MC_EWD998_p5_N4"),
        "lm_c6" => ("lamport_mutex", "MCLamportMutex", "MCLamportMutex"),
        "lm_c7" => ("lamport_mutex", "MCLamportMutex", "MC_c7"),
        "lm_c8" => ("lamport_mutex", "MCLamportMutex", "MC_c8"),
        "lm_c9" => ("lamport_mutex", "MCLamportMutex", "MC_c9"),
        "lm_c10" => ("lamport_mutex", "MCLamportMutex", "MC_c10"),
        "lm_n4c3" => ("lamport_mutex", "MCLamportMutex", "MC_n4_c3"),
        "lm_n4c4" => ("lamport_mutex", "MCLamportMutex", "MC_n4_c4"),
        "lm_n4c5" => ("lamport_mutex", "MCLamportMutex", "MC_n4_c5"),
        "pc_r2" => ("paxos_commit", "PaxosCommit", "PaxosCommit"),
        "pc_a4" => ("paxos_commit", "PaxosCommit", "PaxosCommit_a4"),
        "pc_r3" => ("paxos_commit", "PaxosCommit", "PaxosCommit_rm3"),
        "kvs_small" => ("kvs", "MCKVS", "MCKVSSafetySmall"),
        "kvs_medium" => ("kvs", "MCKVS", "MCKVSSafetyMedium"),
        "kvs_large" => ("kvs", "MCKVS", "MCKVSSafetyLarge"),
        "kvs_medium_nosym" => ("kvs", "MCKVS", "MCKVSSafetyMediumNoSym"),
        "voting" => ("sym/Paxos", "MCVoting", "MCVoting"),
        "german_control" => ("sym/GermanProtocol", "MCGermanControl", "MCGermanControl"),
        "german_data" => ("sym/GermanProtocol", "MCGermanData", "MCGermanData"),
        "german_cmp" => (
            "sym/GermanProtocol",
            "MCGermanCMPWithMutex",
            "MCGermanCMPWithMutex",
        ),
        "trace_diehard" => ("../crates/gen/fixtures/examples", "DieHard", "DieHard"),
        "trace_mcdieharder" => (
            "../crates/gen/fixtures/examples",
            "MCDieHarder",
            "MCDieHarder",
        ),
        "trace_missionaries" => (
            "../crates/gen/fixtures/examples",
            "MissionariesAndCannibals",
            "MissionariesAndCannibals",
        ),
        "trace_wideseq" => ("regress", "TraceWideSeq", "TraceWideSeq"),
        "trace_twoinv" => ("regress", "TraceTwoInv", "TraceTwoInv"),
        "trace_familycut" => ("regress", "FamilyCut", "FamilyCut"),
        "trace_widedead" => ("regress", "WideThenDead", "WideThenDead"),
        "trace_initinv" => ("regress", "WideThenDead", "WideThenDeadInit"),
        "trace_widenext" => ("regress", "WideThenDead", "WideThenDeadNext"),
        "trace_deadinv" => ("regress", "DeadBeforeInv", "DeadBeforeInv"),
        "trace_samelevel" => ("regress", "SameLevel", "SameLevel"),
        "trace_invdepths" => ("regress", "TraceInvDepths", "TraceInvDepths"),
        "live_stayslow" => ("regress", "LiveCounter", "LiveCounterStaysLow"),
        "live_weak" => ("regress", "LiveStrong", "LiveWeak"),
        "live_unfair" => ("regress", "LiveCounter", "LiveCounterUnfair"),
        "live_eachdone" => ("regress", "LiveTerm", "LiveTermEachDone"),
        "live_anglestutter" => ("regress", "LiveReview", "LiveReviewAngleStutter"),
        "live_counter_action" => ("regress", "LiveCounter", "LiveCounterAction"),
        "live_counter_init" => ("regress", "LiveCounter", "LiveCounterInit"),
        "live_review_enabled" => ("regress", "LiveReview", "LiveReviewEnabled"),
        "live_review_mixed" => ("regress", "LiveReview", "LiveReviewMixed"),
        "live_strong_only" => ("regress", "LiveStrong", "LiveStrongOnly"),
        "live_safety_order_dead" => ("regress", "LiveSafetyOrder", "LiveSafetyOrderDead"),
        "live_ewd998_atd" => (
            "../crates/gen/fixtures/examples",
            "AsyncTerminationDetection",
            "AsyncTerminationDetection",
        ),
        "live_aba_asyn_byz" => (
            "../crates/gen/fixtures/examples",
            "aba_asyn_byz",
            "aba_asyn_byz",
        ),
        "trace_pruned_init" => ("regress", "PrunedStart", "PrunedStartInv"),
        "init_prop_error_pruned" => ("regress", "InitPropError", "InitPropErrorPruned"),
        "pruned_seq_guard_fold" => ("regress", "PrunedSeqGuard", "PrunedSeqGuardFold"),
        "pruned_seq_guard_fork" => ("regress", "PrunedSeqGuard", "PrunedSeqGuardFork"),
        "pruned_seq_guard_elem" => ("regress", "PrunedSeqGuard", "PrunedSeqGuardElem"),
        "view_init_error" => ("regress", "ViewEvalError", "ViewEvalErrorInit"),
        "view_init_inv" => ("regress", "ViewEvalError", "ViewEvalErrorInitInv"),
        "trace_hanoi" => ("../crates/gen/fixtures/examples", "MC", "MC"),
        "sum_count" => ("../crates/ptx/fixtures/count_only", "SumCount", "SumCount"),
        "QuantPacked" | "QuantSparse" | "QuantShapes" | "QuantMaps" => {
            ("../tests/specs", name, name)
        }
        _ if here.join("fixtures").join(format!("{stem}.tla")).exists() => {
            ("../crates/ptx/fixtures", stem.as_str(), stem.as_str())
        }
        _ => ("regress", stem.as_str(), stem.as_str()),
    };
    let dir = here.join("../../specs").join(dir);
    (
        dir.join(format!("{spec}.tla")),
        dir.join(format!("{cfg}.cfg")),
    )
}

fn isolated_imports(name: &str) -> Option<&'static [&'static str]> {
    match name {
        // keep any local Java override for Bits out of the fixture, matching xtask's catalog
        "trace_hanoi" => Some(&["Hanoi.tla", "Bits.tla"]),
        _ => None,
    }
}

fn stage_source(name: &str) -> (Option<tempfile::TempDir>, PathBuf, PathBuf) {
    let (spec, cfg) = source(name);
    let Some(imports) = isolated_imports(name) else {
        return (None, spec, cfg);
    };
    let tmp = tempfile::tempdir().expect("stage isolated imports");
    let src_dir = spec.parent().expect("spec directory");
    let spec_dst = tmp.path().join(spec.file_name().expect("spec filename"));
    let cfg_dst = tmp.path().join(cfg.file_name().expect("cfg filename"));
    std::fs::copy(&spec, &spec_dst).expect("copy spec");
    std::fs::copy(&cfg, &cfg_dst).expect("copy cfg");
    for extra in imports {
        std::fs::copy(src_dir.join(extra), tmp.path().join(extra)).expect("copy isolated import");
    }
    (Some(tmp), spec_dst, cfg_dst)
}

/// Only a compiler capability decline (or the one fixture whose startup intentionally asserts
/// FALSE during liveness tableau construction) can exclude a model from the differential sweep
#[derive(Debug)]
pub enum Refusal {
    ExpectedStartupStop(String),
    Compiler(DeclineReason),
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExpectedStartupStop(why) => write!(f, "expected startup stop: {why}"),
            Self::Compiler(why) => write!(f, "compiler: {why}"),
        }
    }
}

/// Compile the named source with both check policies
pub fn recorded(name: &str) -> Result<(VerifiedModule, ProbeModule), Refusal> {
    let (_staged, spec, cfg) = stage_source(name);
    let options = CompileOptions {
        int_bits: match name {
            "abi_faults" => Some(4),
            "ewd998_n4" | "ewd998big_n4" | "ewd998p5_n4" => Some(6),
            _ => None,
        },
        ..Default::default()
    };
    let interp_opts = Options {
        skip_liveness: matches!(
            name,
            "voting" | "german_control" | "german_data" | "german_cmp"
        ),
        ..Options::default()
    };
    let out = startup(
        &spec,
        &cfg,
        RunConfig::recorded(interp_opts, Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{name}: startup settled before search");
            };
            let snapshot = ready
                .snapshot()
                .unwrap_or_else(|err| panic!("{name}: snapshot failed: {err:?}"));
            let build = |request| {
                let input = snapshot
                    .compiler_input(request)
                    .unwrap_or_else(|err| panic!("{name}: compiler_input failed: {err:?}"));
                compile(&input, options).map_err(|e| match e {
                    LowerError::Declined(why) => Refusal::Compiler(why),
                    LowerError::Internal(why) => panic!("{name}: {why}"),
                })
            };
            let v = match build(VERDICT) {
                Ok(v) => v,
                Err(err) => return Ok(Err(err)),
            };
            let p = match build(PROBE) {
                Ok(p) => p,
                Err(err) => return Ok(Err(err)),
            };
            let CompiledArtifact::Probe(m) = p.artifact() else {
                panic!("expected probe")
            };
            Ok(Ok((v.lir().unwrap().clone(), m.clone())))
        },
    );
    match out {
        Ok(res) => res,
        // LiveReviewMixed intentionally asserts FALSE in its constant liveness property at startup
        Err(Stop::Unsupported(why))
            if name == "live_review_mixed"
                && why.contains("PROPERTY Mix")
                && why.contains("Assert evaluated to FALSE") =>
        {
            Err(Refusal::ExpectedStartupStop(why))
        }
        Err(err) => panic!("{name}: unexpected startup error: {err:?}"),
    }
}

type Model = (String, VerifiedModule, ProbeModule);

struct Catalog {
    models: Vec<Model>,
    missing: Vec<&'static str>,
}

// models checked beside those in `model/gen`; `source` finds each one's spec and config.
// `wide_fork` is omitted from the simulator sweep because without fork-count collapsing its
// 2^30 copies exceed the LIR interpreter's fuel budget; `trace_sim` still loads it directly
const FIXTURES: [&str; 23] = [
    "abi_faults",
    "cdot_sites",
    "generated_site",
    "init_order_gpu",
    "init_order_pruned",
    "init_prop_later_error",
    "init_prop_order",
    "init_prop_then_inv",
    "lazy_union",
    "membership_guards",
    "module_fault",
    "normalized_fn",
    "ordered_cut",
    "ordered_trace",
    "pruned_cup",
    "pruned_family",
    "pruning_fault",
    "runtime_effect",
    "sim_pruned_copies",
    "variant_msgs",
    "view_eval_error",
    "view_init_error",
    "view_record",
];

fn catalog() -> &'static Catalog {
    static MODELS: LazyLock<Catalog> = LazyLock::new(|| {
        let mut models = Vec::new();
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut checked: Vec<String> = std::fs::read_dir(here.join("../../model/gen"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "rs"))
            .map(|p| p.file_stem().unwrap().to_str().unwrap().to_owned())
            .collect();
        assert!(checked.len() >= 30, "{checked:?}");
        checked.extend(FIXTURES.map(str::to_owned));
        checked.sort();
        checked.dedup();
        for name in checked {
            match recorded(&name) {
                Ok((v, p)) => {
                    if let Err(err) =
                        GpuModule::try_from(v.clone()).and_then(|_| GpuModule::try_from(p.clone()))
                    {
                        eprintln!("{name}: not GPU eligible: {err}");
                        continue;
                    }
                    models.push((name, v, p));
                }
                Err(reason) => eprintln!("{name}: declined: {reason}"),
            }
        }
        // a regression in a checked-in model must not go unnoticed
        let missing = [
            "abi_faults",
            "cdot_sites",
            "generated_site",
            "init_order_gpu",
            "init_order_pruned",
            "init_prop_later_error",
            "init_prop_order",
            "init_prop_then_inv",
            "lazy_union",
            "module_fault",
            "ordered_cut",
            "ordered_trace",
            "pruned_cup",
            "pruned_family",
            "pruning_fault",
            "runtime_effect",
            "sim_pruned_copies",
            "view_eval_error",
            "view_init_error",
            "view_record",
            "trace_twoinv",
            "spill_all_pruned",
            "trace_overflow",
            "trace_invdepths",
            "trace_widenext",
            "trace_initinv",
            "pruned_kept_trace",
            "spill_full_pruned",
            "trace_widedead",
            "trace_pruned_init",
            "continue_all",
            "trace_deadinv",
            "trace_diehard",
            "trace_constraint_fault",
            "trace_samelevel",
        ]
        .into_iter()
        .filter(|&required| !models.iter().any(|(name, _, _)| name == required))
        .collect();
        if let Some(dirs) = std::env::var_os("WARPSPEC_PTX_MODELS") {
            for d in std::env::split_paths(&dirs) {
                for entry in std::fs::read_dir(d).unwrap() {
                    let path = entry.unwrap().path();
                    if path.extension().is_some_and(|x| x == "rs") {
                        let m = warpspec_lir::wire::read_gpu(&path).expect("external GPU module");
                        models.push((
                            path.file_stem().unwrap().to_string_lossy().into_owned(),
                            m.clone(),
                            m.into(),
                        ));
                    }
                }
            }
        }
        models.sort_by(|a, b| a.0.cmp(&b.0));
        Catalog { models, missing }
    });
    &MODELS
}

/// Both policies for trace comparisons, including external verified models
pub fn compiled_models() -> &'static [Model] {
    &catalog().models
}

/// Require every mandatory fixture independently of the external models
pub fn corpus() -> &'static [Model] {
    let Catalog { models, missing } = catalog();
    assert!(missing.is_empty(), "missing {missing:?}");
    models
}
