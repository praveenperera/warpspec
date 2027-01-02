// Packed scalar inputs shared by the assembler and host simulator
#![allow(dead_code)]

#[path = "../../../../tests/support/pipeline.rs"]
mod pipeline;

use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use pipeline::Fixture;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, DeclineReason, ProbePlatform,
    compile, lower::LowerError,
};
use warpspec_interp::{CompileDecline, Limits, Options, RunConfig, StartupOutcome, Stop, startup};
use warpspec_lir::{GpuModule, ProbeModule, VerifiedModule};

// compile GPU fixtures with the GPU target so the compiler emits packed GPU LIR directly
const VERDICT: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);
const PROBE: CompileRequest = CompileRequest::probe(ProbePlatform::Gpu);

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
        "listed_runtime_effect" | "varying_domain" => {
            ("../crates/ptx/tests/fixtures", stem.as_str(), stem.as_str())
        }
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
    Snapshot(CompileDecline),
    Compiler(DeclineReason),
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExpectedStartupStop(why) => write!(f, "expected startup stop: {why}"),
            Self::Snapshot(why) => write!(f, "snapshot: {why}"),
            Self::Compiler(why) => write!(f, "compiler: {why}"),
        }
    }
}

/// Verdict and probe artifacts compiled independently from one recorded startup
pub struct CompiledPolicies {
    pub verdict: Result<VerifiedModule, Refusal>,
    pub probe: Result<ProbeModule, Refusal>,
}

/// Compile the named source with both check policies independently
pub fn recorded_policies(name: &str) -> Result<CompiledPolicies, Refusal> {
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
            let build = |request| {
                let input = ready
                    .snapshot()
                    .map_err(|why| Refusal::Snapshot(why.clone()))?
                    .compiler_input(request)
                    .unwrap_or_else(|err| panic!("{name}: compiler_input failed: {err:?}"));
                compile(&input, options).map_err(|e| match e {
                    LowerError::Declined(why) => Refusal::Compiler(why),
                    LowerError::Internal(why) => panic!("{name}: {why}"),
                })
            };
            let verdict = build(VERDICT).map(|v| v.lir().unwrap().clone());
            let probe = build(PROBE).map(|p| {
                let CompiledArtifact::Probe(m) = p.artifact() else {
                    panic!("expected probe")
                };
                m.clone()
            });
            Ok(CompiledPolicies { verdict, probe })
        },
    );
    match out {
        Ok(res) => Ok(res),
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

/// Compile the named source with both check policies
pub fn recorded(name: &str) -> Result<(VerifiedModule, ProbeModule), Refusal> {
    let compiled = recorded_policies(name)?;
    Ok((compiled.verdict?, compiled.probe?))
}

type Model = (String, VerifiedModule, ProbeModule);
type ProbeEntry = (String, ProbeModule);

struct Catalog {
    models: Vec<Model>,
    probe_only: Vec<ProbeEntry>,
    probes: Vec<ProbeEntry>,
    verdict_declined: Vec<String>,
    probe_declined: Vec<String>,
    startup_stopped: Vec<String>,
    gpu_ineligible: Vec<String>,
    missing: Vec<&'static str>,
}

// models checked beside those in `model/gen`; `source` finds each one's spec and config.
// `wide_fork` is omitted because without fork-count collapsing its 2^30 copies exceed the
// simulator's fuel budget; `trace_sim` tests the fork-overflow ABI via a verified LIR module
const FIXTURES: &[&str] = &[
    "abi_faults",
    "cdot_sites",
    "generated_site",
    "numbered_misfit",
    "init_order_gpu",
    "init_order_pruned",
    "init_prop_later_error",
    "init_prop_order",
    "init_prop_then_inv",
    "lazy_union",
    "listed_runtime_effect",
    "membership_guards",
    "module_fault",
    "normalized_fn",
    "ordered_cut",
    "ordered_trace",
    "packed_queue",
    "temporary_masks",
    "pruned_builtin",
    "pruned_cup",
    "pruned_family",
    "pruning_fault",
    "runtime_effect",
    "sim_pruned_copies",
    "sym_bitset_wide",
    "variant_msgs",
    "varying_domain",
    "view_eval_error",
    "view_init_error",
    "view_record",
];

fn catalog() -> &'static Catalog {
    static MODELS: LazyLock<Catalog> = LazyLock::new(|| {
        let mut models = Vec::new();
        let mut probe_only = Vec::new();
        let mut probes = Vec::new();
        let mut verdict_declined = Vec::new();
        let mut probe_declined = Vec::new();
        let mut startup_stopped = Vec::new();
        let mut gpu_ineligible = Vec::new();
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut checked: Vec<String> = std::fs::read_dir(here.join("../../model/gen"))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "rs"))
            .map(|p| p.file_stem().unwrap().to_str().unwrap().to_owned())
            .collect();
        assert!(checked.len() >= 30, "{checked:?}");
        checked.extend(FIXTURES.iter().copied().map(str::to_owned));
        checked.sort();
        checked.dedup();
        for name in checked {
            match recorded_policies(&name) {
                Ok(CompiledPolicies { verdict, probe }) => {
                    let v = match verdict {
                        Ok(v) => match GpuModule::try_from(v.clone()) {
                            Ok(_) => Some(v),
                            Err(err) => {
                                gpu_ineligible.push(format!("{name} (verdict): {err}"));
                                None
                            }
                        },
                        Err(reason) => {
                            eprintln!("{name}: verdict declined: {reason}");
                            verdict_declined.push(name.clone());
                            None
                        }
                    };
                    let p = match probe {
                        Ok(p) => match GpuModule::try_from(p.clone()) {
                            Ok(_) => Some(p),
                            Err(err) => {
                                gpu_ineligible.push(format!("{name} (probe): {err}"));
                                None
                            }
                        },
                        Err(reason) => {
                            eprintln!("{name}: probe declined: {reason}");
                            probe_declined.push(name.clone());
                            None
                        }
                    };
                    match (v, p) {
                        (Some(v), Some(p)) => {
                            probes.push((name.clone(), p.clone()));
                            models.push((name, v, p));
                        }
                        (None, Some(p)) => {
                            probes.push((name.clone(), p.clone()));
                            probe_only.push((name, p));
                        }
                        // a probe never takes a bound from an invariant, so its layout can pass a
                        // size limit the verdict keeps. `probe_declined` names every such model,
                        // and the verdict's own module stands in for its probe
                        (Some(v), None) => {
                            let p: ProbeModule = v.clone().into();
                            probes.push((name.clone(), p.clone()));
                            models.push((name, v, p));
                        }
                        (None, None) => {}
                    }
                }
                Err(reason) => {
                    eprintln!("{name}: startup stopped: {reason}");
                    startup_stopped.push(name);
                }
            }
        }
        // a regression in a checked-in model must not go unnoticed
        let missing = [
            "abi_faults",
            "cdot_sites",
            "generated_site",
            "numbered_misfit",
            "init_order_gpu",
            "init_order_pruned",
            "init_prop_later_error",
            "init_prop_order",
            "init_prop_then_inv",
            "lazy_union",
            "listed_runtime_effect",
            "module_fault",
            "ordered_cut",
            "ordered_trace",
            "packed_queue",
            "temporary_masks",
            "pruned_builtin",
            "pruned_cup",
            "pruned_family",
            "pruning_fault",
            "runtime_effect",
            "sim_pruned_copies",
            "sym_bitset_wide",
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
                        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
                        let p: ProbeModule = m.clone().into();
                        probes.push((name.clone(), p.clone()));
                        models.push((name, m, p));
                    }
                }
            }
        }
        models.sort_by(|a, b| a.0.cmp(&b.0));
        probe_only.sort_by(|a, b| a.0.cmp(&b.0));
        probes.sort_by(|a, b| a.0.cmp(&b.0));
        verdict_declined.sort();
        probe_declined.sort();
        startup_stopped.sort();
        Catalog {
            models,
            probe_only,
            probes,
            verdict_declined,
            probe_declined,
            startup_stopped,
            gpu_ineligible,
            missing,
        }
    });
    &MODELS
}

const EXPECTED_VERDICT_DECLINED: [&str; 11] = [
    "init_prop_error_pruned",
    "live_ewd998_atd",
    "live_init_prune_div",
    "membership_guards",
    "normalized_fn",
    "pruned_seq_guard_elem",
    "pruned_seq_guard_fold",
    "pruned_seq_guard_fork",
    "pruned_seq_prop",
    "variant_msgs",
    "varying_domain",
];

const EXPECTED_PROBE_DECLINED: [&str; 4] = [
    "membership_guards",
    "normalized_fn",
    "variant_msgs",
    "varying_domain",
];

pub const EXPECTED_PROBE_ONLY: [&str; 7] = [
    "init_prop_error_pruned",
    "live_ewd998_atd",
    "live_init_prune_div",
    "pruned_seq_guard_elem",
    "pruned_seq_guard_fold",
    "pruned_seq_guard_fork",
    "pruned_seq_prop",
];

fn assert_catalog(c: &Catalog) {
    assert!(c.missing.is_empty(), "missing {:?}", c.missing);
    assert!(
        c.gpu_ineligible.is_empty(),
        "GPU-compiled modules failed GpuModule::try_from: {:?}",
        c.gpu_ineligible
    );
    assert!(
        c.startup_stopped.is_empty(),
        "unexpected startup stops: {:?}",
        c.startup_stopped
    );
    assert_eq!(c.verdict_declined, EXPECTED_VERDICT_DECLINED);
    assert_eq!(c.probe_declined, EXPECTED_PROBE_DECLINED);
    let probe_only_names: Vec<&str> = c.probe_only.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(probe_only_names, EXPECTED_PROBE_ONLY);
}

/// Both policies for trace comparisons, including external verified models
pub fn compiled_models() -> &'static [Model] {
    &catalog().models
}

/// GPU probes whose verdict declined, such as models with liveness and pruned states
pub fn probe_only_models() -> &'static [ProbeEntry] {
    &catalog().probe_only
}

/// Require every mandatory fixture independently of the external models
pub fn corpus() -> &'static [Model] {
    let c = catalog();
    assert_catalog(c);
    &c.models
}

/// All GPU probes (full verdict+probe models plus probe-only models), asserting catalog coverage
pub fn corpus_probes() -> &'static [ProbeEntry] {
    let c = catalog();
    assert_catalog(c);
    &c.probes
}
