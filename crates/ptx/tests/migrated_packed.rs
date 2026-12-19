// Packed scalar inputs shared by the assembler and host simulator

#[path = "../../../tests/support/pipeline.rs"]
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
use warpspec_ptx::{Target, emit, emit_simulation};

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

#[test]
fn packed_walk_emits_search_and_simulation_kernels() {
    let (m, probe) = pair(5, 3);
    assert_eq!(m.meta.words, 1);
    assert_eq!(m.meta.init, [0]);
    assert!(m.meta.pruned_lowered && !probe.meta.pruned_lowered);
    let gpu = GpuModule::try_from(m).unwrap();
    let target = Target::new(89).unwrap();
    let search = emit(&gpu, target).unwrap();
    let simulation = emit_simulation(&gpu, target).unwrap();
    assert!(search.contains(".target sm_89\n"));
    for entry in [
        "ws_seed",
        "ws_expand",
        "ws_tr_eval",
        "ws_tr_count",
        "ws_tr_emit",
    ] {
        assert!(search.contains(&format!(".entry {entry}(")), "{entry}");
    }
    for entry in [
        "ws_sim_start",
        "ws_sim_walk",
        "ws_sim_replay",
        "ws_sim_init",
    ] {
        assert!(simulation.contains(&format!(".entry {entry}(")), "{entry}");
    }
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

/// Only a capability refusal can exclude a model from the differential sweep
#[derive(Debug)]
pub enum Refusal {
    Startup(String),
    Compiler(DeclineReason),
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Startup(why) => write!(f, "startup: {why}"),
            Self::Compiler(why) => write!(f, "compiler: {why}"),
        }
    }
}

/// Compile the named source with both check policies
pub fn recorded(name: &str) -> Result<(VerifiedModule, ProbeModule), Refusal> {
    let (spec, cfg) = source(name);
    let options = CompileOptions {
        int_bits: match name {
            "abi_faults" => Some(4),
            "ewd998_n4" | "ewd998big_n4" | "ewd998p5_n4" => Some(6),
            _ => None,
        },
        ..Default::default()
    };
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{name}: startup settled")
            };
            let snapshot = ready.snapshot().unwrap();
            let build = |request| compile(&snapshot.compiler_input(request).unwrap(), options);
            Ok(build(VERDICT).and_then(|v| {
                let p = build(PROBE)?;
                let CompiledArtifact::Probe(m) = p.artifact() else {
                    panic!("expected probe")
                };
                Ok((v.lir().unwrap().clone(), m.clone()))
            }))
        },
    )
    .map_err(|e| match e {
        Stop::Unsupported(why) => Refusal::Startup(why),
        other => panic!("{name}: {other:?}"),
    })?
    .map_err(|e| match e {
        LowerError::Declined(why) => Refusal::Compiler(why),
        LowerError::Internal(why) => panic!("{name}: {why}"),
    })
}

/// WideFork's three independent choices each have one witness at x = 1 and
/// 1024 elsewhere. Encode their product directly instead of unrolling the choices
pub fn wide_fork() -> VerifiedModule {
    use warpspec_abi::{BuildOutcome, pack_build};
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Int, Pass, Ty},
        verify,
    };
    let mut m = ModuleBuilder::new();
    let word = Ty::Int(Int::U64);
    let state = Ty::Array(Box::new(word.clone()), 1);
    let code = Ty::Int(Int::U32);
    m.set_init(1, vec![0], 1)
        .set_invariants(vec!["Inv".into()], true);
    m.meta_mut().pruned_checks = true;
    m.meta_mut().pruned_lowered = true;
    m.meta_mut().pruned_property = warpspec_abi::PRUNED_PROPERTY;
    m.meta_mut().pruned_truncated = warpspec_abi::PRUNED_TRUNCATED;
    m.add_abi_model_consts().unwrap();
    for name in ["W", "SLOTS", "MASK_WORDS"] {
        m.add_u64_const(name, 1).unwrap();
    }
    let x = |s: V| s.index(V::u64(0))?.bit_and(V::u64(3));
    m.func("enabled", state.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.body()
            .ret(V::fill(x(s.get())?.lt(V::u64(3))?.cast(Int::U64)?, 1))
    })
    .unwrap();
    m.func("build", code.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        f.param("k", code.clone(), Pass::Value)?;
        let x = x(s.get())?;
        let mut b = f.body();
        b.assign(
            t.place().index(V::u64(0))?,
            x.clone().wrapping_add(V::u64(1))?,
        )?;
        let copies = 1024u32.pow(3);
        b.ret(V::select(
            x.clone().eq(V::u64(1))?,
            V::u32(pack_build(BuildOutcome::Built, 1)),
            V::select(
                x.eq(V::u64(2))?,
                V::u32(pack_build(BuildOutcome::Constrained, copies)),
                V::u32(pack_build(BuildOutcome::Built, copies)),
            )?,
        )?)
    })
    .unwrap();
    m.func("pruned", code.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.param("k", code.clone(), Pass::Value)?;
        f.param("it", state.clone(), Pass::Ref)?;
        f.body().ret(x(s.get())?.eq(V::u64(2))?.cast(Int::U32)?)
    })
    .unwrap();
    m.func("successors", code.clone(), true, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let x = x(s.get())?;
        let mut b = f.body();
        b.guard(x.clone().lt(V::u64(3))?, |b| b.ret(V::u32(0)))?;
        b.sink_generated()?;
        b.if_else(
            x.clone().eq(V::u64(2))?,
            |b| b.sink_pruned(V::u32(1)),
            |b| {
                b.sink_emit(V::fill(x.clone().wrapping_add(V::u64(1))?, 1))?;
                b.if_then(x.clone().ne(V::u64(1))?, |b| b.sink_overflow())
            },
        )?;
        b.ret(V::u32(1))
    })
    .unwrap();
    m.func("invariants_hold", code, false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(x(s.get())?.eq(V::u64(3))?.cast(Int::U32)?)
    })
    .unwrap();
    m.func("fingerprint", word, false, |f| {
        let s = f.param("s", state, Pass::Ref)?;
        f.body().ret(x(s.get())?.wrapping_add(V::u64(1))?)
    })
    .unwrap();
    verify(m.finish().unwrap()).unwrap()
}

/// Both policies of each packed input, including external verified models
pub fn corpus() -> &'static [(String, VerifiedModule, ProbeModule)] {
    static MODELS: LazyLock<Vec<(String, VerifiedModule, ProbeModule)>> = LazyLock::new(|| {
        let mut models = Vec::new();
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let names = |dir: &Path| {
            std::fs::read_dir(dir)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|p| p.extension().is_some_and(|x| x == "rs"))
                .map(|p| p.file_stem().unwrap().to_str().unwrap().to_owned())
                .collect::<Vec<_>>()
        };
        let mut checked = names(&here.join("../../model/gen"));
        assert!(checked.len() >= 30, "{checked:?}");
        checked.extend(names(&here.join("fixtures")));
        checked.sort();
        checked.dedup();
        for name in checked {
            // the multiplicity test uses the packed ABI instead of enumerating a billion copies
            if name == "wide_fork" {
                let m = wide_fork();
                models.push((name, m.clone(), m.into()));
                continue;
            }
            match recorded(&name) {
                Ok((v, p)) => models.push((name, v, p)),
                Err(reason) => eprintln!("{name}: declined: {reason}"),
            }
        }
        // a regression in a checked-in model must not be hidden by the generated walks
        for required in [
            "abi_faults",
            "init_order_gpu",
            "init_order_pruned",
            "pruning_fault",
            "sim_pruned_copies",
            "view_eval_error",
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
            "wide_fork",
        ] {
            assert!(
                models.iter().any(|(name, _, _)| name == required),
                "missing {required}"
            );
        }
        // cross packed field boundaries with several positions of the failing cursor
        for n in [15, 16, 31, 32, 63, 64, 127, 128] {
            for step in [1, 2, 3, 5] {
                let (v, p) = pair(n, step);
                models.push((format!("walk_{n}_{step}"), v, p));
            }
        }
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
        models
    });
    &MODELS
}
