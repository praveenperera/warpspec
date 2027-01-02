//! Init branches before the last assignment, then tests remaining predicates as Booleans

#[path = "support/harness.rs"]
mod harness;
#[path = "support/pipeline.rs"]
mod pipeline;
#[path = "../src/runner.rs"]
pub mod runner;

use std::num::NonZeroU64;

use harness::{AUTO_COLD, json, run};
use pipeline::Fixture;
use runner::jit::JitRun;
use serde_json::json;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{InitBatch, WalkStats, WorkerStop};
use warpspec_abi::wire::claim::{
    Admission, BfsExit, Candidate, Check, EngineStop, InitExit, InitFault, InitTail, Initial,
    InitialCheck, Predicate, Progress, Request, Search, SearchExit, SimulationExit, Stop, WalkEnd,
    WalkInit, WalkRequest,
};
use warpspec_abi::wire::{ProposedEffects, ProposedPrints};
use warpspec_cranelift::{ModelImage, wscode::Artifact};
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_lir::{
    VerifiedModule,
    build::{StagedVal as V, invariant_entry},
    ir::{HostFn, Int, Stmt},
    verify,
};

const DISJUNCTION_FIRST: &str = r"(TLCSet(1, 3) \/ TLCSet(1, 4)) /\ x = 0";
const ASSIGNMENT_FIRST: &str = r"x = 0 /\ (TLCSet(1, 3) \/ TLCSet(1, 4))";
const ORDERS: [(&str, u64, i64); 2] = [(DISJUNCTION_FIRST, 2, 4), (ASSIGNMENT_FIRST, 1, 3)];

#[test]
fn register_writes_follow_the_order_of_initial_emissions() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("DuplicateInit.tla");
    std::fs::write(spec.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for (init, emitted, last) in ORDERS {
        std::fs::write(
            &spec,
            format!(
                r"---- MODULE DuplicateInit ----
EXTENDS TLC
VARIABLE x
Init == {init}
Next == PrintT(TLCGet(1)) /\ UNCHANGED x
====
"
            ),
        )
        .unwrap();
        for backend in [AUTO_COLD, "interp"] {
            let out = run(&[
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let report = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {report}");
            assert_eq!(report["result"], "ok");
            assert_eq!(report["stats"]["init_generated"], emitted);
            assert_eq!(report["stats"]["init"], 1);
            assert_eq!(report["stats"]["generated"], emitted + 1);
            assert_eq!(report["stats"]["distinct"], 1);
            assert_eq!(report["stats"]["depth"], 1);
            assert_eq!(report["prints"], json!([last.to_string()]));
            assert!(report["trace"].is_null());
        }
    }
}

#[derive(Clone, Copy)]
enum Invariant {
    State(&'static str),
    Register(i64),
}

// the source compiler declines TLCGet in an invariant, even with runtime effects
// granted. Supply only that check as verified LIR, retaining the generated Init,
// constraint effects, dispatchers and successor code
fn register_image(module: &VerifiedModule, expected: i64) -> Artifact {
    let mut lir = module.clone().into_module();
    let name = invariant_entry(1);
    let inv = lir.funcs.iter_mut().find(|f| f.name == name).unwrap();
    let present = V::host(HostFn::RegHas, vec![V::u64(0), V::i64(1)]).unwrap();
    let read = V::host(HostFn::RegGet, vec![V::u64(0), V::i64(1)]).unwrap();
    let pass = present.and(read.eq(V::i64(expected)).unwrap()).unwrap();
    let code = pass.logical_not().unwrap().cast(Int::U32).unwrap();
    inv.body.stmts = vec![Stmt::Return(Some(code.into_expr()))];
    let checked = verify(lir).unwrap();
    let image = Artifact {
        model: ModelImage::compile(&checked, true).unwrap(),
        live: None,
    };
    assert!(image.matches_module(&checked));
    assert!(!image.matches_module(module));
    image
}

fn compiled(init: &str, invariant: Invariant, keep: &str, search: Search) -> HostExit {
    let inv = match invariant {
        Invariant::State(expr) => expr,
        Invariant::Register(_) => "x = x",
    };
    let spec = format!(
        "---- MODULE Replay ----
EXTENDS Naturals, TLC
VARIABLE x
Init == {init}
Next == UNCHANGED x
Inv == {inv}
Keep == {keep}
====
"
    );
    let package = Fixture::load(
        "Replay",
        &spec,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Keep\n",
    )
    .unwrap()
    .compile(
        CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime)),
        Default::default(),
    )
    .unwrap();
    let meta = &package.lir().unwrap().meta;
    assert!(meta.runtime);
    let generated = meta.init_generated;
    let request = Request {
        startup: package.startup_id(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: package.encoding(),
        model: "Replay".to_owned().try_into().unwrap(),
        words: NonZeroU64::new(meta.words).unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: true,
        search,
    };
    let run = match invariant {
        Invariant::State(_) => JitRun::new(&package, &request),
        Invariant::Register(expected) => JitRun::with_image(&package, &request, || {
            Some(register_image(package.lir().unwrap(), expected))
        }),
    };
    let exit = run.unwrap().search_with(&Default::default()).unwrap();
    if let SearchExit::Simulate(walk) = exit.claim().outcome() {
        assert_eq!(walk.stats.initial, generated);
    }
    exit
}

fn recorded(value: i64) -> Registers {
    Registers::Recorded(ProposedEffects {
        registers: vec![(1, value)],
        after_init: None,
        prints: ProposedPrints {
            initial: Vec::new(),
            search: Some(Default::default()),
        },
        rows: Default::default(),
    })
}

#[test]
fn compiled_bfs_checks_the_first_occurrence_but_keeps_the_last_write() {
    for (init, initial, last) in ORDERS {
        for invariant in [Invariant::State("x = 0"), Invariant::Register(3)] {
            let (claim, registers, seen) =
                compiled(init, invariant, "TRUE", Search::Bfs).into_parts();
            assert_eq!(
                claim.outcome(),
                &SearchExit::Bfs(BfsExit::Finished {
                    roots: 1,
                    totals: WorkerStop {
                        initial,
                        generated: initial + 1,
                        distinct: 1,
                        queue: 0,
                        diameter: 1,
                    },
                }),
            );
            assert_eq!(registers, recorded(last));
            assert_eq!(
                seen,
                SeenStates::Recorded {
                    states: vec![vec![0]]
                }
            );
        }
    }
}

fn violation() -> InitialCheck {
    InitialCheck::Invariant {
        which: Check {
            index: 0,
            name: "Inv".to_owned().try_into().unwrap(),
        },
        fate: Fate::Kept,
        predicate: Predicate::Violated {},
    }
}

#[test]
fn compiled_bfs_stops_before_the_duplicate_write_on_failure() {
    let (claim, registers, _) = compiled(
        DISJUNCTION_FIRST,
        Invariant::Register(4),
        "TRUE",
        Search::Bfs,
    )
    .into_parts();
    assert_eq!(
        claim.outcome(),
        &SearchExit::Bfs(BfsExit::InitFailure(InitExit {
            checked: vec![Candidate {
                state: vec![0],
                admission: Admission::New
            }],
            tail: InitTail::Immediate,
            failure: InitFault::Check(violation()),
        }))
    );
    assert_eq!(registers, recorded(3));
}

const WALK: WalkRequest = WalkRequest {
    seed: 1,
    depth: std::num::NonZeroU64::MIN,
    workers: std::num::NonZeroU32::MIN,
    requested: NonZeroU64::MIN,
    selected_walk: None,
    actions: 1,
    refuse_draws: false,
    keep_behaviors: false,
};

#[test]
fn compiled_simulation_passes_init_before_the_constraint_changes_the_register() {
    let (claim, registers, seen) = compiled(
        r"TLCSet(1, 0) /\ x = 0",
        Invariant::Register(0),
        "TLCSet(1, 9)",
        Search::Simulate(WALK),
    )
    .into_parts();
    // the host has evidence for Init, not for the random walk that follows it
    assert!(
        matches!(
            claim.outcome(),
            SearchExit::Stopped(EngineStop {
                reason: Stop::Refusal { .. },
                progress: Progress::InitBatch(InitBatch {
                    size: 1,
                    inserted: 0
                }),
            })
        ),
        "{claim:?}"
    );
    assert_eq!(registers, Registers::Unavailable {});
    assert_eq!(seen, SeenStates::Unavailable {});
}

#[test]
fn compiled_walks_apply_only_constraints_before_the_failing_state() {
    use Invariant::{Register, State};
    const ONE: &str = r"TLCSet(1, 0) /\ x = 0";
    const TWO: &str = r"TLCSet(1, 0) /\ x \in 0..1";
    const THREE: &str = r"TLCSet(1, 0) /\ x \in 0..2";
    const PRUNE_FIRST: &str = r"TLCSet(1, x + 1) /\ x # 0";
    const PRUNE_MIDDLE: &str = r"TLCSet(1, x + 1) /\ x # 1";
    for (init, inv, keep, batch, ordinal, last) in [
        (ONE, State("x # 0"), "TLCSet(1, 9)", 1, 0, 0),
        // the first invariant reads zero, the second reads the first constraint's write
        (TWO, Register(0), "TLCSet(1, 9)", 2, 1, 9),
        (TWO, Register(0), PRUNE_FIRST, 2, 1, 1),
        (TWO, State("x # 1"), PRUNE_FIRST, 2, 1, 1),
        (THREE, State("x # 1"), PRUNE_FIRST, 3, 1, 1),
        (THREE, State("x # 2"), PRUNE_MIDDLE, 3, 2, 2),
    ] {
        for search in [Search::Simulate(WALK), Search::Generate(WALK)] {
            let (claim, registers, seen) = compiled(init, inv, keep, search).into_parts();
            assert_eq!(
                claim.outcome(),
                &SearchExit::Simulate(SimulationExit {
                    stats: WalkStats {
                        initial: batch,
                        generated: batch,
                        completed_walks: 0,
                        max_depth_reached: 0,
                        total_depth: 0,
                    },
                    end: WalkEnd::Init(WalkInit::Check {
                        initial: Initial {
                            ordinal,
                            state: vec![ordinal]
                        },
                        failure: violation(),
                    }),
                }),
                "{init}, {keep}"
            );
            assert_eq!(registers, recorded(last));
            assert_eq!(seen, SeenStates::NotTracked {});
        }
    }
}
