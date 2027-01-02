use super::*;
use crate::search_counts::DfidIteration;
use serde_json::json;
use std::vec;

const ONE: NonZeroU64 = NonZeroU64::MIN;
const TWO: NonZeroU64 = NonZeroU64::new(2).unwrap();
const FRONTIER: BfsFrontier = BfsFrontier {
    initial: 1,
    generated: 1,
    distinct: 1,
    width: ONE,
    level: ONE,
};
const WORKER: WorkerStop = WorkerStop {
    initial: 1,
    generated: 1,
    distinct: 1,
    queue: 0,
    diameter: 1,
};
const BATCH: InitBatch = InitBatch {
    size: 1,
    inserted: 1,
};
const COUNTS: DfidCounts = DfidCounts {
    generated: 2,
    distinct: 1,
};

fn request(search: Search) -> Request {
    Request {
        startup: StartupId::fresh(),
        execution: ExecutionId::fresh(),
        encoding: Encoding::Scalar,
        model: NonEmpty(String::from("Counter")),
        words: ONE,
        deadlock: false,
        liveness: false,
        seen_states: false,
        search,
    }
}

fn round(search: Search, outcome: SearchExit, expected: ClosingTotals) {
    let request = request(search);
    let claim = ExitClaim::new(request.clone(), outcome.clone()).unwrap();
    let bytes = serde_json::to_vec(&claim).unwrap();
    let decoded = ExitClaim::decode(&bytes, &request).unwrap();
    assert_eq!(decoded.outcome(), &outcome);
    assert_eq!(decoded.unverified_totals(), expected);
    for end in [0, bytes.len() / 2, bytes.len() - 1] {
        assert!(matches!(
            ExitClaim::decode(&bytes[..end], &request),
            Err(ClaimError::Truncated)
        ));
    }
    let mut damaged = serde_json::to_value(&claim).unwrap();
    damaged["outcome"]["kind"] = json!("unknown");
    assert!(matches!(
        ExitClaim::decode(&serde_json::to_vec(&damaged).unwrap(), &request),
        Err(ClaimError::Malformed(_))
    ));
    let mut wrong = request;
    wrong.execution = ExecutionId::fresh();
    assert!(matches!(
        ExitClaim::decode(&bytes, &wrong),
        Err(ClaimError::WrongMode)
    ));
}

fn stopped(reason: Stop, progress: Progress) -> SearchExit {
    SearchExit::Stopped(EngineStop { reason, progress })
}

#[test]
fn only_current_discriminants_require_text() {
    let fields = json!({"provenance": 1, "phase": 2});
    assert_eq!(
        object::<_, serde_json::Value>(fields.clone()).unwrap(),
        fields
    );
    for tag in ["kind", "check", "decision"] {
        assert!(object::<_, serde_json::Value>(json!({(tag): 1})).is_err());
    }
}

#[test]
fn dispatch_measurements_ride_beside_the_outcome() {
    let request = request(Search::Bfs);
    let outcome = stopped(
        Stop::Unsettled {
            reason: NonEmpty(String::from("cannot test membership")),
            trap: None,
            stage: None,
        },
        Progress::Unavailable,
    );
    let claim = ExitClaim::new(request.clone(), outcome.clone()).unwrap();
    assert_eq!(claim.dispatch(), None);
    let mut dispatch = Dispatch::Serial;
    for workers in [0, 1, 3, 2, 1] {
        dispatch.record(workers);
    }
    let encoded = serde_json::to_vec(&claim.with_dispatch(dispatch)).unwrap();
    let decoded = ExitClaim::decode(&encoded, &request).unwrap();
    let measured = decoded.dispatch().unwrap();
    assert_eq!(measured.workers_ran(), 3);
    assert_eq!(measured.parallel_batches(), 2);
    assert_eq!(decoded.outcome(), &outcome);
}

#[test]
fn the_search_time_rides_beside_the_outcome() {
    let request = request(Search::Bfs);
    let outcome = stopped(
        Stop::Unsettled {
            reason: NonEmpty(String::from("cannot test membership")),
            trap: None,
            stage: None,
        },
        Progress::Unavailable,
    );
    let claim = ExitClaim::new(request.clone(), outcome.clone()).unwrap();
    assert_eq!(claim.seconds(), 0.0);
    let decode = |claim: &ExitClaim| {
        let encoded = serde_json::to_vec(claim).unwrap();
        ExitClaim::decode(&encoded, &request).unwrap()
    };
    assert_eq!(decode(&claim).seconds(), 0.0);
    let took = core::time::Duration::from_millis(1500);
    let decoded = decode(&claim.clone().with_elapsed(took));
    assert_eq!(decoded.seconds(), 1.5);
    assert_eq!(decoded.outcome(), &outcome);
    // a time past the field's width keeps its widest value
    let most = claim.with_elapsed(core::time::Duration::MAX);
    assert_eq!(decode(&most).seconds(), most.seconds());
}

const STAGES: [(TrapStage, &str); 5] = [
    (TrapStage::Next, "next"),
    (TrapStage::Constraint, "constraint"),
    (TrapStage::ActionConstraint, "action_constraint"),
    (TrapStage::Property, "property"),
    (TrapStage::Invariant, "invariant"),
];

#[test]
fn every_trap_reason_and_stage_survives_the_claim() {
    let site = NonZeroU64::new(crate::NO_SITE).unwrap();
    for trap in [None]
        .into_iter()
        .chain(TrapReason::ALL.into_iter().map(Some))
    {
        for stage in [None].into_iter().chain(STAGES.map(Some)) {
            let stop = Stop::from_trap_at(site, trap, stage.map(|(s, _)| s));
            let (kind, field) = match trap.map(TrapReason::class) {
                None | Some(TrapClass::Encoding) => ("encoding", "reason"),
                Some(TrapClass::Unsupported) => ("refusal", "trap"),
                Some(TrapClass::Unsettled) => ("unsettled", "trap"),
            };
            let json = serde_json::to_value(&stop).unwrap();
            assert_eq!(json["kind"], kind);
            assert_eq!(json.get(field), trap.map(|t| json!(t.as_wire())).as_ref());
            assert_eq!(json.get("stage"), stage.map(|(_, tag)| json!(tag)).as_ref());
            round(
                Search::Bfs,
                stopped(stop, Progress::Unavailable),
                ClosingTotals::Unavailable,
            );
        }
    }
}

#[test]
fn a_stop_cannot_carry_a_trap_of_another_class() {
    let text = || NonEmpty(String::from("runner stopped"));
    let site = NonZeroU64::new(crate::NO_SITE).unwrap();
    for trap in TrapReason::ALL {
        let class = trap.class();
        for (stop, admits) in [
            (
                Stop::Encoding {
                    site,
                    reason: Some(trap),
                    stage: None,
                },
                class == TrapClass::Encoding,
            ),
            (
                Stop::Refusal {
                    reason: text(),
                    trap: Some(trap),
                    stage: Some(TrapStage::Next),
                },
                class == TrapClass::Unsupported,
            ),
            (
                Stop::Unsettled {
                    reason: text(),
                    trap: Some(trap),
                    stage: None,
                },
                class == TrapClass::Unsettled,
            ),
        ] {
            let claim = ExitClaim::new(request(Search::Bfs), stopped(stop, Progress::Unavailable));
            if admits {
                claim.unwrap();
            } else {
                assert!(matches!(claim, Err(ClaimError::Evidence)), "{trap:?}");
            }
        }
    }
    for stop in [
        Stop::Refusal {
            reason: text(),
            trap: None,
            stage: Some(TrapStage::Property),
        },
        Stop::Unsettled {
            reason: text(),
            trap: None,
            stage: Some(TrapStage::Invariant),
        },
    ] {
        let claim = ExitClaim::new(request(Search::Bfs), stopped(stop, Progress::Unavailable));
        assert!(matches!(claim, Err(ClaimError::Evidence)));
    }
}

#[test]
fn malformed_trap_fields_and_versions_never_decode() {
    let request = request(Search::Bfs);
    let outcome = stopped(
        Stop::from_trap_at(ONE, Some(TrapReason::SetOrder), Some(TrapStage::Next)),
        Progress::Unavailable,
    );
    let claim = serde_json::to_value(ExitClaim::new(request.clone(), outcome).unwrap()).unwrap();
    let stop = claim
        .pointer("/outcome/data/reason")
        .expect("the stop's place in the claim")
        .clone();
    assert_eq!(stop["trap"], "set_order");
    let decode = |claim: &serde_json::Value| {
        ExitClaim::decode(&serde_json::to_vec(claim).unwrap(), &request)
    };
    decode(&claim).unwrap();
    for (field, value) in [
        ("trap", json!("set_orders")),
        ("trap", json!(2)),
        ("trap", json!(null)),
        ("stage", json!("init")),
        ("stage", json!(0)),
        ("stage", json!(null)),
        ("phase", json!("next")),
    ] {
        let mut damaged = claim.clone();
        damaged["outcome"]["data"]["reason"][field] = value.clone();
        assert!(
            matches!(decode(&damaged), Err(ClaimError::Malformed(_))),
            "{field}: {value}"
        );
    }
    let mut other_class = claim.clone();
    other_class["outcome"]["data"]["reason"]["trap"] = json!("capacity");
    assert!(matches!(decode(&other_class), Err(ClaimError::Evidence)));
    for version in [VERSION - 1, VERSION + 1] {
        let mut other = claim.clone();
        other["version"] = json!(version);
        assert!(matches!(decode(&other), Err(ClaimError::Version(v)) if v == version));
    }
}

#[test]
fn claims_bind_startup_completion_and_pause_to_the_request() {
    round(
        Search::Bfs,
        SearchExit::Startup(Startup::Assumption {
            message: NonEmpty(String::from("A")),
        }),
        ClosingTotals::Unavailable,
    );
    round(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::Finished {
            totals: WORKER,
            roots: 1,
        }),
        ClosingTotals::Bfs(WORKER),
    );
    round(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::Paused(Checkpoint {
            sequence: 0,
            roots: 1,
            frontier: FRONTIER,
        })),
        ClosingTotals::Unavailable,
    );
    round(
        Search::Dfid {
            bound: TWO,
            max_set_size: ONE,
        },
        SearchExit::Dfid(DfidExit::Finished {
            bound: TWO,
            depth: 1,
            completion: Completion::Exhausted,
            counts: COUNTS,
            initial: BATCH,
        }),
        ClosingTotals::Dfid(COUNTS),
    );
    let history = History {
        roots: vec![Candidate {
            state: vec![0],
            admission: Admission::New,
        }],
        rows: vec![Expansion {
            intermediates: 0,
            parent: 0,
            visit: Visit::Dequeue,
            emissions: vec![],
        }],
    };
    round(
        Search::Continue,
        SearchExit::Continue(ContinueExit::Finished {
            violations: vec![],
            counts: FinishedCounts::Recorded(history),
        }),
        ClosingTotals::Bfs(WORKER),
    );
    let walk = WalkRequest {
        seed: 7,
        depth: ONE,
        workers: core::num::NonZeroU32::MIN,
        requested: ONE,
        selected_walk: None,
        actions: 1,
        refuse_draws: false,
        keep_behaviors: false,
    };
    for search in [Search::Generate(walk.clone()), Search::Simulate(walk)] {
        round(
            search,
            SearchExit::Simulate(SimulationExit {
                stats: WalkStats {
                    initial: 1,
                    generated: 2,
                    completed_walks: 1,
                    max_depth_reached: 1,
                    total_depth: 1,
                },
                end: WalkEnd::Completed,
            }),
            ClosingTotals::Unavailable,
        );
    }
}

#[test]
fn progress_and_stop_payloads_survive_only_their_own_envelope() {
    let dfid = Search::Dfid {
        bound: TWO,
        max_set_size: ONE,
    };
    for (search, progress) in [
        (Search::Bfs, Progress::BeforeInit),
        (
            Search::Bfs,
            Progress::InitPrefix(InitPrefix {
                emitted: 1,
                inserted: 1,
            }),
        ),
        (Search::Bfs, Progress::BfsFrontier(FRONTIER)),
        (Search::Bfs, Progress::WorkerStop(WORKER)),
        (dfid.clone(), Progress::InitBatch(BATCH)),
        (
            dfid,
            Progress::DfidIteration(DfidIteration {
                iteration: TWO,
                bound: TWO,
                counts: COUNTS,
            }),
        ),
        (Search::Continue, Progress::Unavailable),
    ] {
        round(
            search,
            stopped(
                Stop::Capacity {
                    limit: CapacityKind::TableFull,
                },
                progress,
            ),
            ClosingTotals::Unavailable,
        );
    }
    round(
        Search::Bfs,
        stopped(
            Stop::Internal {
                message: NonEmpty(String::from("bad record")),
            },
            Progress::Unavailable,
        ),
        ClosingTotals::Unavailable,
    );
    round(
        Search::Bfs,
        stopped(
            Stop::Fork {
                path: Path {
                    initial: Initial {
                        ordinal: 0,
                        state: vec![0],
                    },
                    steps: vec![],
                },
            },
            Progress::WorkerStop(WORKER),
        ),
        ClosingTotals::Unavailable,
    );
    for trap in [None]
        .into_iter()
        .chain(TrapReason::ALL.into_iter().map(Some))
    {
        round(
            Search::Bfs,
            stopped(Stop::from_trap_at(ONE, trap, None), Progress::Unavailable),
            ClosingTotals::Unavailable,
        );
    }
}

#[test]
fn inconsistent_checkpoint_and_reserved_sites_never_reach_replay() {
    let r = request(Search::Bfs);
    let reject = |x: SearchExit| {
        let bytes =
            serde_json::to_vec(&json!({"version":VERSION,"request":r,"outcome":x})).unwrap();
        assert!(ExitClaim::new(r.clone(), x).is_err());
        assert!(ExitClaim::decode(&bytes, &r).is_err());
    };
    reject(SearchExit::Bfs(BfsExit::Paused(Checkpoint {
        sequence: 1,
        roots: 1,
        frontier: BfsFrontier {
            width: TWO,
            ..FRONTIER
        },
    })));
    for roots in [0, 2] {
        reject(SearchExit::Bfs(BfsExit::Paused(Checkpoint {
            sequence: 0,
            roots,
            frontier: FRONTIER,
        })));
    }
    reject(stopped(
        Stop::Capacity {
            limit: CapacityKind::TableFull,
        },
        Progress::InitBatch(BATCH),
    ));
    for site in [
        crate::INCOMPLETE_SITE,
        crate::COMPOSED_SITE,
        crate::GENERATED_SITE,
    ] {
        reject(stopped(
            Stop::from_trap_at(NonZeroU64::new(site).unwrap(), None, None),
            Progress::Unavailable,
        ));
    }
    for site in [crate::NO_SITE, crate::TRUNCATED_SITE, crate::FORK_SITE] {
        round(
            Search::Bfs,
            stopped(
                Stop::from_trap_at(NonZeroU64::new(site).unwrap(), None, None),
                Progress::Unavailable,
            ),
            ClosingTotals::Unavailable,
        );
    }
    assert!(serde_json::from_value::<Stop>(json!({"kind":"encoding","site":0})).is_err());
}
