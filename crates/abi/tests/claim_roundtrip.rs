//! Native and wire admission must agree before any model-specific replay
#![cfg(feature = "wire")]
use serde_json::{Value, json};
use std::num::NonZeroU64;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{
    BfsFrontier, ClosingTotals, DfidCounts, DfidIteration, WalkStats, WorkerStop,
};
use warpspec_abi::wire::claim::*;
use warpspec_abi::wire::{NonEmpty, RunnerSummary};
use warpspec_abi::{DeadlockAfterError, INCOMPLETE_SITE, NO_SLOT, RaisedKind};

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}
fn text(s: &str) -> NonEmpty {
    NonEmpty::try_from(s.to_owned()).unwrap()
}
fn request(search: Search) -> Request {
    Request {
        model: text("Counter/Inv"),
        words: nz(1),
        deadlock: true,
        liveness: !matches!(search, Search::Dfid { .. }),
        search,
    }
}
fn record(r: &Request, x: &SearchExit) -> Value {
    json!({"version":VERSION,"request":r,"outcome":x})
}
fn round(search: Search, x: SearchExit) -> ClosingTotals {
    let r = request(search);
    let native = ExitClaim::new(r.clone(), x.clone()).unwrap();
    assert_eq!(native.request(), &r);
    assert_eq!(native.outcome(), &x);
    assert_eq!(serde_json::to_value(&native).unwrap(), record(&r, &x));
    let bytes = serde_json::to_vec(&native).unwrap();
    assert_eq!(ExitClaim::decode(&bytes, &r).unwrap(), native);
    assert!(serde_json::from_slice::<RunnerSummary>(&bytes).is_err());
    native.unverified_totals()
}
fn reject(search: Search, x: SearchExit) {
    let r = request(search);
    let bytes = serde_json::to_vec(&record(&r, &x)).unwrap();
    assert!(
        ExitClaim::new(r.clone(), x).is_err(),
        "{}",
        String::from_utf8_lossy(&bytes)
    );
    assert!(ExitClaim::decode(&bytes, &r).is_err());
}
fn bfs(i: u64, g: u64, d: u64, q: u64, h: u64) -> ClosingTotals {
    ClosingTotals::Bfs(WorkerStop {
        initial: i,
        generated: g,
        distinct: d,
        queue: q,
        diameter: h,
    })
}
fn dfid(generated: u64, distinct: u64) -> ClosingTotals {
    ClosingTotals::Dfid(DfidCounts {
        generated,
        distinct,
    })
}
fn check() -> Check {
    Check {
        index: 0,
        name: text("Inv"),
    }
}
fn fault() -> Fault {
    Fault {
        site: 17,
        raised: RaisedKind::Module,
    }
}
fn raised() -> Predicate {
    Predicate::Raised { fault: fault() }
}
fn violated() -> Predicate {
    Predicate::Violated {}
}
fn invariant(predicate: Predicate) -> SuccessorCheck {
    SuccessorCheck::Invariant {
        which: check(),
        fate: Fate::Kept,
        predicate,
    }
}
fn init_inv(fate: Fate, predicate: Predicate) -> InitialCheck {
    InitialCheck::Invariant {
        which: check(),
        fate,
        predicate,
    }
}
fn occ(slot: u32) -> Occurrence {
    Occurrence {
        slot,
        cursor: vec![],
        copy: 0,
    }
}
fn candidate(x: u64, admission: Admission) -> Candidate {
    Candidate {
        state: vec![x],
        admission,
    }
}
fn new(x: u64) -> Candidate {
    candidate(x, Admission::New)
}
fn seen(x: u64) -> Candidate {
    candidate(x, Admission::Seen { discovery: x })
}
fn emit(slot: u32, candidate: Candidate) -> Emission {
    Emission {
        occurrence: occ(slot),
        candidate,
    }
}
fn child(n: u32) -> Emission {
    emit(n, new(n.into()))
}
fn row(parent: u64, emissions: Vec<Emission>) -> Expansion {
    Expansion {
        parent,
        visit: Visit::Dequeue,
        emissions,
    }
}
fn history(rows: Vec<Expansion>) -> History {
    History {
        roots: vec![new(0)],
        rows,
    }
}
fn worker(history: History, original: ExpansionFault, replay: ExpansionReplay) -> ExpansionExit {
    ExpansionExit {
        history,
        original,
        recovery: vec![],
        replay,
    }
}
fn stopped(history: History, f: ExpansionFault) -> SearchExit {
    SearchExit::Bfs(BfsExit::ExpansionFailure(worker(
        history,
        f,
        ExpansionReplay::Skipped(SkipReason::NotRaised),
    )))
}
fn interrupted(earlier: Vec<Event>, e: ExpansionExit) -> SearchExit {
    SearchExit::Continue(ContinueExit::Interrupted {
        earlier,
        terminal: Box::new(FatalEvent::Expansion {
            history: e.history,
            original: e.original,
        }),
        diagnostic: DiagnosticRecovery::Expansion {
            passes: e.recovery,
            replay: e.replay,
        },
    })
}
fn event(row: u64, emission: u64) -> Event {
    Event::Successor {
        row,
        emission,
        failure: invariant(violated()),
    }
}
fn replay(end: Option<ExpansionFault>, events: Vec<Event>, last: u32) -> ExpansionReplay {
    let mut emissions = vec![emit(1, seen(1))];
    emissions.extend((2..=last).map(child));
    ExpansionReplay::Bfs(DiagnosticExpansion {
        emissions,
        events,
        end,
    })
}
fn original(replay: ExpansionReplay) -> ExpansionExit {
    worker(
        history(vec![row(0, vec![child(1)])]),
        ExpansionFault::Check(invariant(raised())),
        replay,
    )
}

#[test]
fn temporary_worker_retains_fingerprints_but_not_generations() {
    let e = original(replay(None, vec![], 4));
    assert_eq!(
        round(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::ExpansionFailure(e.clone()))
        ),
        bfs(1, 2, 5, 3, 2)
    );
    assert_eq!(
        round(Search::Continue, interrupted(vec![], e)),
        bfs(1, 2, 5, 3, 2)
    );
    let e = original(replay(
        Some(ExpansionFault::Check(invariant(violated()))),
        vec![],
        2,
    ));
    assert_eq!(
        round(Search::Bfs, SearchExit::Bfs(BfsExit::ExpansionFailure(e))),
        bfs(1, 2, 3, 0, 2)
    );
    let e = original(replay(None, vec![event(0, 1)], 4));
    assert_eq!(
        round(Search::Continue, interrupted(vec![], e)),
        bfs(1, 2, 5, 3, 2)
    );
    reject(
        Search::Continue,
        interrupted(vec![event(0, 0)], original(replay(None, vec![], 4))),
    );
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::ExpansionFailure(original(
            ExpansionReplay::Skipped(SkipReason::NotRaised),
        ))),
    );
}

#[test]
fn dfid_charges_vectors_and_replays_only_before_the_bound() {
    for (limit, expected) in [(2, dfid(5, 2)), (3, dfid(9, 5))] {
        let mut e = original(ExpansionReplay::Skipped(SkipReason::BoundReached));
        e.history.rows[0].visit = Visit::Iteration {
            limit: nz(2),
            depth: nz(1),
            unchecked: 3,
        };
        let search = Search::Dfid { bound: nz(limit) };
        if limit == 3 {
            reject(
                search.clone(),
                SearchExit::Dfid(DfidExit::ExpansionFailure(e.clone())),
            );
            e.replay = ExpansionReplay::Dfid(RecordedExpansion {
                emissions: vec![emit(1, seen(1)), child(2), child(3), child(4)],
                unchecked: 0,
                end: None,
            });
        }
        assert_eq!(
            round(search, SearchExit::Dfid(DfidExit::ExpansionFailure(e))),
            expected
        );
    }
    for completion in [Completion::BoundReached, Completion::Exhausted] {
        let end = SearchExit::Dfid(DfidExit::Finished {
            bound: nz(3),
            completion,
            counts: DfidCounts {
                generated: 5,
                distinct: 4,
            },
        });
        assert_eq!(
            round(Search::Dfid { bound: nz(3) }, end.clone()),
            dfid(5, 4)
        );
        reject(Search::Dfid { bound: nz(2) }, end);
    }
}

fn snapshot(checked: Vec<Candidate>) -> InitSnapshot {
    InitSnapshot {
        checked,
        tail: InitTail::Immediate,
    }
}
fn init_raised(original: InitFault, first_pass: InitSnapshot, snapshot: InitSnapshot) -> InitExit {
    InitExit::Raised {
        original,
        first_pass,
        second_pass: InitReplay {
            snapshot,
            events: vec![],
            end: None,
        },
    }
}
#[test]
fn second_init_resets_emissions_not_queue_or_fingerprints() {
    for original in [
        InitFault::Generation(fault()),
        InitFault::Check(init_inv(Fate::Kept, raised())),
    ] {
        let i = init_raised(
            original,
            snapshot(vec![new(0), new(1), new(2)]),
            snapshot(vec![seen(0)]),
        );
        assert_eq!(
            round(Search::Bfs, SearchExit::Bfs(BfsExit::InitFailure(i))),
            bfs(1, 1, 3, 3, 1)
        );
    }
    let mut i = init_raised(
        InitFault::Check(init_inv(Fate::Kept, raised())),
        InitSnapshot {
            checked: vec![new(0)],
            tail: InitTail::Batch { remaining: 3 },
        },
        InitSnapshot {
            checked: vec![seen(0), new(1), new(2), new(3)],
            tail: InitTail::Batch { remaining: 0 },
        },
    );
    let mode = Search::Dfid { bound: nz(3) };
    assert_eq!(
        round(
            mode.clone(),
            SearchExit::Dfid(DfidExit::InitFailure(i.clone()))
        ),
        dfid(4, 4)
    );
    let InitExit::Raised { second_pass, .. } = &mut i else {
        unreachable!()
    };
    second_pass.snapshot.checked.truncate(1);
    second_pass.end = Some(InitFault::Check(init_inv(Fate::Seen, raised())));
    reject(mode, SearchExit::Dfid(DfidExit::InitFailure(i)));
}
#[test]
fn continuation_restarts_init_checks_on_seen_states() {
    let i = InitExit::Raised {
        original: InitFault::Check(init_inv(Fate::Kept, raised())),
        first_pass: InitSnapshot {
            checked: vec![new(0), new(1)],
            tail: InitTail::Deferred { remaining: 2 },
        },
        second_pass: InitReplay {
            snapshot: snapshot(vec![seen(0), seen(1)]),
            events: vec![Event::Initial {
                ordinal: 0,
                failure: init_inv(Fate::Seen, violated()),
            }],
            end: Some(InitFault::Check(init_inv(Fate::Seen, raised()))),
        },
    };
    let x = SearchExit::Continue(ContinueExit::Interrupted {
        earlier: vec![Event::Initial {
            ordinal: 0,
            failure: init_inv(Fate::Kept, violated()),
        }],
        terminal: Box::new(FatalEvent::Init(i)),
        diagnostic: DiagnosticRecovery::Trace(vec![]),
    });
    let mut invalid = x.clone();
    let SearchExit::Continue(ContinueExit::Interrupted { diagnostic, .. }) = &mut invalid else {
        unreachable!()
    };
    *diagnostic = DiagnosticRecovery::Trace(vec![recovered()]);
    reject(Search::Continue, invalid);
    assert_eq!(round(Search::Continue, x), bfs(2, 2, 2, 2, 1));
}
#[test]
fn streamed_and_whole_init_stops_and_incomplete_contents() {
    let i = InitReturn {
        original: InitFault::Incomplete(PartialState { words: vec![None] }),
        first_pass: snapshot(vec![new(0)]),
    };
    assert_eq!(
        round(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::InitFailure(InitExit::Returned(i.clone())))
        ),
        bfs(2, 2, 1, 1, 1)
    );
    let mut batch = i.clone();
    batch.first_pass.tail = InitTail::Batch { remaining: 2 };
    assert_eq!(
        round(
            Search::Dfid { bound: nz(2) },
            SearchExit::Dfid(DfidExit::InitFailure(InitExit::Returned(batch.clone())))
        ),
        dfid(4, 1)
    );
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::InitFailure(InitExit::Returned(batch))),
    );
    let mut bad = i;
    bad.original = InitFault::Incomplete(PartialState {
        words: vec![Some(1)],
    });
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::InitFailure(InitExit::Returned(bad))),
    );
}

fn frontier() -> BfsFrontier {
    BfsFrontier {
        initial: 1,
        generated: 2,
        distinct: 2,
        level: nz(2),
        width: nz(1),
    }
}
fn pause(frontier: BfsFrontier) -> SearchExit {
    SearchExit::Bfs(BfsExit::Paused(Checkpoint {
        sequence: 0,
        frontier,
    }))
}
#[test]
fn zero_based_pause_requires_a_reachable_frontier() {
    assert_eq!(
        round(Search::Bfs, pause(frontier())),
        ClosingTotals::Unavailable
    );
    reject(
        Search::Bfs,
        pause(BfsFrontier {
            width: nz(2),
            ..frontier()
        }),
    );
    reject(
        Search::Bfs,
        pause(BfsFrontier {
            level: nz(1),
            ..frontier()
        }),
    );
    let s = SearchExit::Stopped(EngineStop {
        reason: Stop::Refusal {
            reason: text("unsupported"),
        },
        progress: Progress::BfsFrontier(frontier()),
    });
    assert_eq!(
        round(Search::Continue, s.clone()),
        ClosingTotals::Unavailable
    );
    reject(Search::Dfid { bound: nz(4) }, s);
}

#[test]
fn checked_frontiers_need_a_successor_for_each_expanded_parent() {
    let f = BfsFrontier {
        initial: 2,
        generated: 3,
        distinct: 3,
        ..frontier()
    };
    let progress = |f| {
        SearchExit::Stopped(EngineStop {
            reason: Stop::Refusal {
                reason: text("unsupported"),
            },
            progress: Progress::BfsFrontier(f),
        })
    };
    for (mode, exit) in [
        (Search::Bfs, pause(f)),
        (Search::Bfs, progress(f)),
        (Search::Continue, progress(f)),
    ] {
        reject(mode.clone(), exit.clone());
        let mut r = request(mode);
        r.deadlock = false;
        assert_eq!(
            ExitClaim::new(r, exit).unwrap().unverified_totals(),
            ClosingTotals::Unavailable
        );
    }
    let enough = BfsFrontier { generated: 4, ..f };
    assert_eq!(
        round(Search::Bfs, pause(enough)),
        ClosingTotals::Unavailable
    );
    assert_eq!(
        round(Search::Continue, progress(enough)),
        ClosingTotals::Unavailable
    );
}

fn path(n: u32) -> Path {
    Path {
        initial: Initial {
            ordinal: 0,
            state: vec![0],
        },
        steps: (1..=n)
            .map(|i| Step {
                occurrence: occ(i),
                state: vec![i.into()],
            })
            .collect(),
    }
}
fn real(slot: u32) -> Edge {
    Edge::Real {
        occurrence: occ(slot),
    }
}
fn cycle() -> Lasso {
    Lasso {
        initial: 0,
        property: check(),
        nodes: (0..4)
            .map(|i| Node {
                state: vec![i.into()],
                tableau: i,
                edge: real((i + 1) % 4),
            })
            .collect(),
        close_to: 0,
        acceptance: Acceptance::Sets {
            witnesses: vec![0, 2],
        },
    }
}
fn chain() -> History {
    history((0..3).map(|i| row(i.into(), vec![child(i + 1)])).collect())
}
fn invalid_liveness_walks() -> [Vec<RecoveryPass>; 2] {
    [
        vec![recovered(); 2],
        vec![RecoveryPass::Exited {
            message: text("missing transition"),
        }],
    ]
}

#[test]
fn finite_temporal_trace_ends_before_the_worker_frontier() {
    let exit = |trace, recovery| SearchExit::Bfs(BfsExit::SafetyTemporal { trace, recovery });
    let mut f = FiniteTemporalExit {
        history: chain(),
        path: path(2),
        property: check(),
        status: TemporalStatus::Partial,
    };
    assert_eq!(
        round(Search::Bfs, exit(f.clone(), vec![recovered()])),
        bfs(1, 4, 4, 1, 4)
    );
    for recovery in invalid_liveness_walks() {
        reject(Search::Bfs, exit(f.clone(), recovery));
    }
    f.status = TemporalStatus::Complete;
    reject(Search::Bfs, exit(f.clone(), vec![recovered()]));
    f.status = TemporalStatus::Partial;
    f.path.steps[0].state = vec![9];
    reject(Search::Bfs, exit(f, vec![recovered()]));
}
#[test]
fn lasso_uses_real_transitions_and_not_product_node_count() {
    let exit = |trace, recovery| SearchExit::Bfs(BfsExit::Lasso { trace, recovery });
    let mut h = chain();
    h.rows.push(row(3, vec![emit(0, seen(0))]));
    let mut l = LassoExit {
        history: h,
        lasso: cycle(),
        status: TemporalStatus::Complete,
    };
    assert_eq!(
        round(Search::Bfs, exit(l.clone(), vec![recovered()])),
        bfs(1, 5, 4, 0, 4)
    );
    for recovery in invalid_liveness_walks() {
        reject(Search::Bfs, exit(l.clone(), recovery));
    }
    let x = SearchExit::Continue(ContinueExit::Interrupted {
        earlier: vec![Event::Initial {
            ordinal: 0,
            failure: init_inv(Fate::Kept, violated()),
        }],
        terminal: Box::new(FatalEvent::Lasso(l.clone())),
        diagnostic: DiagnosticRecovery::Trace(vec![]),
    });
    assert_eq!(round(Search::Continue, x), bfs(1, 5, 4, 0, 4));
    l.lasso.nodes.extend(cycle().nodes);
    assert_eq!(
        round(Search::Bfs, exit(l.clone(), vec![recovered()])),
        bfs(1, 5, 4, 0, 4)
    );
    l.lasso.nodes[5].state = vec![3];
    reject(Search::Bfs, exit(l.clone(), vec![recovered()]));
    l.lasso = cycle();
    l.history.rows.truncate(1);
    l.status = TemporalStatus::Partial;
    reject(Search::Bfs, exit(l, vec![recovered()]));
}

fn walks(selected_walk: Option<u64>) -> Search {
    Search::Simulate(WalkRequest {
        requested: nz(5),
        selected_walk,
    })
}
fn sim(initial: u64, generated: u64, completed_walks: u64, end: WalkEnd) -> SearchExit {
    SearchExit::Simulate(SimulationExit {
        stats: WalkStats {
            initial,
            generated,
            completed_walks,
        },
        end,
    })
}
#[test]
fn replay_selects_one_of_five_walks_and_walks_can_have_no_steps() {
    assert_eq!(
        round(walks(Some(4)), sim(1, 1, 1, WalkEnd::Completed)),
        ClosingTotals::Unavailable
    );
    assert_eq!(
        round(walks(None), sim(1, 1, 5, WalkEnd::Completed)),
        ClosingTotals::Unavailable
    );
    reject(walks(Some(5)), sim(1, 1, 1, WalkEnd::Completed));
    reject(walks(None), sim(1, 1, 1, WalkEnd::Completed));
    reject(walks(Some(0)), sim(1, 1, 5, WalkEnd::Completed));
    for (n, end) in [(0, WalkEnd::EmptyInit), (3, WalkEnd::AllPrunedInit)] {
        assert_eq!(
            round(walks(None), sim(n, n, 0, end.clone())),
            ClosingTotals::Unavailable
        );
        reject(walks(None), sim(3 - n, 3 - n, 0, end));
    }
}
#[test]
fn simulation_counts_complete_emissions_only_even_when_pruned() {
    let end = WalkEnd::Failure {
        path: path(0),
        successors: vec![],
        failure: ExpansionFault::SuccessorUnassigned {
            occurrence: occ(1),
            state: PartialState { words: vec![None] },
        },
    };
    assert_eq!(
        round(walks(None), sim(1, 1, 0, end)),
        ClosingTotals::Unavailable
    );
    let dead = WalkEnd::Failure {
        path: path(0),
        successors: path(1).steps,
        failure: ExpansionFault::Deadlock,
    };
    assert_eq!(
        round(walks(None), sim(1, 2, 0, dead.clone())),
        ClosingTotals::Unavailable
    );
    reject(walks(None), sim(1, 1, 0, dead));
    let t = WalkEnd::TemporalEvalError {
        path: path(2),
        property: check(),
        fault: fault(),
    };
    assert_eq!(
        round(walks(None), sim(1, 3, 0, t.clone())),
        ClosingTotals::Unavailable
    );
    reject(walks(None), sim(1, 2, 0, t));
    let i = WalkEnd::Init(WalkInit::Generation(fault()));
    assert_eq!(
        round(walks(None), sim(0, 0, 0, i.clone())),
        ClosingTotals::Unavailable
    );
    reject(walks(None), sim(1, 1, 0, i));
    let pruned = history(vec![row(0, vec![emit(1, candidate(1, Admission::Pruned))])]);
    assert_eq!(
        round(Search::Continue, finished(pruned.clone(), vec![])),
        bfs(1, 2, 1, 0, 1)
    );
    reject(Search::Bfs, stopped(pruned, ExpansionFault::Deadlock));
}
#[test]
fn simulation_cycle_requires_every_build_and_consistent_targets() {
    let mut l = cycle();
    assert_eq!(
        round(walks(None), sim(1, 5, 0, WalkEnd::Lasso(l.clone()))),
        ClosingTotals::Unavailable
    );
    reject(walks(None), sim(1, 2, 0, WalkEnd::Lasso(l.clone())));
    l.nodes.extend(cycle().nodes);
    l.nodes[5].state = vec![2];
    reject(walks(None), sim(1, 10, 0, WalkEnd::Lasso(l.clone())));
    l = cycle();
    l.nodes[1].edge = Edge::Stutter {};
    reject(walks(None), sim(1, 5, 0, WalkEnd::Lasso(l.clone())));
    l = cycle();
    l.close_to = 1;
    reject(walks(None), sim(1, 5, 0, WalkEnd::Lasso(l)));
}

fn finished(h: History, violations: Vec<Event>) -> SearchExit {
    SearchExit::Continue(ContinueExit::Finished {
        violations,
        counts: FinishedCounts::Recorded(h),
    })
}
#[test]
fn queue_depth_and_remaining_roots_come_from_dequeues() {
    let h = history(vec![row(0, vec![])]);
    assert_eq!(
        round(Search::Bfs, stopped(h.clone(), ExpansionFault::Deadlock)),
        bfs(1, 1, 1, 0, 1)
    );
    let mut two = h.clone();
    two.roots.push(new(1));
    assert_eq!(
        round(Search::Bfs, stopped(two.clone(), ExpansionFault::Deadlock)),
        bfs(2, 2, 2, 1, 1)
    );
    two.rows[0].parent = 1;
    reject(Search::Bfs, stopped(two, ExpansionFault::Deadlock));
    let expanded = history(vec![row(0, vec![child(1), child(2), child(3)])]);
    assert_eq!(
        round(
            Search::Bfs,
            stopped(
                expanded.clone(),
                ExpansionFault::Check(invariant(violated()))
            )
        ),
        bfs(1, 4, 4, 2, 2)
    );
    reject(
        Search::Bfs,
        stopped(expanded.clone(), ExpansionFault::Deadlock),
    );
    let next = ExpansionFault::Next {
        occurrence: occ(4),
        fault: fault(),
        deadlock: DeadlockAfterError::Reported,
    };
    let skip = ExpansionReplay::Skipped(SkipReason::ReplacedByDeadlock);
    assert_eq!(
        round(
            Search::Continue,
            interrupted(vec![], worker(h, next.clone(), skip.clone()))
        ),
        bfs(1, 1, 1, 0, 1)
    );
    reject(
        Search::Continue,
        interrupted(vec![], worker(expanded, next, skip)),
    );
}

fn branch() -> History {
    history(vec![
        row(0, vec![child(1), child(2)]),
        row(1, vec![emit(0, seen(0))]),
        row(2, vec![emit(0, seen(0))]),
    ])
}
fn action(row: u64, emission: u64, fate: Fate) -> Event {
    Event::Successor {
        row,
        emission,
        failure: SuccessorCheck::ActionProperty {
            which: check(),
            fate,
            predicate: violated(),
        },
    }
}
#[test]
fn continued_encounters_have_one_monotone_position_and_check_identity() {
    let a = event(0, 0);
    let b = event(0, 1);
    let c = action(1, 0, Fate::Seen);
    assert_eq!(
        round(
            Search::Continue,
            finished(
                branch(),
                vec![a.clone(), action(0, 0, Fate::Kept), b.clone(), c.clone()]
            )
        ),
        bfs(1, 5, 3, 0, 2)
    );
    for events in [
        vec![c.clone(), a.clone()],
        vec![a.clone(), b.clone(), action(0, 0, Fate::Kept)],
        vec![action(2, 0, Fate::Seen), c],
        vec![a.clone(), a.clone()],
        vec![b.clone(), a.clone()],
        vec![event(1, 0)],
        vec![action(0, 0, Fate::Seen)],
        vec![Event::Successor {
            row: 0,
            emission: 0,
            failure: invariant(raised()),
        }],
    ] {
        reject(Search::Continue, finished(branch(), events))
    }
    let mut renamed = b;
    let Event::Successor {
        failure: SuccessorCheck::Invariant { which, .. },
        ..
    } = &mut renamed
    else {
        unreachable!()
    };
    which.name = text("Other");
    reject(Search::Continue, finished(branch(), vec![a, renamed]));
    let x = SearchExit::Continue(ContinueExit::Finished {
        violations: vec![event(0, 0)],
        counts: FinishedCounts::Unavailable(chain()),
    });
    assert_eq!(round(Search::Continue, x), ClosingTotals::Unavailable);
}
#[test]
fn discovery_ids_copies_and_fates_are_not_independent_claims() {
    let mut h = branch();
    h.rows[1].emissions[0].candidate = new(0);
    reject(Search::Continue, finished(h, vec![]));
    let mut h = branch();
    h.rows[0].emissions[0].candidate.admission = Admission::BeforeInsertion;
    reject(Search::Continue, finished(h, vec![]));
    let mut h = branch();
    h.rows[0].emissions[1].occurrence = Occurrence { copy: 1, ..occ(1) };
    reject(Search::Continue, finished(h, vec![]));
    for o in [Occurrence { copy: 23, ..occ(1) }, occ(NO_SLOT)] {
        let mut h = branch();
        h.rows[0].emissions[0].occurrence = o;
        reject(Search::Continue, finished(h, vec![]));
    }
    let mut h = branch();
    h.rows[0].emissions[1] = Emission {
        occurrence: Occurrence { copy: 1, ..occ(1) },
        candidate: seen(1),
    };
    h.rows.pop();
    assert_eq!(
        round(
            Search::Continue,
            finished(h, vec![event(0, 0), action(0, 1, Fate::Seen)])
        ),
        bfs(1, 4, 2, 0, 2)
    );
}

#[test]
fn envelope_is_named_versioned_and_cannot_downgrade_to_a_summary() {
    let r = request(Search::Bfs);
    let value = record(&r, &pause(frontier()));
    let bytes = serde_json::to_vec(&value).unwrap();
    for i in 0..bytes.len() {
        assert!(ExitClaim::decode(&bytes[..i], &r).is_err())
    }
    let mut other = r.clone();
    other.deadlock = false;
    assert!(matches!(
        ExitClaim::decode(&bytes, &other),
        Err(ClaimError::WrongMode)
    ));
    for (pointer, replacement) in [
        ("/request/search/kind", json!(0)),
        ("/outcome/kind", json!(1)),
        ("/outcome/data/kind", json!(5)),
        ("/outcome/data/data", json!([0, frontier()])),
        ("/outcome/data/data/frontier", json!([1, 2, 2, 1, 2])),
        ("/request/words", json!(0)),
    ] {
        let mut bad = value.clone();
        *bad.pointer_mut(pointer).unwrap() = replacement;
        for expected in [&r, &other] {
            assert!(
                matches!(
                    ExitClaim::decode(&serde_json::to_vec(&bad).unwrap(), expected),
                    Err(ClaimError::Malformed(_))
                ),
                "{pointer}"
            );
        }
    }
    let raw = value.to_string();
    for bad in [
        format!("{raw}true"),
        raw.replace("\"version\":1", "\"version\":1,\"version\":1"),
        raw.replace("\"width\":1", "\"width\":1,\"width\":1"),
        raw.replace(
            "\"kind\":\"paused\"",
            "\"kind\":\"paused\",\"kind\":\"paused\"",
        ),
    ] {
        assert!(ExitClaim::decode(bad.as_bytes(), &r).is_err(), "{bad}");
    }
    assert!(matches!(
        ExitClaim::decode(br#"{"version":2,"future":1}"#, &r),
        Err(ClaimError::Version(2))
    ));
    let mut mixed = value;
    mixed["status"] = json!("ok");
    let data = serde_json::to_vec(&mixed).unwrap();
    assert!(ExitClaim::decode(&data, &r).is_err());
    assert!(serde_json::from_slice::<RunnerSummary>(&data).is_err());
}
#[test]
fn no_extra_counts_or_progress_can_override_the_stop() {
    let r = request(Search::Bfs);
    let x = stopped(history(vec![row(0, vec![])]), ExpansionFault::Deadlock);
    for totals in [
        bfs(1, 2, 2, 1, 2),
        bfs(2, 2, 2, 0, 1),
        bfs(1, 4, 4, 0, 4),
        bfs(1, 3, 1, 0, 1),
    ] {
        let ClosingTotals::Bfs(t) = totals else {
            unreachable!()
        };
        let mut raw = record(&r, &x);
        raw["outcome"]["data"]["data"]["counts"] = json!(t);
        assert!(ExitClaim::decode(&serde_json::to_vec(&raw).unwrap(), &r).is_err());
    }
    let mut raw = record(&r, &x);
    raw["outcome"]["data"]["data"]["progress"] = json!(Progress::BfsFrontier(frontier()));
    assert!(ExitClaim::decode(&serde_json::to_vec(&raw).unwrap(), &r).is_err());
    let x = SearchExit::Startup(Startup::Assumption {
        message: text("false"),
    });
    assert_eq!(round(Search::Bfs, x), ClosingTotals::Unavailable);
    let x = SearchExit::Stopped(EngineStop {
        reason: Stop::Encoding {
            site: nz(INCOMPLETE_SITE),
        },
        progress: Progress::Unavailable,
    });
    reject(Search::Bfs, x);
}
#[test]
fn failed_recovery_suppresses_replay_and_keeps_its_own_effects() {
    let mut e = original(ExpansionReplay::Skipped(SkipReason::RecoveryExited));
    e.history.rows.push(row(1, vec![child(2)]));
    e.recovery = vec![
        recovered(),
        RecoveryPass::Exited {
            message: text("missing transition"),
        },
    ];
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::ExpansionFailure(e.clone())),
    );
    e.recovery.remove(0);
    assert_eq!(
        round(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::ExpansionFailure(e.clone()))
        ),
        bfs(1, 3, 3, 0, 3)
    );
    e.replay = replay(None, vec![], 4);
    reject(Search::Bfs, SearchExit::Bfs(BfsExit::ExpansionFailure(e)));
}

#[test]
fn initial_parents_cannot_exit_during_recovery() {
    let mut e = original(ExpansionReplay::Skipped(SkipReason::RecoveryExited));
    e.recovery.push(RecoveryPass::Exited {
        message: text("missing"),
    });
    for failure in [e.original.clone(), temporal_next()] {
        e.original = failure;
        reject(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::ExpansionFailure(e.clone())),
        );
        reject(Search::Continue, interrupted(vec![], e.clone()));
    }
    e.original = ExpansionFault::Check(invariant(raised()));
    e.recovery = vec![RecoveryPass::Interrupted { fault: fault() }];
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::ExpansionFailure(e.clone())),
    );
    e.replay = replay(None, vec![], 1);
    assert_eq!(
        round(Search::Bfs, SearchExit::Bfs(BfsExit::ExpansionFailure(e))),
        bfs(1, 2, 2, 0, 2)
    );
}

#[test]
fn recovery_limits_follow_the_printer_and_worker_walks() {
    let mut e = original(replay(None, vec![], 1));
    e.recovery = vec![recovered(); 2];
    assert_eq!(
        round(Search::Continue, interrupted(vec![], e.clone())),
        bfs(1, 2, 2, 0, 2)
    );
    e.recovery.push(recovered());
    reject(Search::Continue, interrupted(vec![], e.clone()));
    e.history.rows.push(row(1, vec![]));
    e.original = ExpansionFault::Next {
        occurrence: occ(1),
        fault: fault(),
        deadlock: DeadlockAfterError::Reported,
    };
    e.replay = ExpansionReplay::Skipped(SkipReason::ReplacedByDeadlock);
    assert_eq!(
        round(Search::Continue, interrupted(vec![], e.clone())),
        bfs(1, 2, 2, 0, 2)
    );
    e.recovery.push(recovered());
    reject(Search::Continue, interrupted(vec![], e));
}

#[test]
fn initial_and_successor_checks_obey_their_own_scan_rules() {
    let initial = |index| Event::Initial {
        ordinal: 0,
        failure: InitialCheck::Invariant {
            which: Check {
                index,
                name: text(if index == 0 { "Inv" } else { "Other" }),
            },
            fate: Fate::Kept,
            predicate: violated(),
        },
    };
    let first = initial(0);
    let second = initial(1);
    assert_eq!(
        round(
            Search::Continue,
            finished(branch(), vec![first.clone(), second.clone()])
        ),
        bfs(1, 5, 3, 0, 2)
    );
    reject(
        Search::Continue,
        finished(branch(), vec![second, first.clone()]),
    );
    reject(
        Search::Continue,
        finished(branch(), vec![event(0, 0), first]),
    );
    let mut another = event(0, 0);
    let Event::Successor {
        failure: SuccessorCheck::Invariant { which, .. },
        ..
    } = &mut another
    else {
        unreachable!()
    };
    which.index = 1;
    reject(
        Search::Continue,
        finished(branch(), vec![event(0, 0), another]),
    );
    let mut h = history(vec![
        row(0, vec![emit(0, seen(0))]),
        row(1, vec![emit(1, seen(1))]),
    ]);
    h.roots.push(new(1));
    assert_eq!(
        round(
            Search::Continue,
            finished(
                h.clone(),
                vec![
                    initial(0),
                    Event::Initial {
                        ordinal: 1,
                        failure: init_inv(Fate::Kept, violated())
                    }
                ]
            )
        ),
        bfs(2, 4, 2, 0, 1)
    );
    h.roots[1] = seen(0);
    reject(
        Search::Continue,
        finished(
            h,
            vec![Event::Initial {
                ordinal: 1,
                failure: init_inv(Fate::Kept, violated()),
            }],
        ),
    );
}

#[test]
fn simulation_and_worker_place_unassigned_on_opposite_sides_of_the_increment() {
    let failure = ExpansionFault::SuccessorUnassigned {
        occurrence: occ(0),
        state: PartialState { words: vec![None] },
    };
    assert_eq!(
        round(
            Search::Bfs,
            stopped(history(vec![row(0, vec![])]), failure.clone())
        ),
        bfs(1, 2, 1, 0, 1)
    );
    reject(
        walks(None),
        sim(
            1,
            2,
            0,
            WalkEnd::Failure {
                path: path(0),
                successors: vec![],
                failure,
            },
        ),
    );
    let mut inv = init_inv(Fate::Pruned, violated());
    for accepted in [false, true] {
        let x = sim(
            2,
            2,
            0,
            WalkEnd::Init(WalkInit::Check {
                initial: path(0).initial,
                failure: inv.clone(),
            }),
        );
        if accepted {
            assert_eq!(round(walks(None), x), ClosingTotals::Unavailable)
        } else {
            reject(walks(None), x)
        }
        inv = init_inv(Fate::Kept, violated());
    }
}
#[test]
fn dfid_marks_require_the_active_stack_and_a_new_iteration_to_reexpand() {
    let iteration = |limit, depth| Visit::Iteration {
        limit: nz(limit),
        depth: nz(depth),
        unchecked: 0,
    };
    let mut h = history(vec![
        Expansion {
            parent: 0,
            visit: iteration(2, 1),
            emissions: vec![child(1)],
        },
        Expansion {
            parent: 0,
            visit: iteration(3, 1),
            emissions: vec![emit(1, seen(1))],
        },
        Expansion {
            parent: 1,
            visit: iteration(3, 2),
            emissions: vec![],
        },
    ]);
    let mode = Search::Dfid { bound: nz(3) };
    let exit = |h| {
        SearchExit::Dfid(DfidExit::ExpansionFailure(worker(
            h,
            ExpansionFault::Deadlock,
            ExpansionReplay::Skipped(SkipReason::NotRaised),
        )))
    };
    assert_eq!(round(mode.clone(), exit(h.clone())), dfid(3, 2));
    h.rows[2].visit = iteration(3, 1);
    reject(mode.clone(), exit(h.clone()));
    h.rows[2].visit = iteration(3, 2);
    h.rows[1].visit = iteration(2, 1);
    reject(mode, exit(h));
}
#[test]
fn arrival_at_a_finished_queue_and_fault_sites_are_checked_natively() {
    let ClosingTotals::Bfs(t) = bfs(1, 5, 3, 0, 2) else {
        unreachable!()
    };
    assert_eq!(
        round(Search::Bfs, SearchExit::Bfs(BfsExit::Finished(t))),
        ClosingTotals::Bfs(t)
    );
    for bad in [
        WorkerStop { queue: 1, ..t },
        WorkerStop { diameter: 4, ..t },
        WorkerStop { generated: 2, ..t },
    ] {
        reject(Search::Bfs, SearchExit::Bfs(BfsExit::Finished(bad)));
    }
    for f in [
        Fault {
            site: INCOMPLETE_SITE,
            ..fault()
        },
        Fault {
            raised: RaisedKind::Unknown,
            ..fault()
        },
    ] {
        let mut e = original(replay(None, vec![], 4));
        e.original = ExpansionFault::Check(invariant(Predicate::Raised { fault: f }));
        reject(Search::Bfs, SearchExit::Bfs(BfsExit::ExpansionFailure(e)));
    }
}

fn recovered() -> RecoveryPass {
    RecoveryPass::Recovered {
        prints: vec!["x".into()],
        writes: vec![RegisterWrite {
            register: 1,
            value: 2,
        }],
    }
}

#[test]
fn only_the_first_action_failure_per_emission_is_reported() {
    let first = action(0, 0, Fate::Kept);
    let second = |emission| Event::Successor {
        row: 0,
        emission,
        failure: SuccessorCheck::ActionProperty {
            which: Check {
                index: 1,
                name: text("Other"),
            },
            fate: Fate::Kept,
            predicate: violated(),
        },
    };
    reject(
        Search::Continue,
        finished(branch(), vec![first.clone(), second(0)]),
    );
    assert_eq!(
        round(Search::Continue, finished(branch(), vec![first, second(1)])),
        bfs(1, 5, 3, 0, 2)
    );
}

#[test]
fn a_second_level_frontier_can_only_have_initial_parents() {
    reject(
        Search::Bfs,
        pause(BfsFrontier {
            generated: 3,
            distinct: 3,
            ..frontier()
        }),
    );
}

#[test]
fn partial_lasso_stutters_only_after_dequeue() {
    let mut l = cycle();
    l.nodes[3].edge = Edge::Stutter {};
    l.close_to = 3;
    l.acceptance = Acceptance::Sets { witnesses: vec![3] };
    let mut h = chain();
    let exit = |history| {
        SearchExit::Bfs(BfsExit::Lasso {
            trace: LassoExit {
                history,
                status: TemporalStatus::Partial,
                lasso: l.clone(),
            },
            recovery: vec![recovered()],
        })
    };
    reject(Search::Bfs, exit(h.clone()));
    h.rows.push(row(3, vec![child(4)]));
    assert_eq!(round(Search::Bfs, exit(h)), bfs(1, 5, 5, 1, 5));
}

fn temporal_next() -> ExpansionFault {
    ExpansionFault::TemporalNext {
        edge: Edge::Stutter {},
        atom: check(),
        fault: fault(),
    }
}

#[test]
fn continued_deadlock_recovers_before_temporal_failure() {
    let exited = RecoveryPass::Exited {
        message: text("missing transition"),
    };
    for (rows, walks, expected) in [
        (vec![row(0, vec![])], 1, bfs(1, 1, 1, 0, 1)),
        (
            vec![row(0, vec![child(1)]), row(1, vec![])],
            3,
            bfs(1, 2, 2, 0, 2),
        ),
    ] {
        let mut e = worker(
            history(rows),
            temporal_next(),
            ExpansionReplay::Bfs(DiagnosticExpansion {
                emissions: vec![],
                events: vec![],
                end: Some(ExpansionFault::Deadlock),
            }),
        );
        for count in 0..=walks + 1 {
            e.recovery = vec![recovered(); count];
            let exit = interrupted(vec![], e.clone());
            if count == walks {
                assert_eq!(round(Search::Continue, exit), expected);
            } else {
                reject(Search::Continue, exit);
            }
        }
        e.replay = ExpansionReplay::Skipped(SkipReason::RecoveryExited);
        for index in 0..walks {
            e.recovery = vec![recovered(); index];
            e.recovery.push(exited.clone());
            let exit = interrupted(vec![], e.clone());
            if walks == 3 && index != 1 {
                assert_eq!(round(Search::Continue, exit), expected);
            } else {
                reject(Search::Continue, exit);
            }
            e.recovery.push(recovered());
            reject(Search::Continue, interrupted(vec![], e.clone()));
        }
    }
}

#[test]
fn deadlock_precedes_liveness_and_diagnostics_skip_liveness() {
    let exit = |emissions, diagnostic| {
        SearchExit::Bfs(BfsExit::ExpansionFailure(worker(
            history(vec![row(0, emissions)]),
            temporal_next(),
            diagnostic,
        )))
    };
    reject(
        Search::Bfs,
        exit(
            vec![],
            ExpansionReplay::Bfs(DiagnosticExpansion {
                emissions: vec![child(1)],
                events: vec![],
                end: None,
            }),
        ),
    );
    reject(
        Search::Bfs,
        exit(
            vec![child(1)],
            ExpansionReplay::Skipped(SkipReason::Cleared),
        ),
    );
    assert_eq!(
        round(Search::Bfs, exit(vec![child(1)], replay(None, vec![], 1))),
        bfs(1, 2, 2, 1, 2)
    );
    let mut e = original(replay(None, vec![], 1));
    e.original = temporal_next();
    assert_eq!(
        round(Search::Continue, interrupted(vec![], e.clone())),
        bfs(1, 2, 2, 1, 2)
    );
    e.history.rows.push(row(1, vec![child(2)]));
    e.recovery.push(RecoveryPass::Exited {
        message: text("missing"),
    });
    e.replay = ExpansionReplay::Skipped(SkipReason::RecoveryExited);
    assert_eq!(
        round(Search::Bfs, SearchExit::Bfs(BfsExit::ExpansionFailure(e))),
        bfs(1, 3, 3, 1, 3)
    );
    for diagnostic in [
        replay(Some(temporal_next()), vec![], 1),
        ExpansionReplay::Bfs(DiagnosticExpansion {
            emissions: vec![],
            events: vec![],
            end: None,
        }),
    ] {
        reject(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::ExpansionFailure(original(diagnostic))),
        );
    }
}

#[test]
fn liveness_can_clear_only_an_earlier_latched_bfs_error() {
    let earlier = original(ExpansionReplay::Skipped(SkipReason::Cleared));
    let mut next = earlier.clone();
    next.original = ExpansionFault::Next {
        occurrence: occ(2),
        fault: fault(),
        deadlock: DeadlockAfterError::NotReported,
    };
    let mut constraint = earlier.clone();
    constraint.history.rows[0].emissions[0].candidate.admission = Admission::BeforeInsertion;
    constraint.original = ExpansionFault::Check(SuccessorCheck::Constraint {
        which: check(),
        fault: fault(),
    });
    for (e, totals) in [
        (earlier, bfs(1, 2, 2, 0, 2)),
        (next, bfs(1, 2, 2, 1, 2)),
        (constraint, bfs(1, 2, 1, 0, 1)),
    ] {
        reject(Search::Continue, interrupted(vec![], e.clone()));
        let exit = SearchExit::Bfs(BfsExit::ExpansionFailure(e));
        let mut r = request(Search::Bfs);
        r.liveness = false;
        assert!(ExitClaim::new(r, exit.clone()).is_err());
        assert_eq!(round(Search::Bfs, exit), totals);
    }
}

#[test]
fn dfid_requires_direct_replay_before_the_bound() {
    let search = Search::Dfid { bound: nz(3) };
    let mut e = original(ExpansionReplay::Dfid(RecordedExpansion {
        emissions: vec![],
        unchecked: 0,
        end: None,
    }));
    e.history.rows[0].visit = Visit::Iteration {
        limit: nz(2),
        depth: nz(1),
        unchecked: 0,
    };
    let exit = |e| SearchExit::Dfid(DfidExit::ExpansionFailure(e));
    reject(search.clone(), exit(e.clone()));
    e.replay = ExpansionReplay::Dfid(RecordedExpansion {
        emissions: vec![emit(1, seen(1))],
        unchecked: 0,
        end: Some(temporal_next()),
    });
    reject(search.clone(), exit(e.clone()));
    e.replay = ExpansionReplay::Dfid(RecordedExpansion {
        emissions: vec![emit(1, seen(1))],
        unchecked: 0,
        end: None,
    });
    assert_eq!(round(search.clone(), exit(e.clone())), dfid(3, 2));
    e.recovery.push(recovered());
    reject(search.clone(), exit(e.clone()));
    e.recovery = vec![RecoveryPass::Exited {
        message: text("missing"),
    }];
    e.replay = ExpansionReplay::Skipped(SkipReason::RecoveryExited);
    reject(search, exit(e));
}

#[test]
fn dfid_exhaustion_requires_an_iteration_even_without_roots() {
    for distinct in [0, 1] {
        let exit = |bound| {
            SearchExit::Dfid(DfidExit::Finished {
                bound: nz(bound),
                completion: Completion::Exhausted,
                counts: DfidCounts {
                    generated: distinct * bound,
                    distinct,
                },
            })
        };
        reject(Search::Dfid { bound: nz(1) }, exit(1));
        assert_eq!(
            round(Search::Dfid { bound: nz(2) }, exit(2)),
            dfid(2 * distinct, distinct)
        );
    }
}

#[test]
fn dfid_cannot_start_with_liveness_or_reach_a_bound_without_an_iteration() {
    let finished = |bound, distinct| {
        SearchExit::Dfid(DfidExit::Finished {
            bound: nz(bound),
            completion: Completion::BoundReached,
            counts: DfidCounts {
                generated: 1,
                distinct,
            },
        })
    };
    let mode = Search::Dfid { bound: nz(2) };
    reject(Search::Dfid { bound: nz(1) }, finished(1, 1));
    reject(mode.clone(), finished(2, 0));
    let progress = |iteration| {
        SearchExit::Stopped(EngineStop {
            reason: Stop::Refusal {
                reason: text("unsupported"),
            },
            progress: Progress::DfidIteration(DfidIteration {
                iteration: nz(iteration),
                bound: nz(2),
                counts: DfidCounts {
                    generated: 1,
                    distinct: 1,
                },
            }),
        })
    };
    reject(mode.clone(), progress(1));
    assert_eq!(round(mode.clone(), progress(2)), ClosingTotals::Unavailable);
    let mut r = request(mode);
    r.liveness = true;
    let x = finished(2, 1);
    assert!(matches!(
        ExitClaim::new(r.clone(), x.clone()),
        Err(ClaimError::WrongMode)
    ));
    assert!(matches!(
        ExitClaim::decode(&serde_json::to_vec(&record(&r, &x)).unwrap(), &r),
        Err(ClaimError::WrongMode)
    ));
    for temporal in [
        BfsExit::Lasso {
            trace: LassoExit {
                history: chain(),
                lasso: cycle(),
                status: TemporalStatus::Partial,
            },
            recovery: vec![recovered()],
        },
        BfsExit::SafetyTemporal {
            trace: FiniteTemporalExit {
                history: chain(),
                path: path(2),
                property: check(),
                status: TemporalStatus::Partial,
            },
            recovery: vec![recovered()],
        },
    ] {
        let mut bad = record(&r, &x);
        bad["outcome"]["data"] = json!(temporal);
        assert!(matches!(
            ExitClaim::decode(&serde_json::to_vec(&bad).unwrap(), &r),
            Err(ClaimError::Malformed(_))
        ));
    }
}

#[test]
fn missing_nullable_field_is_a_malformed_shape_not_bad_evidence() {
    let r = request(walks(None));
    let mut value = record(&r, &sim(1, 1, 5, WalkEnd::Completed));
    let settings = value["request"]["search"]["data"].as_object_mut().unwrap();
    assert_eq!(settings.remove("selected_walk"), Some(Value::Null));
    assert!(matches!(
        ExitClaim::decode(&serde_json::to_vec(&value).unwrap(), &r),
        Err(ClaimError::Malformed(_))
    ));
}
