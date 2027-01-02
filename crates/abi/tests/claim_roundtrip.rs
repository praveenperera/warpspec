//! Native and wire admission must agree before any model-specific replay
#![cfg(feature = "wire")]
use serde_json::{Value, json};
use std::num::NonZeroU64;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{
    BfsFrontier, ClosingTotals, DfidCounts, DfidIteration, WalkRoots, WalkStats, WorkerStop,
};
use warpspec_abi::wire::claim::*;
use warpspec_abi::wire::{NonEmpty, RunnerSummary};
use warpspec_abi::{INCOMPLETE_SITE, NO_SLOT, RaisedKind};

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}
fn text(s: &str) -> NonEmpty {
    NonEmpty::try_from(s.to_owned()).unwrap()
}
fn request(search: Search) -> Request {
    Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: text("Counter/Inv"),
        words: nz(1),
        deadlock: true,
        liveness: !matches!(search, Search::Dfid { .. }),
        seen_states: false,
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
fn unclassified(fate: Fate, later: Vec<Later>) -> SuccessorCheck {
    SuccessorCheck::Unclassified {
        which: check(),
        fate,
        later,
    }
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
        action: slot,
        emission: 0,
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
        intermediates: 0,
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
fn stopped(history: History, failure: ExpansionFault) -> SearchExit {
    SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
        history,
        failure,
        step: None,
    }))
}
fn interrupted(earlier: Vec<Event>, terminal: FatalEvent) -> SearchExit {
    SearchExit::Continue(ContinueExit::Interrupted {
        earlier,
        terminal: Box::new(terminal),
    })
}
fn event(row: u64, emission: u64) -> Event {
    Event::Successor {
        row,
        emission,
        failure: invariant(violated()),
    }
}
#[test]
fn dfid_credits_the_original_vector_once_even_before_the_bound() {
    for limit in [2, 3] {
        let mut e = ExpansionExit {
            history: history(vec![Expansion {
                intermediates: 0,
                parent: 0,
                visit: Visit::Iteration {
                    limit: nz(2),
                    depth: nz(1),
                    unchecked: 3,
                },
                emissions: vec![child(1)],
            }]),
            failure: ExpansionFault::Check(invariant(raised())),
            step: None,
        };
        let search = Search::Dfid {
            bound: nz(limit),
            max_set_size: nz(1_000_000),
        };
        let exit = |e| SearchExit::Dfid(DfidExit::ExpansionFailure(e));
        assert_eq!(round(search.clone(), exit(e.clone())), dfid(5, 2));
        // a walk stops at a constraint's error, short of the vector DFID counts
        let mut cut = e.clone();
        cut.failure = ExpansionFault::Constraint {
            occurrence: occ(2),
            constraint: ConstraintKind::State,
            fault: fault(),
        };
        reject(search.clone(), exit(cut));
        let mut cut = e.clone();
        cut.failure = fingerprint(occ(2), fault());
        reject(search.clone(), exit(cut));
        e.history.rows[0].visit = Visit::Iteration {
            limit: nz(2),
            depth: nz(1),
            unchecked: u64::MAX,
        };
        reject(search, exit(e));
    }
    for completion in [Completion::BoundReached, Completion::Exhausted] {
        let end = SearchExit::Dfid(DfidExit::Finished {
            bound: nz(3),
            depth: if completion == Completion::Exhausted {
                2
            } else {
                3
            },
            initial: warpspec_abi::search_counts::InitBatch {
                size: 1,
                inserted: 1,
            },
            completion,
            counts: DfidCounts {
                generated: 5,
                distinct: 4,
            },
        });
        assert_eq!(
            round(
                Search::Dfid {
                    bound: nz(3),
                    max_set_size: nz(1_000_000),
                },
                end.clone(),
            ),
            dfid(5, 4)
        );
        reject(
            Search::Dfid {
                bound: nz(2),
                max_set_size: nz(1_000_000),
            },
            end,
        );
    }
}

#[test]
fn init_errors_preserve_the_original_prefix_and_discoveries() {
    // a second Init in TLC can reset generated below distinct
    for failure in [
        InitFault::Generation(fault()),
        InitFault::Check(init_inv(Fate::Kept, raised())),
    ] {
        let init = InitExit {
            failure,
            checked: vec![new(0), new(1), new(2)],
            tail: InitTail::Immediate,
        };
        let exit = SearchExit::Bfs(BfsExit::InitFailure(init.clone()));
        assert_eq!(round(Search::Bfs, exit.clone()), bfs(3, 3, 3, 3, 1));
        let r = request(Search::Bfs);
        let mut bad = record(&r, &exit);
        bad["outcome"]["data"]["data"]["second_pass"] = json!({"checked":[seen(0)]});
        assert!(matches!(
            ExitClaim::decode(&serde_json::to_vec(&bad).unwrap(), &r),
            Err(ClaimError::Malformed(_))
        ));
        let earlier = Event::Initial {
            ordinal: 0,
            failure: init_inv(Fate::Kept, violated()),
        };
        assert_eq!(
            round(
                Search::Continue,
                interrupted(vec![earlier], FatalEvent::Init(init))
            ),
            bfs(3, 3, 3, 3, 1)
        );
    }
}

#[test]
fn a_seen_initial_state_cannot_fail_an_unseen_check() {
    let init = InitExit {
        failure: InitFault::Check(init_inv(Fate::Seen, raised())),
        checked: vec![new(0), seen(0)],
        tail: InitTail::Immediate,
    };
    reject(
        Search::Continue,
        interrupted(vec![], FatalEvent::Init(init)),
    );
}

#[test]
fn streamed_and_whole_init_stops_and_incomplete_contents() {
    let i = InitExit {
        failure: InitFault::Incomplete(PartialState { words: vec![None] }),
        checked: vec![new(0)],
        tail: InitTail::Immediate,
    };
    let bfs_exit = |i| SearchExit::Bfs(BfsExit::InitFailure(i));
    assert_eq!(round(Search::Bfs, bfs_exit(i.clone())), bfs(2, 2, 1, 1, 1));
    let mut batch = i.clone();
    batch.tail = InitTail::Batch { remaining: 2 };
    let mode = Search::Dfid {
        bound: nz(2),
        max_set_size: nz(1_000_000),
    };
    let exit = |i| SearchExit::Dfid(DfidExit::InitFailure(i));
    assert_eq!(round(mode.clone(), exit(batch.clone())), dfid(4, 1));
    reject(Search::Bfs, bfs_exit(batch.clone()));
    batch.failure = InitFault::Check(init_inv(Fate::Kept, raised()));
    assert_eq!(round(mode.clone(), exit(batch.clone())), dfid(3, 1));
    batch.tail = InitTail::Batch {
        remaining: u64::MAX,
    };
    reject(mode, exit(batch));
    let mut bad = i;
    bad.failure = InitFault::Incomplete(PartialState {
        words: vec![Some(1)],
    });
    reject(Search::Bfs, bfs_exit(bad));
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
        roots: frontier.distinct.saturating_sub(frontier.width.get()),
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
            trap: None,
            stage: None,
            reason: text("unsupported"),
        },
        progress: Progress::BfsFrontier(frontier()),
    });
    assert_eq!(
        round(Search::Continue, s.clone()),
        ClosingTotals::Unavailable
    );
    reject(
        Search::Dfid {
            bound: nz(4),
            max_set_size: nz(1_000_000),
        },
        s,
    );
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
                trap: None,
                stage: None,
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
fn raised_step(edge: Edge) -> RaisedStep {
    RaisedStep {
        edge,
        atom: check(),
        fault: fault(),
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
        views: None,
        acceptance: Acceptance::Sets {
            witnesses: vec![0, 2],
        },
    }
}
fn chain() -> History {
    history((0..3).map(|i| row(i.into(), vec![child(i + 1)])).collect())
}

#[test]
fn finite_temporal_trace_ends_before_the_worker_frontier() {
    let exit = |trace| SearchExit::Bfs(BfsExit::SafetyTemporal(trace));
    let mut f = FiniteTemporalExit {
        history: chain(),
        path: path(2),
        property: check(),
        status: TemporalStatus::Partial,
    };
    assert_eq!(round(Search::Bfs, exit(f.clone())), bfs(1, 4, 4, 1, 4));

    f.status = TemporalStatus::Complete;
    reject(Search::Bfs, exit(f.clone()));
    f.status = TemporalStatus::Partial;
    f.path.steps[0].state = vec![9];
    reject(Search::Bfs, exit(f));
}
#[test]
fn lasso_uses_real_transitions_and_not_product_node_count() {
    let exit = |trace| SearchExit::Bfs(BfsExit::Lasso(trace));
    let mut h = chain();
    h.rows.push(row(3, vec![emit(0, seen(0))]));
    let mut l = LassoExit {
        history: h,
        lasso: cycle(),
        status: TemporalStatus::Complete,
    };
    assert_eq!(round(Search::Bfs, exit(l.clone())), bfs(1, 5, 4, 0, 4));

    let x = SearchExit::Continue(ContinueExit::Interrupted {
        earlier: vec![Event::Initial {
            ordinal: 0,
            failure: init_inv(Fate::Kept, violated()),
        }],
        terminal: Box::new(FatalEvent::Lasso(l.clone())),
    });
    assert_eq!(round(Search::Continue, x), bfs(1, 5, 4, 0, 4));
    l.lasso.nodes.extend(cycle().nodes);
    assert_eq!(round(Search::Bfs, exit(l.clone())), bfs(1, 5, 4, 0, 4));
    l.lasso.nodes[5].state = vec![3];
    reject(Search::Bfs, exit(l.clone()));
    l.lasso = cycle();
    l.history.rows.truncate(1);
    l.status = TemporalStatus::Partial;
    reject(Search::Bfs, exit(l));
}

/// A walk of views holds whole turns through the same tableau nodes, and the state its last step
/// reaches, which a listed step must name
#[test]
fn a_walk_of_views_gives_whole_turns_and_its_arrival() {
    let claimed = |edit: &dyn Fn(&mut Lasso, &mut ViewTurns)| {
        let mut h = chain();
        h.rows.push(row(3, vec![emit(0, seen(0))]));
        let mut lasso = cycle();
        for (i, n) in lasso.nodes.iter_mut().enumerate() {
            n.tableau = i as u32 % 2;
        }
        let mut views = ViewTurns {
            nodes: 2,
            arrival: vec![0],
        };
        edit(&mut lasso, &mut views);
        lasso.views = Some(views);
        SearchExit::Bfs(BfsExit::Lasso(LassoExit {
            history: h,
            lasso,
            status: TemporalStatus::Complete,
        }))
    };
    assert_eq!(round(Search::Bfs, claimed(&|_, _| ())), bfs(1, 5, 4, 0, 4));
    for turn in [0, 3, 5] {
        reject(Search::Bfs, claimed(&|_, v| v.nodes = turn));
    }
    reject(Search::Bfs, claimed(&|l, _| l.nodes[2].tableau = 1));
    reject(Search::Bfs, claimed(&|_, v| v.arrival = vec![1]));
    reject(Search::Bfs, claimed(&|_, v| v.arrival = vec![0, 0]));
}

fn walks(selected_walk: Option<u64>) -> Search {
    Search::Simulate(WalkRequest {
        seed: 1,
        depth: std::num::NonZeroU64::MIN,
        workers: std::num::NonZeroU32::MIN,
        requested: nz(5),
        selected_walk,
        actions: 1,
    })
}
fn sim(initial: u64, generated: u64, completed_walks: u64, end: WalkEnd) -> SearchExit {
    SearchExit::Simulate(SimulationExit {
        stats: WalkStats {
            initial: match end {
                WalkEnd::AllPrunedInit => WalkRoots {
                    generated: initial,
                    kept: 0,
                },
                _ => WalkRoots::all(initial),
            },
            generated,
            completed_walks,
            max_depth_reached: 0,
            total_depth: 0,
        },
        end,
    })
}
#[test]
fn walk_depth_totals_cover_only_completed_behaviors() {
    let completed = |max_depth_reached, total_depth| {
        SearchExit::Simulate(SimulationExit {
            stats: WalkStats {
                initial: WalkRoots::all(2),
                generated: 6,
                completed_walks: 5,
                max_depth_reached,
                total_depth,
            },
            end: WalkEnd::Completed,
        })
    };
    assert_eq!(
        round(walks(None), completed(1, 4)),
        ClosingTotals::Unavailable
    );
    for (max, total) in [(2, 4), (1, 0), (0, 1), (1, 5), (1, 6)] {
        reject(walks(None), completed(max, total));
    }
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
fn walks_start_from_the_initial_states_the_constraints_keep() {
    let exit = |generated, kept, completed_walks, end: WalkEnd| {
        SearchExit::Simulate(SimulationExit {
            stats: WalkStats {
                initial: WalkRoots { generated, kept },
                generated,
                completed_walks,
                max_depth_reached: 0,
                total_depth: 0,
            },
            end,
        })
    };
    let failed = |ordinal, fate| {
        WalkEnd::Init(WalkInit::Check {
            initial: Initial {
                ordinal,
                state: vec![0],
            },
            failure: InitialCheck::Invariant {
                which: check(),
                fate,
                predicate: Predicate::Violated {},
            },
        })
    };
    for good in [
        exit(4, 1, 5, WalkEnd::Completed),
        exit(3, 0, 0, WalkEnd::AllPrunedInit),
        // the state fails before a constraint could prune it
        exit(3, 0, 0, failed(2, Fate::Kept)),
        exit(3, 3, 0, failed(2, Fate::Kept)),
    ] {
        assert_eq!(round(walks(None), good), ClosingTotals::Unavailable);
    }
    for bad in [
        // no state to start from, more kept than generated, a failure after the constraints pruned it
        exit(4, 0, 5, WalkEnd::Completed),
        exit(4, 5, 5, WalkEnd::Completed),
        exit(3, 1, 0, WalkEnd::AllPrunedInit),
        exit(3, 1, 0, failed(2, Fate::Pruned)),
        exit(3, 1, 0, failed(3, Fate::Kept)),
    ] {
        reject(walks(None), bad);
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
    // the successor a constraint raised on is generated, though the claim holds no state for it
    let raised = WalkEnd::Failure {
        path: path(0),
        successors: vec![],
        failure: ExpansionFault::Constraint {
            occurrence: occ(1),
            constraint: ConstraintKind::State,
            fault: fault(),
        },
    };
    assert_eq!(
        round(walks(None), sim(1, 2, 0, raised.clone())),
        ClosingTotals::Unavailable
    );
    reject(walks(None), sim(1, 1, 0, raised));
    // the simulator fingerprints no state
    let listed = WalkEnd::Failure {
        path: path(0),
        successors: vec![],
        failure: fingerprint(occ(1), fault()),
    };
    reject(walks(None), sim(1, 2, 0, listed));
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
    let version = format!(r#""version":{VERSION}"#);
    for bad in [
        format!("{raw}true"),
        raw.replace(&version, &format!("{version},{version}")),
        raw.replace("\"width\":1", "\"width\":1,\"width\":1"),
        raw.replace(
            "\"kind\":\"paused\"",
            "\"kind\":\"paused\",\"kind\":\"paused\"",
        ),
    ] {
        assert!(ExitClaim::decode(bad.as_bytes(), &r).is_err(), "{bad}");
    }
    assert!(matches!(
        ExitClaim::decode(br#"{"version":1,"legacy":1}"#, &r),
        Err(ClaimError::Version(1))
    ));
    let mut mixed = value;
    mixed["status"] = json!("ok");
    let data = serde_json::to_vec(&mixed).unwrap();
    assert!(ExitClaim::decode(&data, &r).is_err());
    assert!(serde_json::from_slice::<RunnerSummary>(&data).is_err());
}

/// The VIEW raised on the last state of the second row
fn view_stop() -> SearchExit {
    let (ending, failure) = ExpansionFault::view(occ(2), vec![2], fault());
    stopped(
        history(vec![row(0, vec![child(1)]), row(1, vec![ending])]),
        failure,
    )
}

#[test]
fn a_raising_view_ends_its_row_before_insertion() {
    let exit = view_stop();
    let SearchExit::Bfs(BfsExit::ExpansionFailure(e)) = &exit else {
        unreachable!()
    };
    let ending = emit(2, candidate(2, Admission::BeforeInsertion));
    assert_eq!(
        e.failure,
        ExpansionFault::Check(SuccessorCheck::View { fault: fault() })
    );
    assert_eq!(
        e.history.rows[0].settled(),
        (&[child(1)][..], RowEnding::Settled)
    );
    assert_eq!(
        e.history.rows[1].settled(),
        (&[][..], RowEnding::Raised(&ending))
    );
    assert_eq!(round(Search::Bfs, exit.clone()), bfs(1, 3, 2, 0, 2));
    // neither half stands without the other
    let SearchExit::Bfs(BfsExit::ExpansionFailure(mut inserted)) = exit.clone() else {
        unreachable!()
    };
    inserted.history.rows[1].emissions[0] = child(2);
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::ExpansionFailure(inserted)),
    );
    let SearchExit::Bfs(BfsExit::ExpansionFailure(mut passed)) = exit else {
        unreachable!()
    };
    passed.failure = ExpansionFault::Next {
        occurrence: occ(3),
        fault: fault(),
    };
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::ExpansionFailure(passed)),
    );
}

#[test]
fn only_the_records_own_shape_decodes() {
    let r = request(Search::Bfs);
    let claim = ExitClaim::new(r.clone(), view_stop()).unwrap();
    let canonical = serde_json::to_string(&claim).unwrap();
    let tree: Value = serde_json::from_str(&canonical).unwrap();
    // sorted fields put the payload of every tagged enum before its tag
    let sorted = {
        fn sort(v: &Value) -> Value {
            match v {
                Value::Object(o) => {
                    let mut fields: Vec<_> = o.iter().collect();
                    fields.sort_by_key(|(k, _)| k.as_str());
                    fields
                        .into_iter()
                        .map(|(k, v)| (k.clone(), sort(v)))
                        .collect()
                }
                Value::Array(a) => a.iter().map(sort).collect(),
                other => other.clone(),
            }
        }
        sort(&tree)
    };
    for text in [
        canonical.clone(),
        sorted.to_string(),
        serde_json::to_string_pretty(&tree).unwrap(),
        format!(" \n{canonical}\t\r\n"),
        canonical.replacen("Counter/Inv", "Counter\\/\\u0049nv", 1),
        canonical.replacen("\"outcome\"", "\"\\u006futcome\"", 1),
    ] {
        assert_eq!(ExitClaim::decode(text.as_bytes(), &r).unwrap(), claim);
    }

    let malformed = |text: &str, why: &str| {
        assert!(
            matches!(
                ExitClaim::decode(text.as_bytes(), &r),
                Err(ClaimError::Malformed(_))
            ),
            "{why}: {text}"
        );
    };
    let row = "/outcome/data/data/history/rows/0";
    let emission = format!("{row}/emissions/0");
    for (at, value) in [
        (
            format!("{row}/visit"),
            json!({"kind":"dequeue","data":null}),
        ),
        (format!("{row}/visit"), json!({"kind":0})),
        (format!("{row}/visit"), json!("dequeue")),
        (format!("{row}/parent"), json!(0.0)),
        (format!("{row}/parent"), json!("0")),
        (format!("{row}/parent"), json!(-1)),
        (emission.clone(), json!([occ(1), new(1)])),
        (
            format!("{emission}/occurrence"),
            json!([1, 0, 1, Vec::<u64>::new(), 0]),
        ),
        (
            format!("{emission}/candidate"),
            json!([[1], {"kind":"new"}]),
        ),
        (format!("{emission}/candidate/state"), json!({"0":1})),
        (
            format!("{emission}/candidate/admission"),
            json!({"kind":"new","data":null}),
        ),
        (format!("{emission}/candidate/admission"), json!(["new"])),
        ("/dispatch".into(), Value::Null),
        ("/request/encoding".into(), json!(["scalar"])),
        (
            "/request/encoding".into(),
            json!({"kind":"scalar","x":[{}]}),
        ),
        ("/outcome/data/data/step".into(), json!({"kind":"none"})),
    ] {
        let mut bad = tree.clone();
        let (parent, field) = at.rsplit_once('/').unwrap();
        match bad.pointer_mut(parent).unwrap() {
            Value::Array(items) => items[field.parse::<usize>().unwrap()] = value,
            object => object[field] = value,
        }
        malformed(&bad.to_string(), &at);
    }

    // a stray, repeated or missing field at each depth
    let mut objects = vec![String::new()];
    let mut depth = 0;
    while depth < objects.len() {
        let at = objects[depth].clone();
        let children: Vec<String> = match tree.pointer(&at).unwrap() {
            Value::Object(o) => o.keys().cloned().collect(),
            Value::Array(a) => (0..a.len()).map(|i| i.to_string()).collect(),
            _ => vec![],
        };
        objects.extend(children.iter().map(|c| format!("{at}/{c}")));
        depth += 1;
    }
    objects.retain(|at| tree.pointer(at).unwrap().is_object());
    assert!(objects.len() > 15);
    for at in &objects {
        let mut bad = tree.clone();
        bad.pointer_mut(at).unwrap()["stray"] = json!({"a":[1]});
        malformed(&bad.to_string(), at);
        let object = tree.pointer(at).unwrap().as_object().unwrap();
        for (field, value) in object {
            let mut bad = tree.clone();
            let slot = bad.pointer_mut(at).unwrap().as_object_mut().unwrap();
            slot.remove(field);
            slot.insert("stray".into(), json!("mark"));
            let spelled = format!("{}:{value}", json!(field));
            let marked = bad.to_string();
            let mark = "\"stray\":\"mark\"";
            malformed(
                &marked.replace(mark, &format!("{spelled},{spelled}")),
                field,
            );
            let missing = marked
                .replace(&format!(",{mark}"), "")
                .replace(&format!("{mark},"), "")
                .replace(mark, "");
            // an Option field reads as absent, so only the shape tells it is missing
            malformed(&missing, field);
        }
    }

    for end in 0..canonical.len() {
        assert!(ExitClaim::decode(&canonical.as_bytes()[..end], &r).is_err());
    }
    for tail in ["0", "{}", ",", "\"\""] {
        malformed(&format!("{canonical}{tail}"), tail);
    }
    let mut other = r.clone();
    other.words = nz(2);
    assert!(matches!(
        ExitClaim::decode(canonical.as_bytes(), &other),
        Err(ClaimError::WrongMode)
    ));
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
            stage: None,
            site: nz(INCOMPLETE_SITE),
            reason: None,
        },
        progress: Progress::Unavailable,
    });
    reject(Search::Bfs, x);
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
fn dfid_rebuilds_each_occurrence_in_each_iteration() {
    // TLCSet supplied a new target for the root's single action at each depth
    let rows = (2..=4)
        .map(|limit| Expansion {
            intermediates: 0,
            parent: 0,
            visit: Visit::Iteration {
                limit: nz(limit),
                depth: nz(1),
                unchecked: 0,
            },
            emissions: vec![emit(0, new(limit))],
        })
        .collect();
    let search = Search::Dfid {
        bound: nz(4),
        max_set_size: nz(1_000_000),
    };
    let mut e = ExpansionExit {
        history: history(rows),
        failure: ExpansionFault::Check(invariant(violated())),
        step: None,
    };
    let exit = |e| SearchExit::Dfid(DfidExit::ExpansionFailure(e));
    assert_eq!(round(search.clone(), exit(e.clone())), dfid(4, 4));
    let mut copy = emit(0, new(8));
    copy.occurrence.copy = 1;
    e.history.rows[0].emissions.push(copy);
    reject(search, exit(e));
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
            intermediates: 0,
            parent: 0,
            visit: iteration(2, 1),
            emissions: vec![child(1)],
        },
        Expansion {
            intermediates: 0,
            parent: 0,
            visit: iteration(3, 1),
            emissions: vec![emit(1, seen(1))],
        },
        Expansion {
            intermediates: 0,
            parent: 1,
            visit: iteration(3, 2),
            emissions: vec![],
        },
    ]);
    let mode = Search::Dfid {
        bound: nz(3),
        max_set_size: nz(1_000_000),
    };
    let exit = |h| {
        SearchExit::Dfid(DfidExit::ExpansionFailure(ExpansionExit {
            history: h,
            failure: ExpansionFault::Deadlock,
            step: None,
        }))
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
        round(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::Finished {
                totals: t,
                roots: 1
            })
        ),
        ClosingTotals::Bfs(t)
    );
    for roots in [0, 2] {
        reject(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::Finished { totals: t, roots }),
        );
    }
    for bad in [
        WorkerStop { queue: 1, ..t },
        WorkerStop { diameter: 4, ..t },
        WorkerStop { generated: 2, ..t },
    ] {
        reject(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::Finished {
                totals: bad,
                roots: 1,
            }),
        );
    }
    // empty Init has depth 0, while a fully pruned non-empty Init has depth 1
    let empty_ok = WorkerStop {
        initial: 0,
        generated: 0,
        distinct: 0,
        queue: 0,
        diameter: 0,
    };
    assert_eq!(
        round(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::Finished {
                totals: empty_ok,
                roots: 0,
            })
        ),
        ClosingTotals::Bfs(empty_ok)
    );
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::Finished {
            totals: WorkerStop {
                diameter: 1,
                ..empty_ok
            },
            roots: 0,
        }),
    );
    let pruned_ok = WorkerStop {
        initial: 1,
        generated: 1,
        distinct: 0,
        queue: 0,
        diameter: 1,
    };
    assert_eq!(
        round(
            Search::Bfs,
            SearchExit::Bfs(BfsExit::Finished {
                totals: pruned_ok,
                roots: 0,
            })
        ),
        ClosingTotals::Bfs(pruned_ok)
    );
    reject(
        Search::Bfs,
        SearchExit::Bfs(BfsExit::Finished {
            totals: WorkerStop {
                diameter: 0,
                ..pruned_ok
            },
            roots: 0,
        }),
    );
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
        reject(
            Search::Bfs,
            stopped(
                history(vec![row(0, vec![child(1)])]),
                ExpansionFault::Check(invariant(Predicate::Raised { fault: f })),
            ),
        );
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
        SearchExit::Bfs(BfsExit::Lasso(LassoExit {
            history,
            status: TemporalStatus::Partial,
            lasso: l.clone(),
        }))
    };
    reject(Search::Bfs, exit(h.clone()));
    h.rows.push(row(3, vec![child(4)]));
    assert_eq!(round(Search::Bfs, exit(h)), bfs(1, 5, 5, 1, 5));
}

#[test]
fn the_first_fatal_error_freezes_the_search_in_both_breadth_first_modes() {
    let next = ExpansionFault::Next {
        occurrence: occ(3),
        fault: fault(),
    };
    let constraint = ExpansionFault::Check(SuccessorCheck::Constraint {
        which: check(),
        fault: fault(),
    });
    let unassigned = ExpansionFault::SuccessorUnassigned {
        occurrence: occ(2),
        state: PartialState { words: vec![None] },
    };
    let raise = |constraint| ExpansionFault::Constraint {
        occurrence: occ(3),
        constraint,
        fault: fault(),
    };
    let inv = ExpansionFault::Check(invariant(raised()));
    let unclassified = ExpansionFault::Check(unclassified(Fate::Kept, vec![]));
    let action = ExpansionFault::Check(SuccessorCheck::ActionProperty {
        which: check(),
        fate: Fate::Kept,
        predicate: raised(),
    });
    let inserted = bfs(1, 3, 3, 0, 3);
    let incomplete = bfs(1, 3, 2, 0, 2);
    let empty = bfs(1, 2, 2, 0, 2);
    // TLC can report a deadlock after Next raises, then replace either error
    // during liveness. Neither check can use an unfinished expansion here
    for (failure, emissions, totals) in [
        (ExpansionFault::Deadlock, vec![], empty),
        (next.clone(), vec![], empty),
        (next, vec![child(2)], bfs(1, 3, 3, 1, 3)),
        (
            constraint,
            vec![emit(2, candidate(2, Admission::BeforeInsertion))],
            incomplete,
        ),
        (unassigned, vec![], incomplete),
        (raise(ConstraintKind::State), vec![], incomplete),
        (
            raise(ConstraintKind::Action),
            vec![child(2)],
            bfs(1, 4, 3, 1, 3),
        ),
        (inv, vec![child(2)], inserted),
        (unclassified, vec![child(2)], inserted),
        (action, vec![child(2)], inserted),
    ] {
        let e = ExpansionExit {
            history: history(vec![row(0, vec![child(1)]), row(1, emissions)]),
            failure,
            step: None,
        };
        for (mode, exit, path) in [
            (
                Search::Bfs,
                SearchExit::Bfs(BfsExit::ExpansionFailure(e.clone())),
                "/outcome/data/data",
            ),
            (
                Search::Continue,
                interrupted(vec![], FatalEvent::Expansion(e.clone())),
                "/outcome/data/data/terminal/data",
            ),
        ] {
            assert_eq!(round(mode.clone(), exit.clone()), totals);
            let mut r = request(mode);
            r.liveness = false;
            r.deadlock = !matches!(e.failure, ExpansionFault::Next { .. });
            assert_eq!(
                ExitClaim::new(r.clone(), exit.clone())
                    .unwrap()
                    .unverified_totals(),
                totals
            );
            r.liveness = true;
            let exited = json!({"kind":"exited","data":{"message":"missing transition"}});
            let returned = json!({"kind":"recovered","data":{"prints":[],"writes":[]}});
            for (field, value) in [
                (
                    "temporal_next",
                    json!({"edge":Edge::Stutter {}, "atom":check(), "fault":fault()}),
                ),
                ("recovery", json!([exited, returned])),
                ("recovery", json!([returned, exited])),
                ("recovery", json!([returned, returned])),
                (
                    "replay",
                    json!({"kind":"bfs","data":{"emissions":[child(3)],"events":[],"end":null}}),
                ),
                (
                    "replay",
                    json!({"kind":"skipped","data":{"kind":"cleared"}}),
                ),
            ] {
                let mut bad = record(&r, &exit);
                bad.pointer_mut(path).unwrap()[field] = value;
                assert!(
                    matches!(
                        ExitClaim::decode(&serde_json::to_vec(&bad).unwrap(), &r),
                        Err(ClaimError::Malformed(_))
                    ),
                    "{field}"
                );
            }
        }
    }
}

/// TLC's error for a value it cannot list to fingerprint the state `occurrence` generated
fn fingerprint(occurrence: Occurrence, fault: Fault) -> ExpansionFault {
    ExpansionFault::Fingerprint { occurrence, fault }
}

#[test]
fn a_fingerprint_fault_counts_the_state_no_emission_lists() {
    let raise = |occurrence, fault| {
        stopped(
            history(vec![row(0, vec![child(1)])]),
            fingerprint(occurrence, fault),
        )
    };
    assert_eq!(
        round(Search::Bfs, raise(occ(2), fault())),
        bfs(1, 3, 2, 1, 2)
    );
    // a state an emission lists was fingerprinted
    reject(Search::Bfs, raise(occ(1), fault()));
    let raised = RaisedKind::Unknown;
    reject(Search::Bfs, raise(occ(2), Fault { raised, ..fault() }));
}

#[test]
fn a_constraint_fault_needs_a_build_of_its_own() {
    let raise = |occurrence, fault| {
        stopped(
            history(vec![row(0, vec![child(1)])]),
            ExpansionFault::Constraint {
                occurrence,
                constraint: ConstraintKind::State,
                fault,
            },
        )
    };
    assert_eq!(
        round(Search::Bfs, raise(occ(2), fault())),
        bfs(1, 3, 2, 1, 2)
    );
    // the build an emission lists passed its constraints
    reject(Search::Bfs, raise(occ(1), fault()));
    reject(
        Search::Bfs,
        raise(
            occ(2),
            Fault {
                raised: RaisedKind::Unknown,
                ..fault()
            },
        ),
    );
    // a continued search passes no raised predicate by
    reject(
        Search::Continue,
        finished(
            branch(),
            vec![Event::Successor {
                row: 0,
                emission: 0,
                failure: unclassified(Fate::Kept, vec![]),
            }],
        ),
    );
}

/// The search 0 -> {1, 2}, 1 -> 3, 2 -> 4, 3 -> {4, 5}, stopped at 5, as a Wire v8 [`StopPath`]
fn stop_path_example() -> StopPath {
    StopPath {
        root: 0,
        root_state: vec![0],
        steps: vec![
            PathStep {
                occurrence: occ(1),
                state: vec![1],
            },
            PathStep {
                occurrence: occ(3),
                state: vec![3],
            },
        ],
        last: row(3, vec![emit(4, candidate(4, Admission::Visited)), child(5)]),
        before: Passed {
            level: BfsFrontier {
                initial: 1,
                generated: 5,
                distinct: 5,
                width: nz(2),
                level: nz(3),
            },
            roots: 1,
            generated: 5,
            distinct: 5,
            widest: 2,
        },
    }
}

#[test]
fn stop_path_closes_with_the_whole_searchs_totals() {
    let whole = stopped(
        history(vec![
            row(0, vec![child(1), child(2)]),
            row(1, vec![child(3)]),
            row(2, vec![child(4)]),
            row(3, vec![emit(4, seen(4)), child(5)]),
        ]),
        ExpansionFault::Check(invariant(violated())),
    );
    let via_stop = SearchExit::Bfs(BfsExit::ExpansionStop(ExpansionStop {
        path: stop_path_example(),
        failure: ExpansionFault::Check(invariant(violated())),
        step: None,
    }));
    let totals = bfs(1, 7, 6, 1, 4);
    assert_eq!(round(Search::Bfs, whole.clone()), totals);
    assert_eq!(round(Search::Bfs, via_stop.clone()), totals);

    let w_claim = ExitClaim::new(request(Search::Bfs), whole).unwrap();
    let s_claim = ExitClaim::new(request(Search::Bfs), via_stop).unwrap();
    assert_eq!(w_claim.history_widths(), s_claim.history_widths());

    // temporal exits backed by StopPath roundtrip with the same closing totals
    let tnext = SearchExit::Bfs(BfsExit::TemporalNextStop(TemporalNextStop {
        path: stop_path_example(),
        raised: raised_step(real(5)),
    }));
    assert_eq!(round(Search::Bfs, tnext), bfs(1, 7, 6, 2, 4));

    let finite = SearchExit::Bfs(BfsExit::SafetyTemporalStop(FiniteTemporalStop {
        stop: stop_path_example(),
        property: check(),
        path: path(2),
        status: TemporalStatus::Partial,
    }));
    assert_eq!(round(Search::Bfs, finite), bfs(1, 7, 6, 2, 4));

    // complete queue for a lasso backed by StopPath (parent 3 is the last state of level 4)
    let lasso_stop = StopPath {
        root: 0,
        root_state: vec![0],
        steps: vec![
            PathStep {
                occurrence: occ(1),
                state: vec![1],
            },
            PathStep {
                occurrence: occ(2),
                state: vec![2],
            },
            PathStep {
                occurrence: occ(3),
                state: vec![3],
            },
        ],
        last: row(3, vec![emit(0, candidate(0, Admission::Visited))]),
        before: Passed {
            level: BfsFrontier {
                initial: 1,
                generated: 4,
                distinct: 4,
                width: nz(1),
                level: nz(4),
            },
            roots: 1,
            generated: 4,
            distinct: 4,
            widest: 1,
        },
    };
    let lasso = SearchExit::Bfs(BfsExit::LassoStop(LassoStop {
        stop: lasso_stop,
        lasso: cycle(),
        status: TemporalStatus::Complete,
    }));
    assert_eq!(round(Search::Bfs, lasso), bfs(1, 5, 4, 0, 4));
}

#[test]
fn stop_path_admits_only_a_reachable_place_and_valid_admissions() {
    type Change = fn(&mut StopPath);
    let changes: [(&str, Change); 11] = [
        ("fewer discoveries than level", |p| p.before.distinct = 3),
        ("discoveries past the level", |p| p.before.distinct = 6),
        ("fewer generations than level", |p| p.before.generated = 3),
        ("more distinct roots than initial", |p| p.before.roots = 2),
        ("initial past generated", |p| p.before.level.initial = 6),
        ("a level already left", |p| p.before.level.level = nz(2)),
        ("a level the row is not in", |p| {
            p.before.level.width = nz(1)
        }),
        ("a widest level below the current", |p| p.before.widest = 1),
        ("wrong stem depth", |p| {
            p.steps.pop();
        }),
        ("root ordinal past initial count", |p| p.root = 1),
        ("Seen admission inside StopPath", |p| {
            p.last.emissions[0].candidate.admission = Admission::Seen { discovery: 4 };
        }),
    ];
    let stop = |p| {
        SearchExit::Bfs(BfsExit::ExpansionStop(ExpansionStop {
            path: p,
            failure: ExpansionFault::Check(invariant(violated())),
            step: None,
        }))
    };
    for (what, change) in changes {
        let mut p = stop_path_example();
        change(&mut p);
        assert!(
            ExitClaim::new(request(Search::Bfs), stop(p.clone())).is_err(),
            "{what}"
        );
        reject(Search::Bfs, stop(p));
    }
    // Admission::Visited is rejected inside a complete History
    let mut bad_h = history(vec![
        row(0, vec![child(1)]),
        row(1, vec![emit(0, candidate(0, Admission::Visited))]),
    ]);
    reject(
        Search::Bfs,
        stopped(bad_h.clone(), ExpansionFault::Check(invariant(violated()))),
    );
    bad_h.rows[1].emissions[0].candidate.admission = Admission::New;
    // Standing::Visited is accepted in StopPath unclassified later, rejected in History
    let later = vec![Later {
        state: vec![4],
        standing: Standing::Visited {},
    }];
    let sp_unclassified = SearchExit::Bfs(BfsExit::ExpansionStop(ExpansionStop {
        path: stop_path_example(),
        failure: ExpansionFault::Check(unclassified(Fate::Kept, later.clone())),
        step: None,
    }));
    assert_eq!(round(Search::Bfs, sp_unclassified), bfs(1, 7, 6, 1, 4));
    reject(
        Search::Bfs,
        stopped(
            history(vec![row(0, vec![child(1)])]),
            ExpansionFault::Check(unclassified(Fate::Kept, later)),
        ),
    );
}

#[test]
fn a_missing_transition_cannot_become_a_temporal_verdict() {
    // TLC's printer can exit before liveness runs. The verifier must refuse a
    // missing transition, not certify a later fault or accept printer effects
    let search = Search::Continue;
    let r = request(search.clone());
    let e = TemporalNextExit {
        history: history(vec![row(0, vec![child(1)]), row(1, vec![child(2)])]),
        raised: raised_step(real(2)),
    };
    let exit = |e| interrupted(vec![event(1, 0)], FatalEvent::TemporalNext(e));
    assert_eq!(round(search.clone(), exit(e.clone())), bfs(1, 3, 3, 1, 3));
    let mut missing = e.clone();
    missing.history.rows[1].emissions[0].occurrence = occ(3);
    reject(search.clone(), exit(missing));
    let mut bad = record(&r, &exit(e));
    bad["outcome"]["data"]["data"]["diagnostic"] = json!({
        "kind":"expansion",
        "data":{"passes":[{"kind":"exited","data":{"message":"missing transition"}}],
                "replay":{"kind":"skipped","data":{"kind":"recovery_exited"}}}
    });
    assert!(matches!(
        ExitClaim::decode(&serde_json::to_vec(&bad).unwrap(), &r),
        Err(ClaimError::Malformed(_))
    ));
    let stop = SearchExit::Stopped(EngineStop {
        reason: Stop::Refusal {
            trap: None,
            stage: None,
            reason: text("missing transition"),
        },
        progress: Progress::Unavailable,
    });
    assert_eq!(round(search, stop), ClosingTotals::Unavailable);
}

#[test]
fn continuation_keeps_earlier_violations_but_cannot_pass_a_fatal_error() {
    let e = ExpansionExit {
        history: history(vec![row(0, vec![child(1), child(2)])]),
        failure: ExpansionFault::Check(invariant(raised())),
        step: None,
    };
    let exit = |events| interrupted(events, FatalEvent::Expansion(e.clone()));
    assert_eq!(
        round(Search::Continue, exit(vec![event(0, 0)])),
        bfs(1, 3, 3, 1, 2)
    );
    reject(Search::Continue, exit(vec![event(0, 1)]));
    reject(
        Search::Continue,
        exit(vec![Event::Successor {
            row: 0,
            emission: 0,
            failure: invariant(raised()),
        }]),
    );
}

#[test]
fn temporal_next_requires_a_completed_parent_and_an_admitted_edge() {
    let temporal = |rows, edge| TemporalNextExit {
        history: history(rows),
        raised: raised_step(edge),
    };
    let rows = vec![row(0, vec![child(1)]), row(1, vec![child(2)])];
    for mode in [Search::Bfs, Search::Continue] {
        let exit = |t| {
            if mode == Search::Bfs {
                SearchExit::Bfs(BfsExit::TemporalNext(t))
            } else {
                interrupted(vec![], FatalEvent::TemporalNext(t))
            }
        };
        for edge in [real(2), Edge::Stutter {}] {
            let x = exit(temporal(rows.clone(), edge));
            assert_eq!(round(mode.clone(), x.clone()), bfs(1, 3, 3, 1, 3));
            let mut r = request(mode.clone());
            r.liveness = false;
            assert!(ExitClaim::new(r, x).is_err());
        }
        reject(mode.clone(), exit(temporal(vec![], Edge::Stutter {})));
        reject(mode.clone(), exit(temporal(rows.clone(), real(1))));
        let pruned = vec![row(0, vec![emit(1, candidate(1, Admission::Pruned))])];
        reject(mode.clone(), exit(temporal(pruned, real(1))));
        let empty = exit(temporal(vec![row(0, vec![])], Edge::Stutter {}));
        reject(mode.clone(), empty.clone());
        let mut r = request(mode.clone());
        r.deadlock = false;
        assert_eq!(
            ExitClaim::new(r, empty).unwrap().unverified_totals(),
            bfs(1, 1, 1, 0, 1)
        );
    }
}

#[test]
fn a_failed_expansion_carries_only_the_liveness_step_its_search_makes() {
    let failed = |step| ExpansionExit {
        history: history(vec![row(0, vec![child(1)]), row(1, vec![child(2)])]),
        failure: ExpansionFault::Check(invariant(raised())),
        step,
    };
    let exit = |step| SearchExit::Bfs(BfsExit::ExpansionFailure(failed(step)));
    let steps = [
        StoppedStep::Passed,
        StoppedStep::Raised(raised_step(real(2))),
        StoppedStep::Raised(raised_step(Edge::Stutter {})),
        StoppedStep::Violated {
            property: check(),
            path: path(1),
        },
    ];
    let mut unchecked = request(Search::Bfs);
    unchecked.liveness = false;
    for step in steps {
        let x = exit(Some(step));
        assert_eq!(round(Search::Bfs, x.clone()), bfs(1, 3, 3, 0, 3));
        assert!(ExitClaim::new(unchecked.clone(), x).is_err());
    }
    assert!(ExitClaim::new(unchecked, exit(None)).is_ok());
    // the step leaves the parent of the last row, by a successor of that row
    let elsewhere = StoppedStep::Raised(raised_step(real(1)));
    reject(Search::Bfs, exit(Some(elsewhere)));
    // a second violation walks the search's own steps
    let mut off = path(1);
    off.steps[0].state = vec![9];
    let property = check();
    reject(
        Search::Bfs,
        exit(Some(StoppedStep::Violated {
            property,
            path: off,
        })),
    );
}

#[test]
fn an_error_beside_the_kept_orbits_needs_liveness_and_an_evaluation_error() {
    let exit = |site| {
        SearchExit::Bfs(BfsExit::OrbitsRaised(OrbitsRaised {
            atom: check(),
            fault: Fault { site, ..fault() },
        }))
    };
    assert_eq!(round(Search::Bfs, exit(17)), ClosingTotals::Unavailable);
    reject(Search::Bfs, exit(INCOMPLETE_SITE));
    let mut unchecked = request(Search::Bfs);
    unchecked.liveness = false;
    assert!(ExitClaim::new(unchecked, exit(17)).is_err());
}

#[test]
fn dfid_exhaustion_requires_an_iteration_even_without_roots() {
    for distinct in [0, 1] {
        let exit = |bound| {
            SearchExit::Dfid(DfidExit::Finished {
                bound: nz(bound),
                completion: Completion::Exhausted,
                depth: distinct,
                initial: warpspec_abi::search_counts::InitBatch {
                    size: distinct,
                    inserted: distinct,
                },
                counts: DfidCounts {
                    generated: distinct * bound,
                    distinct,
                },
            })
        };
        reject(
            Search::Dfid {
                bound: nz(1),
                max_set_size: nz(1_000_000),
            },
            exit(1),
        );
        assert_eq!(
            round(
                Search::Dfid {
                    bound: nz(2),
                    max_set_size: nz(1_000_000),
                },
                exit(2),
            ),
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
            depth: bound,
            initial: warpspec_abi::search_counts::InitBatch {
                size: distinct,
                inserted: distinct,
            },
            counts: DfidCounts {
                generated: 1,
                distinct,
            },
        })
    };
    let mode = Search::Dfid {
        bound: nz(2),
        max_set_size: nz(1_000_000),
    };
    reject(
        Search::Dfid {
            bound: nz(1),
            max_set_size: nz(1_000_000),
        },
        finished(1, 1),
    );
    reject(mode.clone(), finished(2, 0));
    let progress = |iteration| {
        SearchExit::Stopped(EngineStop {
            reason: Stop::Refusal {
                trap: None,
                stage: None,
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
        BfsExit::Lasso(LassoExit {
            history: chain(),
            lasso: cycle(),
            status: TemporalStatus::Partial,
        }),
        BfsExit::SafetyTemporal(FiniteTemporalExit {
            history: chain(),
            path: path(2),
            property: check(),
            status: TemporalStatus::Partial,
        }),
        BfsExit::TemporalNext(TemporalNextExit {
            history: chain(),
            raised: raised_step(Edge::Stutter {}),
        }),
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

#[test]
fn occurrence_preserves_both_coordinate_systems() {
    let occurrence = Occurrence {
        action: 2,
        emission: 7,
        slot: 5,
        cursor: vec![13, 21],
        copy: 1,
    };
    let mut value = serde_json::to_value(&occurrence).unwrap();
    assert_eq!(
        serde_json::from_value::<Occurrence>(value.clone()).unwrap(),
        occurrence
    );
    value["extra"] = json!(0);
    assert!(serde_json::from_value::<Occurrence>(value).is_err());
}

#[test]
fn packed_claim_preserves_startup_artifact_and_execution() {
    let mut expected = request(Search::Bfs);
    expected.encoding = Encoding::Packed {
        artifact: ArtifactId::from_hex(&"a4".repeat(32)).unwrap(),
    };
    let claim = ExitClaim::new(expected.clone(), pause(frontier())).unwrap();
    let bytes = serde_json::to_vec(&claim).unwrap();
    assert_eq!(ExitClaim::decode(&bytes, &expected).unwrap(), claim);
    for other in [
        Request {
            startup: StartupId::fresh(),
            ..expected.clone()
        },
        Request {
            execution: ExecutionId::fresh(),
            ..expected.clone()
        },
        Request {
            encoding: Encoding::Scalar,
            ..expected
        },
    ] {
        assert!(matches!(
            ExitClaim::decode(&bytes, &other),
            Err(ClaimError::WrongMode)
        ));
    }
}

/// 0 -> {1, 2} stopped at 2, whose invariant raised, with the successors that follow it
#[test]
fn the_successors_after_an_unclassified_error_agree_with_the_search() {
    let raise = |last: Emission, fate, later| {
        let h = History {
            roots: vec![candidate(0, Admission::New)],
            rows: vec![row(0, vec![child(1), last])],
        };
        stopped(h, ExpansionFault::Check(unclassified(fate, later)))
    };
    let after = |x, standing| Later {
        state: vec![x],
        standing,
    };
    let repeats = |discovery, x| Standing::Repeats {
        discovery,
        representative: vec![x],
    };
    let good = vec![
        after(2, repeats(2, 2)),
        after(7, repeats(1, 1)),
        after(8, Standing::New {}),
        after(8, Standing::New {}),
        after(9, Standing::Pruned {}),
    ];
    round(Search::Bfs, raise(child(2), Fate::Kept, good.clone()));
    round(Search::Bfs, raise(child(2), Fate::Kept, vec![]));
    for bad in [
        // a discovered state is a repeat, of that discovery alone and with its state
        after(1, Standing::New {}),
        after(1, repeats(2, 2)),
        after(7, repeats(1, 2)),
        after(7, repeats(3, 7)),
        Later {
            state: vec![],
            standing: Standing::Pruned {},
        },
    ] {
        reject(Search::Bfs, raise(child(2), Fate::Kept, vec![bad]));
    }
    // TLC stops again on a pruned state, so nothing follows it
    let pruned = || emit(2, candidate(2, Admission::Pruned));
    round(Search::Bfs, raise(pruned(), Fate::Pruned, vec![]));
    reject(Search::Bfs, raise(pruned(), Fate::Pruned, good));
    // a successor's predicate says it raised with its class, or as this check
    let h = History {
        roots: vec![candidate(0, Admission::New)],
        rows: vec![row(0, vec![child(1)])],
    };
    let failure = ExpansionFault::Check(invariant(Predicate::Unclassified {}));
    reject(Search::Bfs, stopped(h, failure));
}
