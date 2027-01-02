//! Physical builds and serial replay must identify the same occurrence

use warpspec_abi::{RaisedKind, check_order::Fate, search_counts::WorkerStop};
use warpspec_trace::{
    Admission::{New, Seen},
    Build,
    Candidate::{self, Fault, Incomplete, Kept, Overflow, Pruned},
    Edge, Expand, Expansion, Initial, LaterBuild, LaterStanding, OrderedEnd, OrderedPath,
    Properties, Row, States, next_states, reconstruct_checked, reconstruct_graph,
    reconstruct_ordered,
    twopass::OrderedOffsets,
};

struct Graph {
    roots: Vec<Candidate>,
    rows: Vec<Row>,
    chunk: usize,
}

impl Expand for Graph {
    type Error = &'static str;

    fn check_deadlock(&self) -> bool {
        true
    }
    fn words(&self) -> usize {
        1
    }
    fn max_run(&self) -> usize {
        self.chunk
    }
    fn action_ids(&self) -> &[u32] {
        &[4, 4, 9, 12]
    }
    fn init_pruned(&self) -> &[u32] {
        &[]
    }
    fn init(&mut self) -> Result<States, Self::Error> {
        Err("display Init")
    }
    fn expand(&mut self, _: &[u64]) -> Result<Expansion, Self::Error> {
        Err("display expansion")
    }
    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, Self::Error> {
        Ok(Some(self.roots.clone()))
    }
    fn ordered_expand(&mut self, states: &[u64]) -> Result<Option<Vec<Row>>, Self::Error> {
        let rows = states
            .iter()
            .map(|&s| &self.rows[s as usize])
            .collect::<Vec<_>>();
        let counts = rows
            .iter()
            .map(|r| u32::try_from(r.len()).unwrap())
            .collect::<Vec<_>>();
        let o = OrderedOffsets::new(&counts, self.chunk).unwrap();
        let flat = rows[..o.ends().len()]
            .iter()
            .flat_map(|r| r.iter().cloned())
            .collect();
        o.rows(flat).map(Some)
    }
}

fn kept(s: u64) -> Candidate {
    Kept {
        state: vec![s],
        key: s.into(),
        code: 0,
    }
}
fn prune(s: u64, code: u32) -> Candidate {
    Pruned {
        state: vec![s],
        code,
    }
}
fn build(slot: u32, n: u64, result: Candidate) -> Build {
    Build {
        slot,
        cursor: vec![n, n + 10],
        copy: 0,
        result,
    }
}
fn run(roots: Vec<Candidate>, rows: Vec<Row>, chunk: usize) -> OrderedPath {
    reconstruct_ordered(&mut Graph { roots, rows, chunk }, 100).unwrap()
}

#[test]
fn equal_children_retain_the_first_build_and_all_copies() {
    let child = build(1, 6, kept(1));
    let p = run(
        vec![prune(80, 0), kept(0)],
        vec![
            vec![
                build(0, 2, prune(99, 0)),
                child.clone(),
                Build { copy: 1, ..child },
                build(2, 8, kept(1)),
            ],
            vec![],
        ],
        10,
    );
    assert_eq!(
        (p.initial(), p.end, p.steps()),
        (1, OrderedEnd::Deadlock, &[(0, 1)][..])
    );
    assert_eq!(
        p.roots()[1],
        Initial {
            ordinal: 1,
            result: Kept {
                state: vec![0],
                key: New,
                code: 0
            }
        }
    );
    assert_eq!(
        p.edges().cloned().collect::<Vec<_>>(),
        [Edge {
            parent: 0,
            occurrence: 1,
            action: 4,
            action_index: 1,
            slot: 1,
            cursor: vec![6, 16],
            copy: 0,
            result: Kept {
                state: vec![1],
                key: New,
                code: 0
            }
        }]
    );
    assert_eq!((p.rows()[0][2].copy, p.rows()[0][3].slot), (1, 2));
    for edge in &p.rows()[0][2..] {
        assert_eq!(
            edge.result,
            Kept {
                state: vec![1],
                key: Seen(1),
                code: 0
            }
        );
    }
    assert_eq!(
        p.counts,
        WorkerStop {
            initial: 2,
            generated: 6,
            distinct: 2,
            queue: 0,
            diameter: 2
        }
    );
}

#[test]
fn init_stops_on_the_pruned_ordinal() {
    let p = run(vec![kept(3), prune(42, 7), kept(5)], vec![], 1);
    assert_eq!(
        (p.end, p.initial(), p.roots().len(), p.steps().len()),
        (OrderedEnd::Init, 1, 2, 0)
    );
    assert_eq!(
        p.roots()[1],
        Initial {
            ordinal: 1,
            result: Pruned {
                state: vec![42],
                code: 7
            }
        }
    );
    assert_eq!(
        p.counts,
        WorkerStop {
            initial: 2,
            generated: 2,
            distinct: 1,
            queue: 1,
            diameter: 1
        }
    );
}

#[test]
fn first_pruned_sibling_wins_even_when_both_fail_the_same_check() {
    let p = run(
        vec![kept(0)],
        vec![vec![
            build(0, 1, kept(0)),
            build(1, 4, prune(13, 0)),
            build(1, 5, prune(14, 3)),
            build(2, 6, prune(15, 3)),
        ]],
        1,
    );
    assert_eq!(
        (p.end, p.steps(), p.rows()[0].len()),
        (OrderedEnd::Successor, &[(0, 2)][..], 3)
    );
    assert_eq!(
        p.rows()[0][2],
        Edge {
            parent: 0,
            occurrence: 2,
            action: 4,
            action_index: 2,
            slot: 1,
            cursor: vec![5, 15],
            copy: 0,
            result: Pruned {
                state: vec![14],
                code: 3
            }
        }
    );
    assert_eq!(
        p.counts,
        WorkerStop {
            initial: 1,
            generated: 4,
            distinct: 1,
            queue: 0,
            diameter: 1
        }
    );
}

#[test]
fn failed_build_and_deadlock_follow_dequeue_order() {
    for chunk in [1, 2, usize::MAX] {
        for result in [
            Fault {
                state: vec![Some(73)],
                site: 17,
                raised: RaisedKind::Core,
            },
            Overflow {
                state: vec![None],
                site: 18,
                reason: Some(warpspec_abi::TrapReason::Capacity),
            },
            Incomplete(vec![None]),
        ] {
            let rows = vec![
                vec![build(0, 2, prune(2, 0)), build(3, 8, result.clone())],
                vec![],
            ];
            let p = run(vec![kept(0), kept(1)], rows.clone(), chunk);
            let e = &p.rows()[0][1];
            assert_eq!(
                (
                    p.end,
                    p.rows().len(),
                    e.action,
                    e.slot,
                    e.occurrence,
                    e.cursor.as_slice()
                ),
                (OrderedEnd::Successor, 1, 12, 3, 1, &[8, 18][..])
            );
            assert!(
                matches!((&result,&e.result),
                (Fault{..},Fault{state,site:17,raised:RaisedKind::Core}) if state==&[Some(73)])
                    || matches!((&result,&e.result),(Overflow{..},Overflow{state,site:18,reason:Some(warpspec_abi::TrapReason::Capacity)}) if state==&[None])
                    || matches!((&result,&e.result),(Incomplete(_),Incomplete(state)) if state==&[None])
            );
            assert_eq!(
                p.counts,
                WorkerStop {
                    initial: 2,
                    generated: if matches!(result, Incomplete(_)) {
                        4
                    } else {
                        3
                    },
                    distinct: 2,
                    queue: 1,
                    diameter: 1
                }
            );
            let first = run(vec![kept(1), kept(0)], rows, chunk);
            assert_eq!(
                (
                    first.initial(),
                    first.end,
                    first.rows().to_vec(),
                    first.counts.generated
                ),
                (0, OrderedEnd::Deadlock, vec![vec![]], 2)
            );
        }
    }
}

fn graph(chunk: usize) -> OrderedPath {
    let wide = Kept {
        state: vec![4],
        key: (1u128 << 100) | 3,
        code: 0,
    };
    run(
        vec![prune(99, 0), kept(0), kept(1), kept(2)],
        vec![
            vec![
                build(0, 1, prune(8, 0)),
                build(1, 2, kept(3)),
                build(
                    2,
                    3,
                    Kept {
                        state: vec![33],
                        key: 3,
                        code: 0,
                    },
                ),
            ],
            vec![build(2, 4, wide)],
            vec![build(0, 5, kept(3))],
            vec![build(1, 6, prune(9, 0))],
            vec![build(2, 7, kept(5))],
            vec![build(3, 8, prune(55, 6))],
        ],
        chunk,
    )
}

#[test]
fn wide_keys_keep_both_parents_and_raw_view_duplicates() {
    let p = graph(2);
    assert_eq!(
        p.rows()[0][2].result,
        Kept {
            state: vec![33],
            key: Seen(3),
            code: 0
        }
    );
    assert_eq!(
        p.rows()[1][0].result,
        Kept {
            state: vec![4],
            key: New,
            code: 0
        }
    );
    assert_eq!(
        (p.initial(), p.steps().to_vec(), p.counts.distinct),
        (2, vec![(1, 0), (4, 0), (5, 0)], 6)
    );
}

#[test]
fn partial_and_whole_runs_have_identical_history_and_path() {
    let p = graph(usize::MAX);
    assert_eq!(
        p.counts,
        WorkerStop {
            initial: 4,
            generated: 12,
            distinct: 6,
            queue: 0,
            diameter: 3
        }
    );
    assert_eq!(
        p.edges()
            .map(|e| (e.action, e.slot, e.cursor.clone()))
            .collect::<Vec<_>>(),
        [
            (9, 2, vec![4, 14]),
            (9, 2, vec![7, 17]),
            (12, 3, vec![8, 18])
        ]
    );
    assert_eq!(
        p.rows()[5][0].result,
        Pruned {
            state: vec![55],
            code: 6
        }
    );
    for chunk in [1, 2] {
        assert_eq!(graph(chunk), p);
    }
}

#[test]
fn failing_discovery_is_inserted_but_not_queued() {
    let p = run(
        vec![kept(0)],
        vec![vec![
            build(0, 3, kept(1)),
            build(
                1,
                5,
                Kept {
                    state: vec![52],
                    key: 9,
                    code: 2,
                },
            ),
            build(2, 7, kept(7)),
        ]],
        10,
    );
    for (i, n) in [3, 5].into_iter().enumerate() {
        assert_eq!(
            p.rows()[0][i].claim_occurrence(),
            warpspec_abi::wire::claim::Occurrence {
                action: 4,
                emission: i as u64,
                slot: i as u32,
                cursor: vec![n, n + 10],
                copy: 0
            }
        );
    }
    assert_eq!(
        p.rows()[0][1].result,
        Kept {
            state: vec![52],
            key: New,
            code: 2
        }
    );
    assert_eq!((p.rows()[0].len(), p.steps().to_vec()), (2, vec![(0, 1)]));
    assert_eq!(
        p.counts,
        WorkerStop {
            initial: 1,
            generated: 3,
            distinct: 3,
            queue: 1,
            diameter: 2
        }
    );
    assert_eq!(
        p.later(),
        [LaterBuild {
            state: vec![7],
            standing: LaterStanding::New,
        }]
    );
}

#[test]
fn builds_after_a_failed_successor_name_what_the_search_made_of_them() {
    let fails = Kept {
        state: vec![52],
        key: 9,
        code: 2,
    };
    let same_view = Kept {
        state: vec![53],
        key: 9,
        code: 0,
    };
    let row = vec![
        build(0, 1, kept(1)),
        build(1, 2, fails),
        build(1, 3, Candidate::Intermediate),
        build(1, 4, same_view),
        build(1, 5, prune(80, 3)),
        build(2, 6, kept(0)),
        build(2, 7, kept(4)),
        build(2, 8, Candidate::Trapped(vec![2])),
        build(2, 9, kept(5)),
    ];
    let later = |state, standing| LaterBuild {
        state: vec![state],
        standing,
    };
    let seen = |discovery, state| LaterStanding::Seen {
        discovery,
        representative: vec![state],
    };
    for chunk in [1, 10] {
        let p = run(vec![kept(0)], vec![row.clone()], chunk);
        assert_eq!(p.rows()[0].len(), 2);
        assert_eq!(p.counts.generated, 3);
        assert_eq!(
            p.later(),
            [
                later(53, seen(2, 52)),
                later(80, LaterStanding::Pruned),
                later(0, seen(0, 0)),
                later(4, LaterStanding::New),
            ]
        );
    }
}

#[test]
fn invalid_evidence_cannot_supply_a_path() {
    let b = build(1, 3, kept(0));
    for row in [
        vec![
            build(0, 0, prune(1, 0)),
            Build {
                copy: 1,
                ..build(0, 0, prune(1, 1))
            },
        ],
        vec![Build {
            copy: 1,
            ..b.clone()
        }],
        vec![
            b.clone(),
            Build {
                copy: 1,
                result: kept(9),
                ..b
            },
        ],
        vec![build(4, 0, kept(1))],
        vec![build(0, 1, Incomplete(vec![Some(3)]))],
    ] {
        let mut g = Graph {
            roots: vec![kept(0)],
            rows: vec![row],
            chunk: 1,
        };
        assert!(matches!(
            reconstruct_ordered(&mut g, 10),
            Err(warpspec_trace::search::Error::Evidence(_))
        ));
    }
    let o = OrderedOffsets::new(&[0, 1, 2], 1).unwrap();
    assert_eq!(o.ends(), &[0, 1]);
    assert!(o.rows(vec![]).is_err());
    assert_eq!(
        OrderedOffsets::new(&[1, u32::MAX], 10).unwrap_err().state,
        1
    );
}

#[test]
fn incomplete_init_counts_the_attempt_but_generation_failure_does_not() {
    for (last, count) in [
        (Incomplete(vec![None]), 2),
        (
            Overflow {
                state: vec![None],
                site: 2,
                reason: None,
            },
            1,
        ),
    ] {
        let p = run(vec![kept(0), last], vec![], 1);
        assert_eq!(
            (p.end, p.initial(), p.counts),
            (
                OrderedEnd::Init,
                1,
                WorkerStop {
                    initial: count,
                    generated: count,
                    distinct: 1,
                    queue: 1,
                    diameter: 1
                }
            )
        );
    }
}

/// A search no check stops keeps every occurrence of every state, those past the last new
/// state too, with its closing counts, and one a check stops keeps nothing
#[test]
fn a_whole_graph_keeps_every_row_and_a_stopped_one_none() {
    let roots = vec![prune(80, 0), kept(0)];
    let rows = |last: Row| vec![vec![build(0, 0, kept(1)), build(1, 0, prune(99, 0))], last];
    for chunk in [1, 10] {
        let mut whole = Graph {
            roots: roots.clone(),
            rows: rows(vec![build(2, 3, kept(1)), build(3, 0, kept(0))]),
            chunk,
        };
        let g = reconstruct_graph(&mut whole, 100).unwrap().unwrap();
        assert_eq!(
            g.counts,
            Some(WorkerStop {
                initial: 2,
                generated: 6,
                distinct: 2,
                queue: 0,
                diameter: 2,
            })
        );
        assert_eq!(
            g.roots
                .iter()
                .map(|r| (r.ordinal, matches!(r.result, Kept { key: New, .. })))
                .collect::<Vec<_>>(),
            [(0, false), (1, true)]
        );
        let edges: Vec<Vec<_>> = g
            .rows
            .iter()
            .map(|row| {
                row.iter()
                    .map(|e| match &e.result {
                        Kept { state, key, .. } => (e.parent, e.action, state[0], Some(*key)),
                        Pruned { state, .. } => (e.parent, e.action, state[0], None),
                        other => panic!("{other:?}"),
                    })
                    .collect()
            })
            .collect();
        assert_eq!(
            edges,
            [
                vec![(0, 4, 1, Some(New)), (0, 4, 99, None)],
                vec![(1, 9, 1, Some(Seen(1))), (1, 12, 0, Some(Seen(0)))],
            ]
        );
        // state 1 has no successor
        let mut stopped = Graph {
            roots: roots.clone(),
            rows: rows(Vec::new()),
            chunk,
        };
        assert!(reconstruct_graph(&mut stopped, 100).unwrap().is_none());
    }
}

/// The PROPERTIES' checks a walk made, of which the one `fails` names fails
#[derive(Default)]
struct Script {
    made: Vec<String>,
    fails: &'static str,
}

impl Script {
    fn check(&mut self, check: String) -> Option<String> {
        self.made.push(check.clone());
        (check == self.fails).then_some(check)
    }
}

impl Properties for Script {
    type Failure = String;

    fn found(&mut self, state: &[u64]) -> Option<String> {
        self.check(format!("found {}", state[0]))
    }
    fn initial(&mut self, state: &[u64], fate: Fate) -> Option<String> {
        self.check(format!("initial {} {fate:?}", state[0]))
    }
    fn step(&mut self, source: &[u64], state: &[u64], fate: Fate) -> Option<String> {
        self.check(format!("step {} {} {fate:?}", source[0], state[0]))
    }
    fn expanded(&mut self, source: &[u64], initial: bool, row: &[Edge]) -> Option<String> {
        let next = next_states(source, row).concat();
        self.check(format!("expanded {} {initial} {next:?}", source[0]))
    }
}

/// Initial 0, pruned 7 and 0 again, 0 -> 1, 1, pruned 9, 2, then 1 -> 0 and 2 -> 2
fn checked_graph() -> Graph {
    Graph {
        roots: vec![kept(0), prune(7, 0), kept(0)],
        rows: vec![
            vec![
                build(0, 0, kept(1)),
                build(1, 0, kept(1)),
                build(2, 0, prune(9, 0)),
                build(2, 1, kept(2)),
            ],
            vec![build(0, 0, kept(0))],
            vec![build(0, 0, kept(2))],
        ],
        chunk: 2,
    }
}

#[test]
fn properties_are_checked_where_tlc_checks_them() {
    let mut all = Script::default();
    let passed = reconstruct_checked(&mut checked_graph(), 100, &mut all);
    assert!(passed.is_err());
    let order = [
        "found 0",
        "initial 0 Kept",
        "initial 7 Pruned",
        "step 0 1 Kept",
        "step 0 1 Seen",
        "step 0 2 Kept",
        "expanded 0 true [1, 2, 0]",
        "step 1 0 Seen",
        "expanded 1 false [0, 1]",
        "step 2 2 Seen",
        "expanded 2 false [2]",
    ];
    assert_eq!(all.made, order);

    // the generated, distinct and queued states as each check fails
    let counts = [
        (1, 1, 1),
        (1, 1, 1),
        (2, 1, 1),
        (4, 2, 0),
        (5, 2, 1),
        (7, 3, 1),
        (7, 3, 2),
        (8, 3, 1),
        (8, 3, 1),
        (9, 3, 0),
        (9, 3, 0),
    ];
    for (k, (fails, (generated, distinct, queue))) in order.into_iter().zip(counts).enumerate() {
        let mut script = Script {
            fails,
            ..Script::default()
        };
        let path = reconstruct_checked(&mut checked_graph(), 100, &mut script).unwrap();
        assert_eq!(path.end, OrderedEnd::Property(fails.to_owned()));
        assert_eq!(script.made, order[..=k], "{fails}");
        let c = path.counts;
        assert_eq!(
            (c.generated, c.distinct, c.queue),
            (generated, distinct, queue),
            "{fails}"
        );
        let expanded = match k {
            0..3 => None,
            3..7 => Some((&[0][..], true)),
            7..9 => Some((&[1][..], false)),
            _ => Some((&[2][..], false)),
        };
        assert_eq!(path.expanded(), expanded, "{fails}");
    }
}

/// An initial state's tableau atoms come before its invariants, a successor's `[][A]_v` after
#[test]
fn the_search_s_own_failures_keep_their_place_among_the_properties() {
    let failed = |s| Kept {
        state: vec![s],
        key: s.into(),
        code: 1,
    };
    let walk = |roots, rows, fails| {
        let mut script = Script {
            fails,
            ..Script::default()
        };
        let mut graph = Graph {
            roots,
            rows,
            chunk: 2,
        };
        let path = reconstruct_checked(&mut graph, 100, &mut script).unwrap();
        (path.end, script.made)
    };
    assert_eq!(
        walk(vec![failed(0)], vec![], "found 0"),
        (
            OrderedEnd::Property("found 0".to_owned()),
            vec!["found 0".to_owned()]
        )
    );
    assert_eq!(
        walk(vec![failed(0)], vec![], "initial 0 Kept"),
        (OrderedEnd::Init, vec!["found 0".to_owned()])
    );
    let (end, made) = walk(
        vec![kept(0)],
        vec![vec![build(0, 0, failed(1))]],
        "step 0 1 Kept",
    );
    assert_eq!(end, OrderedEnd::Successor);
    assert_eq!(made, ["found 0", "initial 0 Kept"]);
    let (end, made) = walk(vec![kept(0)], vec![vec![]], "expanded 0 true [0]");
    assert_eq!(end, OrderedEnd::Deadlock);
    assert_eq!(made, ["found 0", "initial 0 Kept"]);
}
