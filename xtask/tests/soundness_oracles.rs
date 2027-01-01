use Action::*;
use Contract::*;
use warpspec_syntax::{Library, cfg, check_file, parse};
use xtask::fuzz::soundness_oracles::*;

fn parsed<T>(pair: &[Model<T>; 2]) {
    assert!(pair[0].tla != pair[1].tla || pair[0].cfg != pair[1].cfg);
    for case in pair {
        let module = parse("Sample", &case.tla).unwrap_or_else(|e| panic!("{e:?}\n{}", case.tla));
        assert_eq!(module.name.name.as_ref(), "Sample");
        let cfg = cfg::parse("Sample.cfg", &case.cfg).unwrap();
        assert!(!cfg.check_deadlock());
        if let Some(spec) = cfg.specification {
            assert_eq!(spec.as_str(), "Spec");
            assert_eq!(cfg.properties[0].as_str(), "Live");
        } else {
            assert_eq!(cfg.init.unwrap().as_str(), "Init");
            assert_eq!(cfg.next.unwrap().as_str(), "Next");
        }
    }
}

fn checked<T>(pair: &[Model<T>; 2]) {
    parsed(pair);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("Sample.tla");
    for case in pair {
        std::fs::write(&path, &case.tla).unwrap();
        let result = check_file(&path, &Library::default());
        assert!(result.accepted(), "{:?}\n{}", result.errors(), case.tla);
    }
}

#[test]
fn fairness_distinguishes_intermittent_enablement() {
    let graph = Graph::witness();
    let flipped = |g: &Graph| {
        let mut mutant = g.clone();
        mutant.fairness = vec![Fair::Strong(A), Fair::Weak(B)];
        mutant.holds()
    };
    assert!(!graph.holds());
    assert!(flipped(&graph));
    assert_eq!(graph.fair_cycles(), [3, 4]);
    checked(&graph.pair());
    let smaller = graph.minimize(|g| g.fairness == graph.fairness && !g.holds() && flipped(g));
    assert_eq!(smaller.edges.len(), 3);
    parsed(&smaller.pair());
}

#[test]
fn fair_walk_can_require_both_lobes() {
    let graph = Graph {
        vertices: 4,
        edges: vec![
            Edge(0, A, 1),
            Edge(1, A, 0),
            Edge(0, B, 2),
            Edge(2, B, 0),
            Edge(1, B, 3),
            Edge(2, A, 3),
        ],
        fairness: vec![Fair::Strong(A), Fair::Strong(B)],
        goals: vec![Goal::Eventually(3)],
    };
    assert_eq!(graph.fair_cycles(), [7, 8]);
    assert!(!graph.holds());
    for edge in [Edge(0, A, 1), Edge(0, B, 2)] {
        let mut cut = graph.clone();
        cut.edges.retain(|&e| e != edge);
        assert!(!cut.fair_cycles().contains(&7));
    }
}

#[test]
fn prefixes_stutter_and_unreachable_states() {
    let mut graph = Graph {
        vertices: 4,
        edges: vec![Edge(0, A, 0), Edge(0, A, 1), Edge(1, A, 2), Edge(3, A, 3)],
        fairness: vec![Fair::Weak(A)],
        goals: vec![
            Goal::Eventually(1),
            Goal::Recurs(2),
            Goal::Settles(2),
            Goal::LeadsTo(1, 2),
            Goal::LeadsTo(3, 0),
        ],
    };
    assert_eq!(graph.fair_cycles(), [4]);
    assert!(graph.holds());
    checked(&graph.pair());
    for goal in [
        Goal::Eventually(3),
        Goal::Recurs(1),
        Goal::Settles(0),
        Goal::LeadsTo(2, 1),
    ] {
        graph.goals.push(goal);
        assert!(!graph.holds());
        graph.goals.pop();
    }
    graph.fairness.clear();
    assert_eq!(graph.fair_cycles(), [1, 2, 4]);
}

#[test]
fn graph_pairs_are_reproducible_and_merged_cycles_stop() {
    let mut passes = 0;
    for (graph, replay) in graphs(41).zip(graphs(41)).take(256) {
        assert_eq!(graph, replay);
        assert!(
            (1..=4).contains(&graph.vertices)
                && graph.edges.len() <= 8
                && graph.fairness.len() <= 2
        );
        passes += usize::from(graph.holds());
        let pair = graph.pair();
        parsed(&pair);
        assert_eq!(pair[0].contract, pair[1].contract);
    }
    assert!((1..256).contains(&passes));
    for pair in merged_views() {
        checked(&pair);
        assert_eq!(pair[0].contract, MustAnswer(true));
        assert_eq!(pair[1].contract, MustStop(Reason::MergedCycle));
    }
}

#[test]
fn recursive_images_rename_keys_and_values() {
    use Value::*;
    assert_eq!(closure(2, &[vec![0, 0]]), Err(Reason::NotPerm));
    assert_eq!(closure(3, &[vec![1, 2, 0]]).unwrap().len(), 3);
    let nested = |x, y| {
        Record(
            [(
                "f".into(),
                Function([(Atom(x), Tuple(vec![Atom(y), Set([Atom(x)].into())]))].into()),
            )]
            .into(),
        )
    };
    assert_eq!(nested(0, 1).rename(&symmetric(2)[1]), nested(1, 0));
    for n in 2..=3 {
        let group = symmetric(n);
        assert_eq!(group.len(), if n == 2 { 2 } else { 6 });
        let state = [nested(0, 1), Atom(1), Atom(0)];
        for order in symmetric(3) {
            let c = canonical(&state, &group, &order);
            assert_eq!(canonical(&c, &group, &order), c);
            for g in &group {
                let image = state.each_ref().map(|v| v.rename(g));
                assert_eq!(canonical(&image, &group, &order), c);
            }
        }
    }
}

#[test]
fn projected_partitions_compare_all_variable_orders() {
    for case in orbits() {
        let pair = case.pair();
        checked(&pair);
        let parts = case.partitions();
        assert_eq!(parts.len(), if case.variables == 2 { 2 } else { 6 });
        let classes = match (case.variables, case.atoms) {
            (2, _) => 2,
            (3, 2) => 4,
            _ => 5,
        };
        assert_eq!(pair[0].contract, MustAnswer(classes));
        match case.view {
            View::First => {
                assert!(parts.iter().any(|p| p != &parts[0]));
                assert_eq!(pair[1].contract, MustStop(Reason::VariableOrder));
                let small =
                    case.minimize(|x| x.pair()[1].contract == MustStop(Reason::VariableOrder));
                assert_eq!((small.variables, small.atoms), (2, 2));
            }
            View::Full | View::Equality => {
                assert!(parts.iter().all(|p| p == &parts[0]));
                assert_eq!(
                    pair[1].contract,
                    MustAnswer(if case.view == View::Full { classes } else { 2 })
                );
            }
        }
    }
}

#[test]
fn first_concrete_state_breaks_asymmetric_ties() {
    let pair = symmetry_ties(false);
    checked(&pair);
    assert_eq!(
        pair.map(|m| m.contract),
        [MustAnswer(true), MustAnswer(false)]
    );
    let invalid = symmetry_ties(true);
    checked(&invalid);
    assert!(
        invalid
            .iter()
            .all(|m| m.contract == MustStop(Reason::NotPerm))
    );
}

#[test]
fn action_paths_are_distinct_from_function_values() {
    let once = Counts {
        generated: 3,
        distinct: 3,
        depth: 3,
    };
    let twice = Counts {
        generated: 5,
        ..once
    };
    for case in counters() {
        let pair = case.pair();
        checked(&pair);
        assert_eq!(
            case.body.force(),
            [
                case.body.lookup(Key::Empty),
                case.body.lookup(Key::Singleton)
            ]
        );
        assert_eq!(case.body.force(), [true, case.body != Body::Ordered]);
        assert_eq!(case.counts(true), once);
        assert_eq!(pair[1].contract, MustAnswer(once));
        if case.body == Body::Alternatives && case.read == Read::Action {
            assert_eq!(case.counts(false), twice);
            assert_eq!(pair[0].contract, ForcedDecline(Reason::StoredAction));
            let small = case.minimize(|c| c.counts(false) != c.counts(true));
            assert_eq!(small.wrapper, Wrapper::Direct);
            assert_eq!(small.body, Body::Alternatives);
        } else {
            assert_eq!(case.counts(false), once);
            assert_eq!(pair[0].contract, MustAnswer(once));
        }
    }
}

fn skip_pruned_checks(case: &Events) -> Stream {
    let mut mutant = case.clone();
    if case.prune == case.forbidden {
        mutant.forbidden = 0;
    }
    mutant.evaluate()
}

#[test]
fn ordered_events_preserve_duplicates_and_check_pruned_states() {
    use Arm::*;
    let case = Events {
        arms: vec![
            Disabled(1),
            Exists { bound: 3, value: 1 },
            Assign(2),
            DivideByZero,
        ],
        prune: 2,
        forbidden: 2,
    };
    let kept = Candidate {
        arm: 1,
        value: 1,
        disposition: Disposition::Kept,
    };
    let pruned = Candidate {
        arm: 2,
        value: 2,
        disposition: Disposition::Pruned,
    };
    let stream = case.evaluate();
    assert_eq!(stream.candidates, [kept, kept, kept, pruned]);
    assert_eq!(stream.fault, Some(Fault::Invariant(pruned)));
    let pair = case.pair();
    checked(&pair);
    assert_eq!(pair[0].contract, MustAnswer(stream.clone()));
    assert_eq!(
        pair[1].contract,
        MustAnswer(Stream {
            candidates: vec![],
            fault: Some(Fault::Division(0))
        })
    );
    let mut dropped = stream.clone();
    dropped.candidates.dedup();
    assert_ne!(dropped, stream);
    let unchecked = skip_pruned_checks(&case);
    assert_eq!(unchecked.candidates, stream.candidates);
    assert_eq!(unchecked.fault, Some(Fault::Division(3)));
    assert_ne!(unchecked, stream);
    let small = case.minimize(|c| {
        let s = c.evaluate();
        s.candidates.windows(2).any(|w| w[0] == w[1])
            && matches!(s.fault, Some(Fault::Invariant(_)))
    });
    assert_eq!(small.arms, [Exists { bound: 2, value: 1 }, Assign(2)]);
    parsed(&small.pair());
}

#[test]
fn all_small_arm_orders_render() {
    assert_eq!(events().count(), 780);
    for case in events() {
        let pair = case.pair();
        parsed(&pair);
        let cfg = cfg::parse("Sample.cfg", &pair[0].cfg).unwrap();
        assert_eq!(cfg.constraints[0].as_str(), "Keep");
        assert_eq!(cfg.invariants[0].as_str(), "Safe");
        let stream = case.evaluate();
        assert_eq!(pair[0].contract, MustAnswer(stream.clone()));
        let pruned_failure = matches!(
            stream.fault,
            Some(Fault::Invariant(Candidate {
                disposition: Disposition::Pruned,
                ..
            }))
        );
        assert_eq!(skip_pruned_checks(&case) != stream, pruned_failure);
        let mut dedup = stream.clone();
        dedup.candidates.dedup();
        let repeated = stream.candidates.iter().any(|c| {
            matches!(case.arms[c.arm], Arm::Exists { bound: 2.., .. }) && c.value != case.forbidden
        });
        assert_eq!(dedup != stream, repeated);
        assert!(stream.candidates.windows(2).all(|w| w[0].arm <= w[1].arm));
        if let Some(Fault::Invariant(c)) = stream.fault {
            assert_eq!(stream.candidates.last(), Some(&c));
            assert_eq!(c.value, case.forbidden);
        }
    }
}
