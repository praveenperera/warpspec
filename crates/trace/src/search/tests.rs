use super::*;
use crate::row::Overflow;

/// x counts up from its initial values by 1 (slot 0) or 2 (slot 1) to `top`, which
/// deadlocks; the invariant `x # bad` fails with code 1. The fingerprint is x itself
struct Counter {
    init: Vec<u64>,
    top: u64,
    bad: u64,
    run: usize,
    calls: usize,
    /// How many times each successor is emitted, as a slot TLC counts more than once
    copies: usize,
    /// The successor the CONSTRAINT prunes, and the one slot that prunes it when given
    prune: Option<(u64, Option<u32>)>,
    /// The state whose slot 1 overflows
    over: Option<u64>,
    /// The successor that trapped, which comes with state 0's fingerprint
    trap: Option<u64>,
    /// The state whose expansion fails
    raises: Option<u64>,
    init_pruned: Vec<u32>,
    init_at: Vec<u32>,
}

impl Expand for Counter {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(States {
            words: self.init.clone(),
            fingerprints: self.init.iter().map(|&x| x.into()).collect(),
            codes: self
                .init
                .iter()
                .map(|&x| u32::from(x == self.bad))
                .collect(),
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
        self.calls += 1;
        assert!(states.len() <= self.run);
        // a backend may stop short of the run; this one takes at most 3 states a call
        let states = &states[..states.len().min(3)];
        let mut e = Expansion::default();
        for (i, &x) in states.iter().enumerate() {
            if self.raises == Some(x) {
                return Err(format!("expanded {x}"));
            }
            if x >= self.top {
                e.finish_parent(i, true, None);
                continue;
            }
            let mut kept_of_parent = 0u32;
            let mut over = None;
            for (slot, step) in [(0, 1), (1, 2)].repeat(self.copies) {
                let t = (x + step).min(self.top);
                if slot == 1 && self.over == Some(x) {
                    over.get_or_insert(SEVENTH);
                    continue;
                }
                if let Some((p, by)) = self.prune
                    && t == p
                    && by.is_none_or(|k| k == slot)
                {
                    if t == self.bad {
                        e.push_pruned(PrunedKid {
                            parent: i as u32,
                            slot,
                            code: 1,
                            after_kids: kept_of_parent,
                            it: vec![x],
                        });
                    }
                    continue;
                }
                kept_of_parent += 1;
                let (key, code) = if self.trap == Some(t) {
                    (0, warpspec_abi::INV_OVERFLOW)
                } else {
                    (t.into(), u32::from(t == self.bad))
                };
                e.push_kept(i as u32, slot, &[t], key, code);
            }
            e.finish_parent(i, false, over);
        }
        Ok(e)
    }

    fn max_run(&self) -> usize {
        self.run
    }

    fn init_pruned(&self) -> &[u32] {
        &self.init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.init_at
    }
}

fn counter(init: &[u64], top: u64, bad: u64, run: usize) -> Counter {
    Counter {
        init: init.to_vec(),
        top,
        bad,
        run,
        calls: 0,
        copies: 1,
        prune: None,
        over: None,
        trap: None,
        raises: None,
        init_pruned: Vec::new(),
        init_at: Vec::new(),
    }
}

#[test]
fn a_search_stops_at_a_trapped_successor_unless_its_goal_came_first() {
    let find = |trap, bad, target| {
        let mut c = Counter {
            trap: Some(trap),
            ..counter(&[0], 9, bad, 2)
        };
        reconstruct(&mut c, target, 100)
    };
    // 0 steps to 1, then to 2
    let before = find(2, 1, Target::Invariant(1)).unwrap();
    assert_eq!(
        (before.states, before.end),
        (vec![vec![0], vec![1]], End::Last)
    );
    for (trap, bad, target) in [
        (1, 2, Target::Invariant(1)),
        (2, 3, Target::Invariant(1)),
        (2, 99, Target::Deadlock),
    ] {
        assert!(
            matches!(find(trap, bad, target), Err(Error::Evidence(_))),
            "{trap} {bad}"
        );
    }
}

/// Whether the trap and what follows it come in one batch or two
#[test]
fn a_search_reads_no_deadlock_or_overflow_past_a_trapped_successor() {
    // 0 steps to 1, which traps, and 9 deadlocks
    for run in [1, 2] {
        let dead = |init: &[u64], limit| {
            let mut c = Counter {
                trap: Some(1),
                copies: 2,
                ..counter(init, 9, 99, run)
            };
            reconstruct(&mut c, Target::Deadlock, limit)
        };
        let after = dead(&[0, 9], 100);
        assert!(matches!(after, Err(Error::Evidence(_))), "{run} {after:?}");
        assert_eq!(dead(&[9, 0], 100).unwrap().states, [[9]], "{run}");
        // past the limit the level's successors are no longer kept, yet still end it: 4
        // emits four over a limit of 3
        let past = dead(&[4, 0, 9], 3);
        assert!(matches!(past, Err(Error::Evidence(_))), "{run} {past:?}");
        assert_eq!(dead(&[4, 9, 0], 3).unwrap().states, [[9]], "{run}");

        // slot 0 builds x + 1 and slot 1 x + 2, which overflows from `over`
        let over = |init: &[u64], trap, over| {
            let mut c = Counter {
                trap: Some(trap),
                over: Some(over),
                ..counter(init, 9, 99, run)
            };
            reconstruct(&mut c, Target::Overflow, 100)
        };
        for init in [&[0][..], &[0, 4]] {
            let same = over(init, 1, 0);
            assert!(matches!(same, Err(Error::Evidence(_))), "{run} {same:?}");
        }
        let later = over(&[0, 4], 1, 4);
        assert!(matches!(later, Err(Error::Evidence(_))), "{run} {later:?}");
        let first = over(&[4, 0], 1, 4).unwrap();
        assert_eq!(
            (first.states, first.end),
            (vec![vec![4]], End::Overflow(1, Some(7))),
            "{run}"
        );
    }
}

#[test]
fn an_overflow_precedes_a_trapped_successor_of_a_later_slot_only() {
    for (slot, met) in [(0, false), (1, false), (2, true)] {
        let mut e = Expansion::default();
        e.push_kept(0, slot, &[5], 5, warpspec_abi::INV_OVERFLOW);
        e.finish_parent(0, false, Some(SEVENTH));
        let mut x = Script(e);
        for found in [
            reconstruct(&mut x, Target::Overflow, 100),
            label(&mut x, vec![vec![0]], Target::Overflow),
        ] {
            match found {
                Ok(path) => assert!(met && path.end == End::Overflow(1, Some(7)), "{slot}"),
                Err(e) => assert!(!met && matches!(e, Error::Evidence(_)), "{slot} {e}"),
            }
        }
    }
}

/// 4 steps to 5, which fails, and 0 to 1, which traps. The level's later batches would
/// raise if they were read
#[test]
fn a_goal_met_before_a_trap_resolves_at_the_trapped_prefix() {
    let want = |code| code == 1;
    let invariant = Goal::Invariant {
        kept: Some(&want),
        pruned: None,
    };
    for run in [1, 2] {
        for keep in [Keep::Paths(100), Keep::Settle(100), Keep::Frontier] {
            let search = |goals: &[Goal<'_>]| {
                let mut c = Counter {
                    trap: Some(1),
                    raises: Some(7),
                    ..counter(&[4, 0, 7, 8], 9, 5, run)
                };
                reconstruct_goals(&mut c, goals, keep)
            };
            let met = search(&[invariant]).unwrap().pop().unwrap().unwrap();
            assert_eq!(met.last.unwrap().state, [5], "{run} {keep:?}");
            assert_eq!(
                met.path.map(|p| p.states),
                (keep != Keep::Frontier).then(|| vec![vec![4], vec![5]]),
                "{run} {keep:?}"
            );
            let open = search(&[invariant, Goal::Deadlock]);
            assert!(matches!(open, Err(Error::Evidence(_))), "{run} {open:?}");
        }
    }
}

#[test]
fn a_walk_is_not_labeled_past_a_trapped_successor() {
    const TRAPPED: u32 = warpspec_abi::INV_OVERFLOW;
    let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
    let script = |of: &[(u64, u32)], pruned_after: Option<u32>| {
        let mut e = Expansion::default();
        for (slot, &(x, code)) in (0..).zip(of) {
            e.push_kept(0, slot, &[x], x.into(), code);
        }
        if let Some(after_kids) = pruned_after {
            e.push_pruned(PrunedKid {
                parent: 0,
                slot: 9,
                code: 1,
                after_kids,
                it: vec![0],
            });
        }
        e.finish_parent(0, false, None);
        Script(e)
    };
    // the failure the walk reported comes only after the trap
    for (of, pruned) in [
        (&[(5, TRAPPED), (6, 1)][..], None),
        (&[(5, TRAPPED)], Some(1)),
    ] {
        let e = label(&mut script(of, pruned), states(&[0]), Target::Invariant(1));
        assert!(matches!(e, Err(Error::Evidence(_))), "{e:?}");
    }
    let kept = label(
        &mut script(&[(6, 1), (5, TRAPPED)], None),
        states(&[0]),
        Target::Invariant(1),
    )
    .unwrap();
    assert_eq!((kept.states, kept.end), (states(&[0, 6]), End::Last));
    let pruned = label(
        &mut script(&[(5, TRAPPED)], Some(0)),
        states(&[0]),
        Target::Invariant(1),
    )
    .unwrap();
    assert!(matches!(pruned.end, End::Pruned(_)));

    // a step to the trapped state's own words, then one to a state built after it
    for to in [5, 6] {
        let e = label(
            &mut script(&[(4, 0), (5, TRAPPED), (6, 0)], None),
            states(&[0, to]),
            Target::Deadlock,
        );
        assert!(matches!(e, Err(Error::Evidence(_))), "{to} {e:?}");
    }
    let before = label(
        &mut script(&[(4, 0), (5, TRAPPED), (6, 0)], None),
        states(&[0, 4]),
        Target::Deadlock,
    )
    .unwrap();
    assert_eq!(before.slots, [0]);
    // only the parent that trapped is cut: 1 steps to the trapped 2 before 3, while 3, 4
    // and 6 meet no trap
    let mut c = Counter {
        trap: Some(2),
        ..counter(&[0], 9, 99, 2)
    };
    let next = label(&mut c, states(&[0, 1, 3]), Target::Deadlock);
    assert!(matches!(next, Err(Error::Evidence(_))), "{next:?}");
    let next = label(&mut c, states(&[3, 4, 6]), Target::Deadlock).unwrap();
    assert_eq!(next.slots, [0, 1]);
}

/// Init's state 0, whose expansion is the one given
/// Slot 1 overflows at site 7
const SEVENTH: Overflow = Overflow {
    slot: 1,
    site: Some(7),
};

struct Script(Expansion);

impl Expand for Script {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(kids(&[(0, 0)]))
    }

    fn expand(&mut self, _: &[u64]) -> Result<Expansion, String> {
        Ok(self.0.clone())
    }

    fn max_run(&self) -> usize {
        1
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

fn kids(of: &[(u64, u32)]) -> States {
    States {
        words: of.iter().map(|&(x, _)| x).collect(),
        fingerprints: of.iter().map(|&(x, _)| x.into()).collect(),
        codes: of.iter().map(|&(_, code)| code).collect(),
    }
}

#[test]
fn ends_at_a_failing_pruned_state_only_where_no_kept_one_fails() {
    let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
    // 3 is pruned wherever it is built: 1 builds it first, with slot 1
    for run in [1, 2, 64] {
        let mut c = Counter {
            prune: Some((3, None)),
            ..counter(&[0], 9, 3, run)
        };
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!(p.states, states(&[0, 1]), "run {run}");
        assert_eq!(p.slots, vec![0]);
        let at = PrunedEnd::Successor {
            slot: 1,
            it: vec![1],
        };
        assert_eq!(p.end, End::Pruned(at.clone()));
        assert_eq!(p.len(), 3);
        // a walk through 0 and 1 ends at the same pruned successor
        let q = label(&mut c, states(&[0, 1]), Target::Invariant(1)).unwrap();
        assert_eq!((q.slots, q.end), (vec![0], End::Pruned(at)));
    }
    // pruned only when slot 1 builds it, 3 is kept from 2 at the same depth, but 1 comes
    // first in the level, so its pruned successor is the one TLC meets first
    for run in [1, 2, 64] {
        let mut c = Counter {
            prune: Some((3, Some(1))),
            ..counter(&[0], 9, 3, run)
        };
        let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
        assert_eq!(p.states, states(&[0, 1]), "run {run}");
        let at = PrunedEnd::Successor {
            slot: 1,
            it: vec![1],
        };
        assert_eq!(p.end, End::Pruned(at), "run {run}");
    }
    // pruned only when slot 0 builds it, 3 is kept from 1's slot 1 before 2's slot 0
    // prunes it
    let mut c = Counter {
        prune: Some((3, Some(0))),
        ..counter(&[0], 9, 3, 2)
    };
    let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
    assert_eq!((p.states, p.end), (states(&[0, 1, 3]), End::Last));
    // a pruned initial state that fails ends the path before any state, unless a kept one
    // fails too
    let mut c = Counter {
        init_pruned: vec![0, 1],
        ..counter(&[0], 9, 3, 2)
    };
    let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
    assert_eq!(p, pruned_init(1));
    assert_eq!(p.len(), 1);
    let mut c = Counter {
        init_pruned: vec![1],
        ..counter(&[0, 3], 9, 3, 2)
    };
    let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
    assert_eq!((p.states, p.end), (states(&[3]), End::Last));
    // when init_at places the pruned initial failure before the kept one, the pruned one wins
    let mut c = Counter {
        init_pruned: vec![1],
        init_at: vec![1, 2, 0],
        ..counter(&[0, 3], 9, 3, 2)
    };
    let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
    assert_eq!(p, pruned_init(0));
}

/// `PrunedFirst`: from x = 0, slot 0 builds x = 1, which the CONSTRAINT prunes, and slot 1
/// x = 2, which it keeps, both failing `Inv`; with `family` slot 0 builds both, the pruned
/// one first
struct TwoFailures {
    after_kids: u32,
    family: bool,
}

impl Expand for TwoFailures {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(States {
            words: vec![0],
            fingerprints: vec![0],
            codes: vec![0],
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
        let mut e = Expansion::default();
        for (i, &x) in states.iter().enumerate() {
            e.finish_parent(i, false, None);
            if x != 0 {
                continue;
            }
            e.push_pruned(PrunedKid {
                parent: i as u32,
                slot: 0,
                code: 1,
                after_kids: self.after_kids,
                it: vec![0],
            });
            e.push_kept(i as u32, u32::from(!self.family), &[2], 2, 1);
        }
        Ok(e)
    }

    fn max_run(&self) -> usize {
        64
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

#[test]
fn impossible_pruned_position_rejects_the_whole_batch() {
    let mut graph = TwoFailures {
        family: false,
        after_kids: 2,
    };
    assert!(matches!(
        reconstruct(&mut graph, Target::Invariant(1), 100),
        Err(Error::Evidence(_))
    ));
}

/// TLC meets the pruned x = 1 of slot 0 before the kept x = 2 of slot 1 and ends its trace
/// there, as the CPU runner does; where one slot builds both, the kept successors emitted
/// before the pruned one (`after_kids`) order them the same way
#[test]
fn a_pruned_failure_of_an_earlier_slot_beats_a_later_kept_one() {
    for family in [false, true] {
        let p = reconstruct(
            &mut TwoFailures {
                family,
                after_kids: 0,
            },
            Target::Invariant(1),
            100,
        )
        .unwrap();
        assert_eq!(p.states, vec![vec![0]], "family {family}");
        assert_eq!(
            p.end,
            End::Pruned(PrunedEnd::Successor {
                slot: 0,
                it: vec![0],
            }),
            "family {family}"
        );
    }
}

#[test]
fn ends_at_the_first_state_that_overflows() {
    let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
    for run in [1, 2, 64] {
        // level 2 is [3, 4], and 4's slot 1 overflows
        let mut c = Counter {
            over: Some(4),
            ..counter(&[0], 9, 100, run)
        };
        let p = reconstruct(&mut c, Target::Overflow, 100).unwrap();
        assert_eq!(p.states, states(&[0, 2, 4]), "run {run}");
        assert_eq!((p.slots, p.end), (vec![1, 1], End::Overflow(1, Some(7))));
        let q = label(&mut c, states(&[0, 2, 4]), Target::Overflow).unwrap();
        assert_eq!(q.end, End::Overflow(1, Some(7)));
        assert!(matches!(
            label(&mut c, states(&[0, 2]), Target::Overflow),
            Err(Error::Broken(1))
        ));
    }
}

#[test]
fn finds_the_first_shortest_path_in_level_order() {
    // level 2 is [3, 4], 3 first as 1's new successor, so 5 is 3 + 2 rather than 4 + 1
    let mut c = counter(&[0], 9, 5, 1);
    let p = reconstruct(&mut c, Target::Invariant(1), 100).unwrap();
    assert_eq!(p.states, vec![vec![0], vec![1], vec![3], vec![5]]);
    assert_eq!(p.slots, vec![0, 1, 1]);
    // the result does not depend on how many states a run expands at once
    for run in [2, 3, 64] {
        let q = reconstruct(&mut counter(&[0], 9, 5, run), Target::Invariant(1), 100).unwrap();
        assert_eq!(q, p, "run {run}");
    }
}

#[test]
fn labels_a_walk_with_the_first_slot_of_each_step() {
    let states = |xs: &[u64]| xs.iter().map(|&x| vec![x]).collect::<Vec<_>>();
    // each emitted twice, so the first copy's slot names the step
    for run in [1, 2, 64] {
        let mut c = counter(&[0], 9, 5, run);
        c.copies = 2;
        // under an invariant code the walk goes on to the successor that failed
        let p = label(&mut c, states(&[0, 1, 3]), Target::Invariant(1)).unwrap();
        assert_eq!(p.states, states(&[0, 1, 3, 5]), "run {run}");
        assert_eq!(p.slots, vec![0, 1, 1], "run {run}");
        let d = label(&mut c, states(&[1, 3, 5, 7, 9]), Target::Deadlock).unwrap();
        assert_eq!((d.states.len(), d.slots), (5, vec![1, 1, 1, 1]));
    }
    // 0 never steps to 4, and 3 has no successor failing code 2
    let mut c = counter(&[0], 9, 5, 4);
    assert!(matches!(
        label(&mut c, states(&[0, 1, 4]), Target::Deadlock),
        Err(Error::Broken(1))
    ));
    assert!(matches!(
        label(&mut c, states(&[0, 1, 3]), Target::Invariant(2)),
        Err(Error::Broken(2))
    ));
    assert!(matches!(
        label(&mut c, Vec::new(), Target::Deadlock),
        Err(Error::Broken(0))
    ));
}

#[test]
fn initial_failures_and_deadlocks() {
    let p = reconstruct(&mut counter(&[3, 7, 7], 9, 7, 4), Target::Invariant(1), 10).unwrap();
    assert_eq!(p.states, vec![vec![7]]);
    assert!(p.slots.is_empty());

    // level 4 is [8, 9], and 9 deadlocks: 1 -> 3 -> 5 -> 7 -> 9
    let d = reconstruct(&mut counter(&[1], 9, 100, 1), Target::Deadlock, 100).unwrap();
    assert_eq!(d.states.last(), Some(&vec![9]));
    assert_eq!(d.states.len(), 5);
}

#[test]
fn applies_the_limit_as_the_cpu_runner_does() {
    // a deadlock later in a level is still found once the level's successors pass the
    // limit: 1, 2, 5 and 6 are four successors over a limit of 3, and 9 deadlocks
    let d = reconstruct(&mut counter(&[0, 4, 9], 9, 100, 1), Target::Deadlock, 3).unwrap();
    assert_eq!(d.states, vec![vec![9]]);
    let e = reconstruct(&mut counter(&[0, 4, 9], 9, 6, 1), Target::Invariant(1), 3);
    assert!(matches!(e, Err(Error::Limit(3))), "{e:?}");
    // successors added after the level's states count only once the level is done
    let d = reconstruct(&mut counter(&[0, 9], 9, 100, 1), Target::Deadlock, 2).unwrap();
    assert_eq!(d.states, vec![vec![9]]);
    // a failure in a level whose states pass the limit is not reached, even when it is
    // the level's first new state: 0 -> [1, 2] holds three states
    let e = reconstruct(&mut counter(&[0], 9, 1, 1), Target::Invariant(1), 2).unwrap_err();
    assert!(matches!(e, Error::Limit(2)), "{e}");
    let p = reconstruct(&mut counter(&[0], 9, 1, 1), Target::Invariant(1), 3).unwrap();
    assert_eq!(p.states, vec![vec![0], vec![1]]);
    // every copy of a successor counts before they are deduplicated: 0 -> [1, 2, 1, 2]
    let twice = || Counter {
        copies: 2,
        ..counter(&[0], 9, 1, 1)
    };
    let e = reconstruct(&mut twice(), Target::Invariant(1), 3).unwrap_err();
    assert!(matches!(e, Error::Limit(3)), "{e}");
    let p = reconstruct(&mut twice(), Target::Invariant(1), 4).unwrap();
    assert_eq!(p.states, vec![vec![0], vec![1]]);
    assert_eq!(p.slots, vec![0]);
}

#[test]
fn settle_mixed_goals_keeps_scanning_goal_path_until_level_done() {
    // level 0 is [0, 4, 9] expanded one state per batch; 0 and 4 emit 4 successors
    // (> limit 3) before 9 is expanded and deadlocks on the same level
    let inv = |c: u32| c == 1;
    let alone_dead = reconstruct_goals(
        &mut counter(&[0, 4, 9], 9, 100, 1),
        &[Goal::Deadlock],
        Keep::Settle(3),
    )
    .unwrap()
    .pop()
    .unwrap()
    .unwrap();
    assert_eq!(
        alone_dead.path.as_ref().map(|p| &p.states),
        Some(&vec![vec![9]])
    );

    let mixed = reconstruct_goals(
        &mut counter(&[0, 4, 9], 9, 100, 1),
        &[
            Goal::Invariant {
                kept: Some(&inv),
                pruned: None,
            },
            Goal::Deadlock,
        ],
        Keep::Settle(3),
    )
    .unwrap();
    assert!(matches!(mixed[0], Err(Missed::Unreached(_))));
    let dead = mixed[1].as_ref().unwrap();
    assert_eq!(dead.path.as_ref().map(|p| &p.states), Some(&vec![vec![9]]));

    // when the invariant also fails later on the same over-limit level, Deadlock still
    // keeps its path while Invariant drops its path just as when run alone
    let alone_inv = reconstruct_goals(
        &mut counter(&[0, 4, 9], 9, 6, 1),
        &[Goal::Invariant {
            kept: Some(&inv),
            pruned: None,
        }],
        Keep::Settle(3),
    )
    .unwrap()
    .pop()
    .unwrap()
    .unwrap();
    assert!(alone_inv.path.is_none());

    let both = reconstruct_goals(
        &mut counter(&[0, 4, 9], 9, 6, 1),
        &[
            Goal::Invariant {
                kept: Some(&inv),
                pruned: None,
            },
            Goal::Deadlock,
        ],
        Keep::Settle(3),
    )
    .unwrap();
    assert!(both[0].as_ref().unwrap().path.is_none());
    assert_eq!(
        both[1].as_ref().unwrap().path.as_ref().map(|p| &p.states),
        Some(&vec![vec![9]])
    );
}

#[test]
fn expand_unseen_keeps_trace_limit_independent_of_batch_size() {
    // 0 -> {1, 2, 3, 4}, each of {1..=4} -> {10, 11}, state 11 fails invariant 1;
    // level 2 receives 8 non-earlier-level emissions across its 4 parents (> limit 7),
    // so both a non-skipping GPU expander and an expand_unseen host expander must hit
    // Error::Limit(7) regardless of batch size (1 vs 4)
    struct FanIn {
        run: usize,
        skip_seen: bool,
    }

    impl Expand for FanIn {
        type Error = String;

        fn check_deadlock(&self) -> bool {
            false
        }

        fn words(&self) -> usize {
            1
        }

        fn max_run(&self) -> usize {
            self.run
        }

        fn init(&mut self) -> Result<States, String> {
            Ok(States {
                words: vec![0],
                fingerprints: vec![0],
                codes: vec![0],
            })
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }

        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            struct Nothing;
            impl Seen for Nothing {
                fn contains(&self, _: u128) -> bool {
                    false
                }
                fn in_level(&self, _: u128) -> bool {
                    false
                }
            }
            self.expand_unseen(states, &Nothing)
        }

        fn expand_unseen(
            &mut self,
            states: &[u64],
            seen: &(dyn Seen + Sync),
        ) -> Result<Expansion, String> {
            let mut e = Expansion::default();
            for (i, &s) in states.iter().enumerate() {
                e.finish_parent(i, false, None);
                let kids: &[u64] = match s {
                    0 => &[1, 2, 3, 4],
                    1..=4 => &[10, 11],
                    _ => &[],
                };
                for &k in kids {
                    if self.skip_seen && seen.contains(u128::from(k)) {
                        continue;
                    }
                    let code = if self.skip_seen && seen.in_level(u128::from(k)) {
                        0
                    } else {
                        u32::from(k == 11)
                    };
                    e.push_kept(i as u32, 0, &[k], u128::from(k), code);
                }
            }
            Ok(e)
        }
    }

    for skip_seen in [false, true] {
        for run in [1, 4] {
            let err =
                reconstruct(&mut FanIn { run, skip_seen }, Target::Invariant(1), 7).unwrap_err();
            assert!(
                matches!(err, Error::Limit(7)),
                "skip_seen={skip_seen}, run={run}: {err:?}"
            );
            let path = reconstruct(&mut FanIn { run, skip_seen }, Target::Invariant(1), 8)
                .unwrap_or_else(|e| panic!("skip_seen={skip_seen}, run={run}: {e}"));
            assert_eq!(path.states, vec![vec![0], vec![1], vec![11]]);
        }
    }
}

#[test]
fn keys_stay_narrow_for_64bit_and_promote_for_wide() {
    let mut a = Keys::default();
    let mut b = Keys::default();
    assert!(a.insert(1));
    assert!(!a.insert(1));
    assert!(b.insert(u128::from(u64::MAX)));
    a.absorb(&mut b);
    assert!(matches!(a, Keys::Narrow(_)));
    assert!(a.contains(&1));
    assert!(a.contains(&u128::from(u64::MAX)));

    let wide = (1u128 << 64) | 7;
    assert!(!a.contains(&wide));
    assert!(a.insert(wide));
    assert!(matches!(a, Keys::Wide(_)));
    assert!(a.contains(&1));
    assert!(a.contains(&u128::from(u64::MAX)));
    assert!(a.contains(&wide));
}

#[test]
fn stops_at_the_limit_and_when_nothing_fails() {
    let e = reconstruct(&mut counter(&[0], 50, 40, 8), Target::Invariant(1), 10).unwrap_err();
    assert_eq!(
        e.to_string(),
        "the trace search passed --trace-limit (10 states)"
    );
    let e = reconstruct(&mut counter(&[0], 5, 100, 8), Target::Invariant(1), 100).unwrap_err();
    assert!(matches!(e, Error::Unreached(6)), "{e}");
}

/// One parent emits both a failing pruned successor and a failing kept successor in the
/// configured order, either across distinct slots or interleaved inside one slot
struct SameParentOrder {
    pruned_first: bool,
    same_slot: bool,
}

impl Expand for SameParentOrder {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(States {
            words: vec![0],
            fingerprints: vec![0],
            codes: vec![0],
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
        let mut e = Expansion::default();
        let (pruned_slot, kept_slot) = if self.same_slot {
            (0, 0)
        } else if self.pruned_first {
            (0, 1)
        } else {
            (1, 0)
        };
        let after_kids = if self.pruned_first { 0 } else { 1 };
        for (i, &x) in states.iter().enumerate() {
            e.finish_parent(i, false, None);
            if x != 0 {
                continue;
            }
            e.push_kept(i as u32, kept_slot, &[2], 2, 1);
            e.push_pruned(PrunedKid {
                parent: i as u32,
                slot: pruned_slot,
                code: 1,
                after_kids,
                it: vec![1],
            });
        }
        Ok(e)
    }

    fn max_run(&self) -> usize {
        4
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

/// Init's state 0 emits, in order, an optional pruned successor failing with code 7, the
/// kept successor 1 failing with code 2, and the kept successor 2 failing with code 1;
/// Init holds a kept state failing with `init_code` and pruned states failing with
/// `init_pruned`
struct MixedCodes {
    pruned_first: bool,
    init_code: u32,
    init_pruned: Vec<u32>,
}

impl Expand for MixedCodes {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(States {
            words: vec![0],
            fingerprints: vec![0],
            codes: vec![self.init_code],
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
        let mut e = Expansion::default();
        for (i, &x) in states.iter().enumerate() {
            e.finish_parent(i, false, None);
            if x != 0 {
                continue;
            }
            if self.pruned_first {
                e.push_pruned(PrunedKid {
                    parent: i as u32,
                    slot: 0,
                    code: 7,
                    after_kids: 0,
                    it: vec![3],
                });
            }
            for (t, code) in [(1, 2), (2, 1)] {
                e.push_kept(i as u32, t as u32, &[t], t.into(), code);
            }
        }
        Ok(e)
    }

    fn max_run(&self) -> usize {
        4
    }

    fn init_pruned(&self) -> &[u32] {
        &self.init_pruned
    }
}

#[test]
fn first_invariant_follows_emission_order_across_codes() {
    let any = |c: u32| c != 0;
    let mut kept = MixedCodes {
        pruned_first: false,
        init_code: 0,
        init_pruned: Vec::new(),
    };
    // the lowest code is the later successor's, which a search for it still reaches
    let low = reconstruct(&mut kept, Target::Invariant(1), 100).unwrap();
    assert_eq!(low.states, vec![vec![0], vec![2]]);
    let f = reconstruct_first_invariant(&mut kept, &any, 100).unwrap();
    assert_eq!(
        (f.code, f.path.states, f.path.slots, f.path.end),
        (2, vec![vec![0], vec![1]], vec![1], End::Last)
    );

    let mut pruned = MixedCodes {
        pruned_first: true,
        init_code: 0,
        init_pruned: Vec::new(),
    };
    let f = reconstruct_first_invariant(&mut pruned, &any, 100).unwrap();
    assert_eq!(
        (f.code, f.path.states, f.path.end),
        (
            7,
            vec![vec![0]],
            End::Pruned(PrunedEnd::Successor {
                slot: 0,
                it: vec![3],
            })
        )
    );
    // a pruned code the caller does not count as an invariant's is passed over
    let f = reconstruct_first_invariant(&mut pruned, &|c| c != 7, 100).unwrap();
    assert_eq!((f.code, f.path.states), (2, vec![vec![0], vec![1]]));

    // without `init_at`, Init's kept states come before its pruned ones
    let mut init = MixedCodes {
        pruned_first: false,
        init_code: 1,
        init_pruned: vec![0, 2],
    };
    let f = reconstruct_first_invariant(&mut init, &any, 100).unwrap();
    assert_eq!((f.code, f.path.states), (1, vec![vec![0]]));
    init.init_pruned = vec![1];
    let f = reconstruct_first_invariant(&mut init, &any, 100).unwrap();
    assert_eq!((f.code, f.path.states), (1, vec![vec![0]]));
    init.init_code = 0;
    init.init_pruned = vec![0, 2, 1];
    let f = reconstruct_first_invariant(&mut init, &any, 100).unwrap();
    assert_eq!((f.code, f.path.end), (2, End::Pruned(PrunedEnd::Init(1))));
}

#[test]
fn pruned_first_and_kept_first_in_same_parent_follow_emission_order() {
    for same_slot in [false, true] {
        let mut pruned_first = SameParentOrder {
            pruned_first: true,
            same_slot,
        };
        let p = reconstruct(&mut pruned_first, Target::Invariant(1), 100).unwrap();
        assert_eq!(
            (p.states, p.end),
            (
                vec![vec![0]],
                End::Pruned(PrunedEnd::Successor {
                    slot: 0,
                    it: vec![1],
                })
            ),
            "same_slot={same_slot}"
        );
        let q = label(&mut pruned_first, vec![vec![0]], Target::Invariant(1)).unwrap();
        assert_eq!(
            (q.states, q.end),
            (
                vec![vec![0]],
                End::Pruned(PrunedEnd::Successor {
                    slot: 0,
                    it: vec![1],
                })
            ),
            "label pruned_first same_slot={same_slot}"
        );

        let mut kept_first = SameParentOrder {
            pruned_first: false,
            same_slot,
        };
        let p = reconstruct(&mut kept_first, Target::Invariant(1), 100).unwrap();
        assert_eq!(
            (p.states, p.slots, p.end),
            (vec![vec![0], vec![2]], vec![0], End::Last),
            "same_slot={same_slot}"
        );
        let q = label(&mut kept_first, vec![vec![0]], Target::Invariant(1)).unwrap();
        assert_eq!(
            (q.states, q.slots, q.end),
            (vec![vec![0], vec![2]], vec![0], End::Last),
            "label kept_first same_slot={same_slot}"
        );
    }
}

fn one(code: u32) -> impl Fn(u32) -> bool {
    move |c| c == code
}

#[test]
fn one_search_reaches_each_goal_as_its_own_search_does() {
    let want = one(1);
    let goals = [
        Goal::Deadlock,
        Goal::Invariant {
            kept: Some(&want),
            pruned: Some(&want),
        },
        Goal::Overflow,
    ];
    let found = reconstruct_goals(&mut counter(&[0], 9, 3, 2), &goals, Keep::Paths(100)).unwrap();
    let dead = reconstruct(&mut counter(&[0], 9, 3, 2), Target::Deadlock, 100).unwrap();
    let inv = reconstruct(&mut counter(&[0], 9, 3, 2), Target::Invariant(1), 100).unwrap();
    let [dead_r, inv_r, over_r] = <[_; 3]>::try_from(found).unwrap();
    let (dead_r, inv_r) = (dead_r.unwrap(), inv_r.unwrap());
    assert_eq!(dead_r.path.as_ref(), Some(&dead));
    assert_eq!(dead.states.last(), Some(&vec![9]));
    // 0 -> 1 -> 3 and 0 -> 2 -> 3 both reach x = 3 at depth 2; 1 comes first
    assert_eq!(inv_r.path.as_ref(), Some(&inv));
    assert_eq!(
        (inv.states, inv.slots),
        (vec![vec![0], vec![1], vec![3]], vec![0, 1])
    );
    assert_eq!((inv_r.code, inv_r.end), (Some(1), End::Last));
    assert_eq!(
        inv_r.last,
        Some(Last {
            state: vec![3],
            depth: 2,
            place: 0
        })
    );
    // nothing overflows, which leaves the others their paths
    assert_eq!(over_r, Err(Missed::Unreached(10)));
}

#[test]
fn settles_a_goal_past_the_limit_without_its_path() {
    struct TrackDrop {
        inner: Counter,
        dropped: usize,
    }
    impl Expand for TrackDrop {
        type Error = String;
        fn check_deadlock(&self) -> bool {
            self.inner.check_deadlock()
        }
        fn words(&self) -> usize {
            self.inner.words()
        }
        fn init(&mut self) -> Result<States, String> {
            self.inner.init()
        }
        fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
            self.inner.expand(states)
        }
        fn max_run(&self) -> usize {
            self.inner.max_run()
        }
        fn init_pruned(&self) -> &[u32] {
            self.inner.init_pruned()
        }
        fn drop_paths(&mut self) {
            self.dropped += 1;
        }
    }
    let want = one(1);
    let goal = [Goal::Invariant {
        kept: Some(&want),
        pruned: Some(&want),
    }];
    let run = |keep| {
        let mut x = TrackDrop {
            inner: counter(&[0], 30, 7, 2),
            dropped: 0,
        };
        let res = reconstruct_goals(&mut x, &goal, keep)
            .unwrap()
            .pop()
            .unwrap();
        (res, x.dropped)
    };
    let (whole, dropped) = run(Keep::Paths(1000));
    let whole = whole.unwrap();
    assert_eq!(dropped, 0);
    let last = Some(Last {
        state: vec![7],
        depth: 4,
        place: 0,
    });
    assert_eq!((whole.code, &whole.last), (Some(1), &last));
    assert_eq!(whole.path.as_ref().map(Path::len), Some(5));
    // under the same limit Settle keeps the path and never drops history
    assert_eq!(run(Keep::Settle(1000)), (Ok(whole.clone()), 0));
    // past a limit Paths misses the goal, while Settle and Frontier drop paths and reach it
    assert_eq!(run(Keep::Paths(4)), (Err(Missed::Limit(4)), 0));
    for keep in [Keep::Settle(4), Keep::Frontier] {
        let (r, dropped) = run(keep);
        let r = r.unwrap();
        assert_eq!(dropped, 1, "{keep:?}");
        assert_eq!(
            (r.code, r.last, r.path),
            (Some(1), last.clone(), None),
            "{keep:?}"
        );
    }
}

#[test]
fn kept_and_pruned_goals_admit_only_their_own_states() {
    // 3 is pruned wherever it is built, and fails
    let pruned_three = || Counter {
        prune: Some((3, None)),
        ..counter(&[0], 9, 3, 2)
    };
    let want = one(1);
    let kept_only = [Goal::Invariant {
        kept: Some(&want),
        pruned: None,
    }];
    let r = reconstruct_goals(&mut pruned_three(), &kept_only, Keep::Paths(100)).unwrap();
    assert!(matches!(r[0], Err(Missed::Unreached(_))), "{r:?}");
    let pruned_only = [Goal::Invariant {
        kept: None,
        pruned: Some(&want),
    }];
    let r = reconstruct_goals(&mut pruned_three(), &pruned_only, Keep::Paths(100))
        .unwrap()
        .pop()
        .unwrap()
        .unwrap();
    let at = PrunedEnd::Successor {
        slot: 1,
        it: vec![1],
    };
    assert_eq!((r.end, r.code), (End::Pruned(at), Some(1)));
    assert_eq!(r.last.map(|l| (l.state, l.depth)), Some((vec![1], 1)));
}

/// Two initial states whose keys share their low 64 bits, each with one successor, 3 from
/// 1 and 4 from 2, where 4 fails
struct WideKeys {
    /// The batch hands back successors out of their parents' order
    shuffled: bool,
}

impl Expand for WideKeys {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        false
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(States {
            words: vec![1, 2],
            fingerprints: vec![(1 << 64) | 7, (2 << 64) | 7],
            codes: vec![0, 0],
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
        let mut e = Expansion::default();
        for (i, &x) in states.iter().enumerate() {
            e.finish_parent(i, false, None);
            if x > 2 {
                continue;
            }
            let parent = if self.shuffled {
                states.len() - 1 - i
            } else {
                i
            };
            let key = (u128::from(x + 2) << 64) | 7;
            e.push_kept(parent as u32, 0, &[x + 2], key, u32::from(x == 2));
        }
        Ok(e)
    }

    fn max_run(&self) -> usize {
        8
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

#[test]
fn keeps_every_bit_of_a_wide_key() {
    let p = reconstruct(&mut WideKeys { shuffled: false }, Target::Invariant(1), 100).unwrap();
    assert_eq!(p.states, vec![vec![2], vec![4]]);
}

#[test]
fn refuses_successors_out_of_their_parents_order() {
    let e = reconstruct(&mut WideKeys { shuffled: true }, Target::Invariant(1), 100);
    assert!(matches!(e, Err(Error::Evidence(_))), "{e:?}");
}

/// One initial state failing invariants 1 and 2, of which `codes` holds the first
struct EveryInitFailure;

impl Expand for EveryInitFailure {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        false
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        Ok(States {
            words: vec![5],
            fingerprints: vec![5],
            codes: vec![1],
        })
    }

    fn init_failures(&self, i: usize) -> Option<&[u32]> {
        (i == 0).then_some(&[1, 2])
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, String> {
        let mut e = Expansion::default();
        e.finish_parent(states.len() - 1, false, None);
        Ok(e)
    }

    fn max_run(&self) -> usize {
        1
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

#[test]
fn an_initial_state_reaches_every_invariant_it_fails() {
    let p = reconstruct(&mut EveryInitFailure, Target::Invariant(2), 100).unwrap();
    assert_eq!((p.states, p.end), (vec![vec![5]], End::Last));
    let e = reconstruct(&mut EveryInitFailure, Target::Invariant(3), 100);
    assert!(matches!(e, Err(Error::Unreached(1))), "{e:?}");
}
