//! Verdicts and lassos the liveness pass draws from the recorded graph.

use std::collections::BTreeSet;

use warpspec_lir::meta::{
    Check, CheckCoverage, Fair, InitItem, LiveMeta, MissingChecks, ModelMeta, Node, PrunedChecks,
};

use super::super::base_meta;
use super::MockLiveModel;
use crate::distinct_init;
use crate::error::LiveError;
use crate::live::{RunParams, Verdict, run as run_live};

#[test]
fn liveness_fixpoint_weak_vs_strong_fairness_and_lasso_validation() {
    // 2-state toggle 0 <-> 1, plus target state 2 (reached from 0 via Hit action).
    // State atom 0 = "hit" (true on state 2), state atom 1 = "enabled(Hit)" (true on state 0),
    // state atom 2 = "enabled(Toggle)" (true on states 0 and 1).
    // Step atom 0 = "taken(Hit)" (true on 0 -> 2), step atom 1 = "taken(Toggle)" (true on 0 <-> 1).
    // Tableau checks ~<>(hit) == [](~hit): single initial accepting node requiring ~atom0.
    // WF(Toggle) rules out stuttering forever at 0 or 1; only the 2-state cycle 0 <-> 1 remains.
    let make_live = |strong: bool| LiveMeta {
        state_atoms: 3,
        step_atoms: 2,
        atom_names: vec![
            "hit".into(),
            "en_hit".into(),
            "en_toggle".into(),
            "step_hit".into(),
            "step_toggle".into(),
        ],
        init: vec![],
        action: vec![("ActA".into(), 0), ("ActB".into(), 0)],
        fair: vec![
            Fair {
                strong,
                enabled: 1,
                step: 0,
            },
            Fair {
                strong: false,
                enabled: 2,
                step: 1,
            },
        ],
        checks: vec![Check {
            property: "EventuallyHit".into(),
            nodes: vec![Node {
                init: true,
                // state atom 0 must be false: (0 << 2) | 0 = 0
                lits: vec![0],
                succ: vec![0],
            }],
            accept: vec![vec![0]],
        }],
        solutions: vec![],
        tableau_atoms: vec![],
        safety_sinks: vec![],
    };
    let edges = |s: u64| match s {
        0 => vec![(1, 0b10), (2, 0b01)],
        1 => vec![(0, 0b10)],
        _ => vec![(2, 0)],
    };
    let sbits = |s: u64| match s {
        0 => 0b110, // enabled(Toggle) | enabled(Hit)
        1 => 0b100, // enabled(Toggle)
        _ => 0b001, // hit
    };

    let meta = base_meta(vec![0], vec![]);
    let (init_d, kept_id) = distinct_init(&meta);

    // Weak fairness: 0 <-> 1 disables Hit at state 1, so it is a valid WF counterexample lasso!
    let live_wf = make_live(false);
    let mut dev = MockLiveModel::new(live_wf.clone(), &init_d, edges, sbits);
    let out = run_live(
        &mut dev,
        &meta,
        &live_wf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id: kept_id.clone(),
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    match out.verdict {
        Verdict::Temporal {
            property,
            check,
            lasso,
            walk,
        } => {
            assert_eq!(property, "EventuallyHit");
            assert_eq!(check, 0);
            assert_eq!(lasso.cycle_steps(), 2);
            // the walk starts at the initial state and closes a cycle through two states
            let states: Vec<_> = walk.nodes.iter().map(|(s, _)| s[0]).collect();
            let cycle: BTreeSet<_> = states[walk.close..].iter().copied().collect();
            assert_eq!((states[0], cycle), (0, BTreeSet::from([0, 1])));
            assert_eq!(walk.witnesses.len(), live_wf.checks[0].accept.len());
            for (&at, set) in walk.witnesses.iter().zip(&live_wf.checks[0].accept) {
                assert!(at >= walk.close && set.contains(&walk.nodes[at].1));
            }
        }
        other => panic!("expected Temporal violation under WF, got {other:?}"),
    }

    // Strong fairness: Hit is infinitely often enabled on 0 <-> 1, so SF prunes state 0 and Holds!
    let live_sf = make_live(true);
    let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
    let out = run_live(
        &mut dev,
        &meta,
        &live_sf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id: kept_id.clone(),
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    assert_eq!(out.verdict, Verdict::Holds);

    // a model without a check TLC makes never reaches the recording
    for unchecked in [
        ModelMeta {
            checks: CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded)),
            ..meta.clone()
        },
        ModelMeta {
            checks: CheckCoverage::Incomplete(MissingChecks::Pruned),
            ..meta.clone()
        },
    ] {
        let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
        let err = run_live(
            &mut dev,
            &unchecked,
            &live_sf,
            RunParams {
                cap_states: 3,
                cap_edges: 4,
                n_init: 1,
                kept_id: kept_id.clone(),
                deadlock: true,
                setup_s: 0.0,
            },
        )
        .expect_err("the liveness pass refuses it");
        assert!(matches!(err, LiveError::Load(_)), "{err:?}");
    }

    // ERR_TABLE_FULL in recording returns LiveError::TableFull
    let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
    dev.inject_table_full = true;
    let err = run_live(
        &mut dev,
        &meta,
        &live_sf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id: kept_id.clone(),
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap_err();
    assert!(matches!(err, LiveError::TableFull { slots: 1024 }));

    // Unordered depth-1 action failures return Verdict::Unordered
    let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
    dev.inject_unordered_depth1 = true;
    let out = run_live(
        &mut dev,
        &meta,
        &live_sf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id,
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    assert!(matches!(out.verdict, Verdict::Unordered(_)));
}

#[test]
fn liveness_initial_property_violation_respects_init_order() {
    let live = LiveMeta {
        state_atoms: 1,
        step_atoms: 0,
        atom_names: vec!["InitOk".into()],
        init: vec![("InitProp".into(), 0)],
        action: vec![],
        fair: vec![],
        checks: vec![],
        solutions: vec![],
        tableau_atoms: vec![],
        safety_sinks: vec![],
    };
    let meta = base_meta(vec![0, 1], vec!["Inv"]);
    let (init_d, kept_id) = distinct_init(&meta);
    let mut dev = MockLiveModel::new(
        live.clone(),
        &init_d,
        |s| vec![(s, 0)],
        |s| {
            if s == 0 { 0 } else { 1 } // state 0 violates InitProp (bit 0 == 0)
        },
    );
    let out = run_live(
        &mut dev,
        &meta,
        &live,
        RunParams {
            cap_states: 2,
            cap_edges: 2,
            n_init: 2,
            kept_id,
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    assert_eq!(
        out.verdict,
        Verdict::InitialViolated {
            property: "InitProp".into(),
            at: InitItem::Kept(0),
        }
    );
    assert_eq!(
        (out.totals.gen_all, out.totals.distinct, out.totals.depth),
        (1, 1, 1)
    );
}

#[test]
fn liveness_long_multi_level_stem_validates_in_log_time() {
    // 200-level linear stem 0 -> 1 -> ... -> 199 -> 200 <-> 201, with WF(Advance) forcing
    // the stem all the way to state 200 so `Sub::of` binary-searches across 200 levels.
    let live = LiveMeta {
        state_atoms: 2,
        step_atoms: 1,
        atom_names: vec!["never".into(), "en_adv".into(), "step_adv".into()],
        init: vec![],
        action: vec![],
        fair: vec![Fair {
            strong: false,
            enabled: 1,
            step: 0,
        }],
        checks: vec![Check {
            property: "EventuallyNever".into(),
            nodes: vec![Node {
                init: true,
                lits: vec![0],
                succ: vec![0],
            }],
            accept: vec![vec![0]],
        }],
        solutions: vec![],
        tableau_atoms: vec![],
        safety_sinks: vec![],
    };
    let meta = base_meta(vec![0], vec![]);
    let (init_d, kept_id) = distinct_init(&meta);
    let mut dev = MockLiveModel::new(
        live.clone(),
        &init_d,
        |s| {
            if s < 200 {
                vec![(s + 1, 1)]
            } else if s == 200 {
                vec![(201, 0)]
            } else {
                vec![(200, 0)]
            }
        },
        |s| if s < 200 { 0b10 } else { 0 },
    );
    let out = run_live(
        &mut dev,
        &meta,
        &live,
        RunParams {
            cap_states: 202,
            cap_edges: 202,
            n_init: 1,
            kept_id,
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    match out.verdict {
        Verdict::Temporal {
            property, lasso, ..
        } => {
            assert_eq!(property, "EventuallyNever");
            assert_eq!(lasso.stem_steps(), 200);
            assert!(lasso.cycle_steps() >= 1);
        }
        other => panic!("expected Temporal violation, got {other:?}"),
    }
}
