//! What no search starts on: a model without all of TLC's checks, evidence that is malformed,
//! and sizes no engine has.

use warpspec_lir::admission::{
    Admitted, Compact, KernelMode, Live, Mode, Refusal, Search, Simulate, Trace,
};
use warpspec_lir::gpu::Kind;
use warpspec_lir::meta::{
    CheckCoverage, ChecksRefusal, LiveMeta, Liveness, MissingChecks, ModelMeta, PrunedChecks,
    ViewMode,
};

use super::base_meta;
use crate::error::SearchError;

#[test]
fn an_impossible_frontier_is_a_capacity_every_engine_lacks() {
    use crate::bfs::check_frontier;
    let refused = |sizes, limit| match check_frontier("Test", sizes, limit) {
        Err(SearchError::Capacity(why)) => why,
        other => panic!("{sizes:?}: {other:?}"),
    };
    assert_eq!(
        refused((0, 8), None),
        "the Test frontier holds at least 1 state, so it cannot start at 0 and grow to 8"
    );
    assert_eq!(
        refused((4, 32), Some(16)),
        "the Test frontier holds 1 to 16 states, so it cannot start at 4 and grow to 32"
    );
    refused((8, 4), None);
    refused((0, 0), Some(16));
    for (sizes, limit) in [((1, 1), None), ((4, 16), Some(16)), ((1, u64::MAX), None)] {
        assert!(check_frontier("Test", sizes, limit).is_ok(), "{sizes:?}");
    }
}

#[test]
fn invalid_pruned_seed_is_never_an_invariant_stop() {
    use warpspec_abi::{INV_EVAL_ERROR, PRUNED_PROPERTY, PRUNED_TRUNCATED};
    use warpspec_lir::meta::{InitError, InitItem, PrunedCodes};

    let mut meta = base_meta(vec![1], vec!["Safe"]);
    meta.init_generated = 3;
    for code in [
        0,
        2,
        INV_EVAL_ERROR,
        PRUNED_PROPERTY,
        PRUNED_TRUNCATED | 1,
        PRUNED_PROPERTY | PRUNED_TRUNCATED | 1,
    ] {
        meta.checks =
            CheckCoverage::Complete(PrunedChecks::Lowered(PrunedCodes::canonical(vec![1, code])));
        assert_eq!(
            crate::init_pruned_stats(&meta),
            Err(InitError::Code {
                item: InitItem::Pruned(1),
                code
            })
        );
        assert!(matches!(
            Admitted::<Search>::check(&meta),
            Err(Refusal::Checks(ChecksRefusal::Init(InitError::Code {
                item: InitItem::Pruned(1),
                ..
            })))
        ));
    }
}

fn lowered(atom_names: Vec<String>) -> Option<Liveness> {
    Some(Liveness::Lowered(LiveMeta {
        state_atoms: 0,
        step_atoms: 0,
        atom_names,
        fair: Vec::new(),
        init: Vec::new(),
        action: Vec::new(),
        checks: Vec::new(),
        solutions: Vec::new(),
        tableau_atoms: Vec::new(),
        safety_sinks: Vec::new(),
    }))
}

/// What each mode's admission says of `meta`, in `Mode::ALL`'s order
fn refusals(meta: &ModelMeta) -> [Option<Refusal>; 5] {
    fn of<M: KernelMode>(meta: &ModelMeta) -> Option<Refusal> {
        Admitted::<M>::check(meta).err()
    }
    assert_eq!(
        Mode::ALL,
        [
            Search::MODE,
            Compact::MODE,
            Simulate::MODE,
            Trace::MODE,
            Live::MODE
        ]
    );
    [
        of::<Search>(meta),
        of::<Compact>(meta),
        of::<Simulate>(meta),
        of::<Trace>(meta),
        of::<Live>(meta),
    ]
}

fn checks(refusal: ChecksRefusal) -> Option<Refusal> {
    Some(Refusal::Checks(refusal))
}

#[test]
fn a_model_with_every_check_is_admitted_to_the_modes_it_has_tables_for() {
    let mut meta = base_meta(vec![0], vec!["Safe"]);
    assert_eq!(
        refusals(&meta),
        [None, None, None, None, checks(ChecksRefusal::NoLiveness)]
    );
    meta.liveness = lowered(Vec::new());
    assert_eq!(refusals(&meta), [const { None }; 5]);

    let empty = base_meta(vec![], vec!["Safe"]);
    assert_eq!(
        refusals(&empty),
        [
            None,
            None,
            Some(Refusal::NoInitialState),
            None,
            checks(ChecksRefusal::NoLiveness)
        ]
    );
}

#[test]
fn no_mode_launches_kernels_that_lack_a_check() {
    for (coverage, expected) in [
        (
            MissingChecks::Configured(PrunedChecks::NotNeeded),
            ChecksRefusal::DroppedChecks,
        ),
        (MissingChecks::Pruned, ChecksRefusal::SkippedPruned),
        (
            MissingChecks::ConfiguredAndPruned,
            ChecksRefusal::SkippedPruned,
        ),
    ] {
        let mut meta = base_meta(vec![0], vec!["Safe"]);
        meta.checks = CheckCoverage::Incomplete(coverage);
        assert_eq!(
            refusals(&meta),
            std::array::from_fn(|_| checks(expected.clone()))
        );
    }
}

#[test]
fn a_view_refuses_the_modes_it_breaks() {
    let mut meta = base_meta(vec![0], vec!["Safe"]);
    meta.view = true;
    assert_eq!(
        refusals(&meta),
        [
            None,
            Some(Refusal::View(ViewMode::Compact)),
            Some(Refusal::View(ViewMode::Simulate)),
            None,
            checks(ChecksRefusal::NoLiveness),
        ]
    );
    meta.liveness = lowered(Vec::new());
    assert_eq!(
        refusals(&meta),
        std::array::from_fn(|_| checks(ChecksRefusal::ViewLiveness))
    );
}

#[test]
fn integers_past_a_device_word_refuse_every_mode() {
    let mut meta = base_meta(vec![0], vec!["Safe"]);
    meta.int_bits = 256;
    for refusal in refusals(&meta) {
        let Some(Refusal::Limit(limit)) = refusal else {
            panic!("{refusal:?}");
        };
        assert!(matches!(limit.kind, Kind::WideInteger { .. }), "{limit:?}");
    }
}

#[test]
fn seed_resolution_refuses_incomplete_device_results() {
    use warpspec_lir::meta::{InitError, Stop};
    let meta = base_meta(vec![1, 2], vec!["Safe"]);
    let result = crate::resolve_init_stop(&meta, Stop::invariant(1), |_| {
        Ok::<_, InitError>((vec![10], vec![1, 0]))
    });
    assert_eq!(
        result,
        Err(InitError::Length {
            table: "fingerprints",
            expected: 2,
            actual: 1
        })
    );
}
