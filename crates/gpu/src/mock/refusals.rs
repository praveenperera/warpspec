//! What no search starts on: a model without all of TLC's checks, evidence that is malformed,
//! and sizes no engine has.

use std::time::Instant;

use warpspec_lir::meta::{CheckCoverage, ChecksRefusal, MissingChecks, PrunedChecks};
use warpspec_store::cset;
use warpspec_store::spill::Config as SpillConfig;

use super::bfs::MockBfsModel;
use super::compact::MockDeviceCompact;
use super::spill::MockSpill;
use super::{PLAIN, base_meta};
use crate::bfs::{PlainConfig, run_plain};
use crate::compact::{DeviceCompactConfig, run_device_compact, run_host_compact};
use crate::error::SearchError;
use crate::spill::{SpillAdapter, run_spill};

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
fn plain_bfs_view_refuses_lowered_liveness() {
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: false,
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![0], vec![]);
    meta.view = true;
    meta.liveness = Some(warpspec_lir::meta::Liveness::Lowered(
        warpspec_lir::meta::LiveMeta {
            state_atoms: 0,
            step_atoms: 0,
            atom_names: Vec::new(),
            fair: Vec::new(),
            init: Vec::new(),
            action: Vec::new(),
            checks: Vec::new(),
            solutions: Vec::new(),
            tableau_atoms: Vec::new(),
            safety_sinks: Vec::new(),
        },
    ));
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 16,
        frontier: 16,
        max_frontier: 16,
        batch: 1,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    let err = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap_err();
    match err {
        SearchError::Checks(refusal) => {
            assert_eq!(refusal, warpspec_lir::meta::ChecksRefusal::ViewLiveness)
        }
        other => panic!("expected ViewLiveness refusal, got {other:?}"),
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
            crate::checks_pruned(&meta),
            Err(SearchError::Checks(ChecksRefusal::Init(InitError::Code {
                item: InitItem::Pruned(1),
                ..
            })))
        ));
    }
}

#[test]
fn a_model_that_left_out_a_check_is_refused_before_a_verdict_search() {
    let mut meta = base_meta(vec![1], vec!["Safe"]);
    assert!(crate::checks_pruned(&meta).is_ok());
    meta.checks = CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
    match crate::checks_pruned(&meta) {
        Err(SearchError::Checks(ChecksRefusal::DroppedChecks)) => {}
        other => panic!("expected a refusal to load, got {other:?}"),
    }
}

/// Each search the backends share refuses a probe's model that left out a check, before
/// its device runs anything
#[test]
fn every_shared_search_refuses_a_model_that_left_out_a_check() {
    let mut meta = base_meta(vec![0], vec![]);
    meta.checks = CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: false,
        ..MockBfsModel::default()
    };
    let plain = PlainConfig {
        slots: 16,
        max_slots: 16,
        frontier: 8,
        max_frontier: 8,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        ..PLAIN
    };
    match run_plain(&dev, &meta, &plain, Instant::now()) {
        Err(SearchError::Checks(ChecksRefusal::DroppedChecks)) => {}
        other => panic!("run_plain: expected a refusal, got {:?}", other.err()),
    }
    let mut compact = MockDeviceCompact::new(|s| vec![s], |s| s + 1, |_| 0, 100, 100, 100);
    let cfg = DeviceCompactConfig {
        slots: 100,
        frontier: 100,
        cands: 100,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    match run_device_compact(&mut compact, &meta, &cfg, Instant::now()) {
        Err(SearchError::Stopped(why)) => assert_eq!(
            why,
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
        ),
        other => panic!(
            "run_device_compact: expected a refusal, got {:?}",
            other.err()
        ),
    }
    let mut adapter = SpillAdapter::new(MockSpill::new(|_| 0..1, 4));
    let err = run_host_compact(&mut adapter, &meta, 1, false)
        .err()
        .expect("run_host_compact refuses");
    assert_eq!(
        err.to_string(),
        "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
    );
    let dir = tempfile::tempdir().unwrap();
    let spill = SpillConfig {
        dir: dir.path().to_path_buf(),
        ram: 0,
    };
    let err = run_spill(&mut adapter, &meta, &spill, 1, false)
        .err()
        .expect("run_spill refuses");
    assert_eq!(
        err.to_string(),
        "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
    );
}

struct UntouchedTraceDev;

impl crate::trace::TraceDevice for UntouchedTraceDev {
    type Uploaded = ();
    type Error = SearchError;

    fn stopped_error(msg: String) -> Self::Error {
        SearchError::Stopped(msg)
    }

    fn wide_keys(&self) -> bool {
        false
    }

    fn initial_stream(&mut self) -> Result<Option<Vec<warpspec_trace::Candidate>>, Self::Error> {
        panic!("initial_stream must not run on an incomplete model")
    }

    fn emit_ordered(
        &mut self,
        _: &Self::Uploaded,
        _: &warpspec_trace::twopass::OrderedOffsets,
        _: usize,
        _: usize,
    ) -> Result<Vec<warpspec_trace::Row>, Self::Error> {
        panic!("emit_ordered must not run on an incomplete model")
    }

    fn eval(&mut self, _: &[u64], _: usize) -> Result<(Vec<u64>, Vec<u32>), Self::Error> {
        panic!("eval must not run on an incomplete model")
    }

    fn count(
        &mut self,
        _: &[u64],
        _: usize,
    ) -> Result<(Self::Uploaded, crate::trace::TraceCounts), Self::Error> {
        panic!("count must not run on an incomplete model")
    }

    fn emit(
        &mut self,
        _: &Self::Uploaded,
        _: &warpspec_trace::twopass::Offsets,
        _: usize,
        _: usize,
    ) -> Result<warpspec_trace::twopass::Emitted, Self::Error> {
        panic!("emit must not run on an incomplete model")
    }
}

#[test]
fn shared_tracer_refuses_models_with_incomplete_checks() {
    let mut dropped = base_meta(vec![0], vec![]);
    dropped.checks = CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
    let mut skipped = base_meta(vec![0], vec![]);
    skipped.checks = CheckCoverage::Incomplete(MissingChecks::Pruned);
    for (meta, expected) in [
        (
            dropped,
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it",
        ),
        (
            skipped,
            "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec",
        ),
    ] {
        match crate::trace::Tracer::new(UntouchedTraceDev, &meta, 4) {
            Err(SearchError::Stopped(why)) => assert_eq!(why, expected),
            other => panic!("Tracer::new: expected refusal, got {:?}", other.err()),
        }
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
