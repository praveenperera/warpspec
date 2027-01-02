//! The random-walk driver.

use eyre::Result;

use super::{admit, base_meta};
use crate::abi::{ERR_INVARIANT, WALK_DONE, WALK_FAILED};
use crate::error::SearchError;
use crate::sim::{SimDevice, SimOptions, StepResult, Walk, run as run_sim};

struct MockSim {
    fail_id: Option<u64>,
}

struct MockSimState {
    walks: Vec<Walk>,
    low: Option<u64>,
}

impl SimDevice for MockSim {
    type RunState = MockSimState;
    type Error = SearchError;

    fn device_name(&self) -> String {
        "mock-sim".into()
    }

    fn max_chunk(&self) -> u64 {
        1 << 20
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn alloc_run(&self, _chunk: u64, _max_per_sync: u32) -> Result<MockSimState, SearchError> {
        Ok(MockSimState {
            walks: Vec::new(),
            low: None,
        })
    }

    fn start_chunk(
        &self,
        state: &mut MockSimState,
        _seed: u64,
        base: u64,
        n: u64,
        depth: u64,
        _seg: u32,
        _deadlock: bool,
    ) -> Result<(), SearchError> {
        state.walks.clear();
        state.low = None;
        for i in 0..n {
            let id = base + i;
            if self.fail_id == Some(id) {
                state.low = Some(state.low.map_or(i, |l| l.min(i)));
                state.walks.push(Walk {
                    rng: id,
                    retries: id,
                    generated: 5,
                    steps: 3,
                    status: WALK_FAILED,
                    err: ERR_INVARIANT as u32,
                    code: 2,
                });
            } else {
                state.walks.push(Walk {
                    rng: id,
                    retries: id,
                    generated: depth,
                    steps: depth,
                    status: WALK_DONE,
                    err: 0,
                    code: 0,
                });
            }
        }
        Ok(())
    }

    fn step_chunk(
        &self,
        _state: &mut MockSimState,
        _n: u64,
        _depth: u64,
        _seg: u32,
        _deadlock: bool,
        _count: u32,
    ) -> Result<StepResult, SearchError> {
        Ok(StepResult {
            alive: 0,
            timing_s: 0.001,
            gpu_s: 0.001,
        })
    }

    fn finish_chunk(
        &self,
        state: &MockSimState,
        base: u64,
        n: u64,
        totals: &mut crate::sim::Totals,
    ) -> Result<Option<crate::sim::Failed>, SearchError> {
        crate::sim::reduce_chunk_rows(
            base,
            n,
            state.low,
            |i| state.walks[i],
            totals,
            SearchError::Stopped,
        )
    }
}

#[test]
fn simulation_counts_behaviors_below_lowest_failure_across_chunks() {
    let sim = MockSim { fail_id: Some(13) };
    let out = run_sim(
        &sim,
        admit(&base_meta(vec![0], vec![])),
        &SimOptions {
            first: 0,
            traces: 50,
            depth: 10,
            seed: 7,
            deadlock: true,
            chunk: 5,
        },
        0.0,
    )
    .unwrap();
    let f = out.failed.expect("behavior 13 fails");
    assert_eq!((f.id, f.steps, f.err, f.code), (13, 3, ERR_INVARIANT, 2));
    assert_eq!(out.totals.completed, 13);
    assert_eq!(out.totals.steps, 130);
    assert_eq!(out.totals.generated, 135);
    assert_eq!(out.chunks, 3);
}

fn sim_options(first: u64, traces: u64) -> SimOptions {
    SimOptions {
        first,
        traces,
        depth: 10,
        seed: 7,
        deadlock: true,
        chunk: 4,
    }
}

/// A run from a selected behavior keeps that behavior's number and counts nothing before it
#[test]
fn a_selected_behavior_walks_alone_under_its_number() {
    let sim = MockSim { fail_id: Some(9) };
    let one = |id| {
        run_sim(
            &sim,
            admit(&base_meta(vec![0], vec![])),
            &sim_options(id, 1),
            0.0,
        )
        .unwrap()
    };
    let failing = one(9);
    assert_eq!(failing.failed.map(|f| f.id), Some(9));
    assert_eq!(failing.totals.completed, 0);
    let passing = one(8);
    assert_eq!(passing.failed, None);
    assert_eq!((passing.totals.completed, passing.totals.steps), (1, 10));
    let past = run_sim(
        &sim,
        admit(&base_meta(vec![0], vec![])),
        &sim_options(u64::MAX, 2),
        0.0,
    );
    assert!(matches!(past, Err(SearchError::Stopped(m)) if m.contains("passes a u64")));
}

/// Records that disagree with the reported lowest failure, or whose counts no longer fit,
/// stop the run rather than give totals
#[test]
fn damaged_walk_records_stop_the_run() {
    let done = Walk {
        steps: 2,
        generated: 3,
        status: WALK_DONE,
        ..Walk::default()
    };
    let failed = Walk {
        status: WALK_FAILED,
        err: ERR_INVARIANT as u32,
        code: 1,
        ..done
    };
    let reduce = |rows: &[Walk], low| {
        let mut totals = crate::sim::Totals::default();
        crate::sim::reduce_chunk_rows(
            0,
            rows.len() as u64,
            low,
            |i| rows[i],
            &mut totals,
            SearchError::Stopped,
        )
        .map(|f| (f.map(|f| f.id), totals.generated))
    };
    assert_eq!(reduce(&[done, failed], Some(1)).unwrap(), (Some(1), 6));
    let huge = Walk {
        generated: u64::MAX,
        ..done
    };
    for (rows, low) in [
        (vec![done, failed], None),
        (vec![failed, done], Some(1)),
        (vec![done, done], Some(1)),
        (vec![done, failed], Some(2)),
        (vec![Walk::default(), failed], Some(1)),
        (vec![done, huge], None),
    ] {
        let out = reduce(&rows, low);
        assert!(
            matches!(out, Err(SearchError::Stopped(_))),
            "{rows:?} {low:?}"
        );
    }
}
