//! How a plain search's counts and stop words read as one typed end.

use std::time::Instant;

use warpspec_lir::meta::Stop;

use super::super::{admit, base_meta, plain_cfg};
use super::MockBfsModel;
use crate::abi::{ERR_INVARIANT, ERR_SET_FULL};
use crate::bfs::run_plain;
use crate::error::SearchError;

/// A drained search reads as its closing totals with Init's generated states, a full buffer
/// as its capacity kind, and a failed check as the stop an ordered walk resolves
#[test]
fn a_plain_outcome_reads_as_one_typed_end() {
    use crate::bfs::PlainEnd;
    use warpspec_abi::search_counts::WorkerStop;

    let chain = |bad: u32| MockBfsModel {
        succ: |s| if s < 5 { vec![s + 1] } else { vec![s] },
        fp: |s| s + 1,
        inv: if bad == 0 {
            |_| 0
        } else {
            |s| u32::from(s == 3)
        },
        deadlock: true,
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![0, 0], vec!["Safe"]);
    // a third initial state the CONSTRAINT pruned passes every check, so no table lists it
    meta.init_generated = 3;
    let out = run_plain(&chain(0), admit(&meta), &plain_cfg(64, 64), Instant::now()).unwrap();
    assert_eq!(
        out.end(&meta).unwrap(),
        PlainEnd::Finished {
            totals: WorkerStop {
                initial: 3,
                generated: out.totals.gen_all,
                distinct: 6,
                queue: 0,
                diameter: 6,
            },
            seeded: 2,
        }
    );
    assert_eq!(out.totals.gen_all, 3 + 6);

    let out = run_plain(&chain(1), admit(&meta), &plain_cfg(64, 64), Instant::now()).unwrap();
    match out.end(&meta).unwrap() {
        PlainEnd::Failed { stop, partial } => {
            assert_eq!((stop.err, stop.inv, stop.init), (ERR_INVARIANT, 1, None));
            assert_eq!(partial.depth, out.totals.depth);
        }
        other => panic!("expected a failed check, got {other:?}"),
    }

    let out = run_plain(&chain(0), admit(&meta), &plain_cfg(2, 2), Instant::now()).unwrap();
    assert!(matches!(
        out.end(&meta).unwrap(),
        PlainEnd::Capacity {
            kind: crate::CapacityKind::TableFull,
            ..
        }
    ));
}

/// An Init that generated nothing is the empty search, never a search whose counts it
/// contradicts, and stop words no kernel writes settle nothing
#[test]
fn empty_init_and_impossible_stops_are_typed() {
    use crate::Inconsistency;
    use crate::bfs::{PlainEnd, PlainOutcome};

    let mut meta = base_meta(Vec::new(), vec!["Safe"]);
    meta.init_generated = 0;
    let outcome = |totals: crate::Totals, stop: Option<Stop>| PlainOutcome {
        totals,
        stop,
        device: "mock".into(),
        setup_s: 0.0,
        seconds: 0.0,
        gpu_s: 0.0,
        slots: 0,
        frontier: 0,
        per_level: Vec::new(),
        table_grows: Vec::new(),
        frontier_grows: Vec::new(),
        frontier_restarts: Vec::new(),
    };
    assert_eq!(
        outcome(crate::Totals::default(), None).end(&meta).unwrap(),
        PlainEnd::EmptyInit
    );
    // Init generated one state and CONSTRAINT pruned it: depth is 1 even with no kept states
    let mut pruned_meta = base_meta(Vec::new(), vec!["Safe"]);
    pruned_meta.init_generated = 1;
    let pruned_model = MockBfsModel {
        succ: |_| vec![],
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        ..MockBfsModel::default()
    };
    let pruned_out = run_plain(
        &pruned_model,
        admit(&pruned_meta),
        &plain_cfg(64, 64),
        Instant::now(),
    )
    .unwrap();
    assert_eq!(pruned_out.totals.depth, 0);
    assert_eq!(
        pruned_out.end(&pruned_meta).unwrap(),
        PlainEnd::Finished {
            totals: warpspec_abi::search_counts::WorkerStop {
                initial: 1,
                generated: 1,
                distinct: 0,
                queue: 0,
                diameter: 1,
            },
            seeded: 0,
        }
    );
    let counted = crate::Totals {
        distinct: 1,
        gen_all: 1,
        ..crate::Totals::default()
    };
    assert!(matches!(
        outcome(counted, None).end(&meta),
        Err(SearchError::Inconsistent(Inconsistency::EmptyInitCounted {
            generated: 1,
            distinct: 1
        }))
    ));
    assert!(matches!(
        outcome(counted, Some(Stop::new(0, 0))).end(&meta),
        Err(SearchError::Inconsistent(Inconsistency::EmptyStop))
    ));
    assert!(matches!(
        outcome(counted, Some(Stop::new(1 << 40 | ERR_INVARIANT, 1))).end(&meta),
        Err(SearchError::Inconsistent(Inconsistency::UnknownBits(bits))) if bits == 1 << 40
    ));
    // a buffer that filled settles the level before the check failure it recorded
    assert!(matches!(
        outcome(counted, Some(Stop::new(ERR_SET_FULL | ERR_INVARIANT, 1))).end(&meta),
        Ok(PlainEnd::Capacity {
            kind: crate::CapacityKind::CompactSetFull,
            ..
        })
    ));
    meta.init_generated = 1;
    meta.init = Vec::new();
    meta.init_at = vec![3];
    assert!(matches!(
        outcome(counted, None).end(&meta),
        Err(SearchError::Init(_))
    ));
}
