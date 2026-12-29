use std::time::Duration;

use warpspec_trace::States;
use warpspec_trace::twopass::{Emitted, NO_SITE, NO_SLOT, SATURATED};

use crate::abi::{ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL, STOP_DONE, STOP_PAUSE};
use crate::bfs::{
    BfsAction, BfsControl, BfsEvent, BfsMachine, BfsStats, BfsStep, PlainConfig, PlainEnd,
};
use crate::mock::base_meta;
use crate::trace::{
    TraceAction, TraceConfig, TraceCounts, TraceEvent, TraceMachine, TraceMode, TraceOutput,
};
use crate::{CapacityKind, DeviceLimits, ManualClock, Totals};

const WEBGPU: DeviceLimits = DeviceLimits {
    max_storage_buffer_binding_size: 128 << 20,
    max_buffer_size: 256 << 20,
};

fn plain() -> PlainConfig {
    PlainConfig {
        slots: 8,
        max_slots: 32,
        frontier: 2,
        max_frontier: 8,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 64,
        max_in_flight: 1,
        progress_every: Duration::from_secs(1),
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: true,
    }
}

fn complete_batch(machine: &mut BfsMachine<'_>, control: BfsControl, stats: BfsStats) -> BfsStep {
    assert!(matches!(
        machine.advance(BfsEvent::Submitted).unwrap(),
        BfsStep::Action(BfsAction::Wait)
    ));
    assert!(matches!(
        machine.advance(BfsEvent::Waited(0.25)).unwrap(),
        BfsStep::Action(BfsAction::Control)
    ));
    assert!(matches!(
        machine.advance(BfsEvent::Control(control)).unwrap(),
        BfsStep::Action(BfsAction::Stats)
    ));
    machine.advance(BfsEvent::Stats(stats)).unwrap()
}

#[test]
fn bfs_completes_with_injected_time_and_level_sink() {
    let meta = base_meta(vec![0], vec![]);
    let clock = ManualClock::default();
    let mut timings = Vec::new();
    let mut log = |timing| timings.push(timing);
    let cfg = PlainConfig {
        levels: true,
        ..plain()
    };
    let (mut machine, first) = BfsMachine::new(&meta, cfg, WEBGPU, &clock, Some(&mut log)).unwrap();
    let BfsStep::Action(BfsAction::Initialize(buffers)) = first else {
        panic!("{first:?}")
    };
    assert_eq!((buffers.table_bytes, buffers.frontier_bytes), (64, 16));
    clock.advance(Duration::from_millis(5));
    assert!(matches!(
        machine
            .advance(BfsEvent::Initialized("mock".into()))
            .unwrap(),
        BfsStep::Action(BfsAction::Submit {
            first_level: 0,
            count: 1,
            ..
        })
    ));
    clock.advance(Duration::from_millis(15));
    let result = complete_batch(
        &mut machine,
        BfsControl {
            stopped: STOP_DONE,
            depth: 3,
            widest: 2,
            ..Default::default()
        },
        BfsStats {
            gen_all: 7,
            gen_in: 6,
            added: 4,
            ..Default::default()
        },
    );
    let BfsStep::Finished(outcome) = result else {
        panic!("{result:?}")
    };
    assert_eq!(
        outcome.totals,
        Totals {
            init: 1,
            gen_all: 8,
            gen_in: 6,
            distinct: 4,
            depth: 3,
            widest: 2
        }
    );
    assert_eq!(
        (outcome.setup_s, outcome.seconds, outcome.gpu_s),
        (0.005, 0.015, 0.25)
    );
    assert!(matches!(
        outcome.end(&meta).unwrap(),
        PlainEnd::Finished { seeded: 1, .. }
    ));
    drop(machine);
    assert_eq!(timings.len(), 1);
    assert_eq!((timings[0].depth, timings[0].ms), (3, 15.0));
}

#[test]
fn bfs_rehashes_on_pause_and_refills_from_the_failed_level() {
    let meta = base_meta(vec![0], vec![]);
    let clock = ManualClock::default();
    for (stopped, err, refill) in [(STOP_PAUSE, 0, false), (STOP_DONE, ERR_TABLE_FULL, true)] {
        let cfg = PlainConfig {
            max_frontier: 2,
            ..plain()
        };
        let (mut machine, _) = BfsMachine::new(&meta, cfg, WEBGPU, &clock, None).unwrap();
        machine
            .advance(BfsEvent::Initialized("mock".into()))
            .unwrap();
        let control = BfsControl {
            stopped,
            depth: 2,
            n: 1,
            snap_gen_all: 3,
            ..Default::default()
        };
        let step = complete_batch(
            &mut machine,
            control,
            BfsStats {
                added: 8,
                err,
                ..Default::default()
            },
        );
        assert!(matches!(
            step,
            BfsStep::Action(BfsAction::GrowTable {
                slots: 32,
                bytes: 256,
                added: 8
            })
        ));
        let step = machine
            .advance(BfsEvent::TableGrown(Some((16, 0.125))))
            .unwrap();
        let BfsStep::Action(BfsAction::Resume {
            control: resumed,
            refill: forced,
        }) = step
        else {
            panic!("{step:?}")
        };
        assert_eq!((resumed, forced), (control, refill));
        let step = machine.advance(BfsEvent::Resumed).unwrap();
        assert!(matches!(
            step,
            BfsStep::Action(BfsAction::Submit {
                first_level: 2,
                grow_at: 8,
                ..
            })
        ));
        let result = complete_batch(
            &mut machine,
            BfsControl {
                stopped: STOP_DONE,
                depth: 3,
                ..Default::default()
            },
            BfsStats {
                added: 9,
                ..Default::default()
            },
        );
        let BfsStep::Finished(outcome) = result else {
            panic!("{result:?}")
        };
        assert_eq!(outcome.totals.distinct, 9);
        assert_eq!((outcome.slots, outcome.gpu_s), (16, 0.625));
        assert_eq!(
            outcome.table_grows,
            [serde_json::json!([8, 16, 0.0, refill])]
        );
    }
}

#[test]
fn bfs_table_full_precedes_invariants_when_rehash_cannot_fit() {
    let meta = base_meta(vec![0], vec!["Inv"]);
    let clock = ManualClock::default();
    let (mut machine, _) = BfsMachine::new(&meta, plain(), WEBGPU, &clock, None).unwrap();
    machine
        .advance(BfsEvent::Initialized("mock".into()))
        .unwrap();
    let result = complete_batch(
        &mut machine,
        BfsControl {
            stopped: STOP_DONE,
            ..Default::default()
        },
        BfsStats {
            added: 8,
            err: ERR_TABLE_FULL | ERR_INVARIANT,
            inv: 1,
            ..Default::default()
        },
    );
    assert!(matches!(
        result,
        BfsStep::Action(BfsAction::GrowTable { .. })
    ));
    let result = machine.advance(BfsEvent::TableGrown(None)).unwrap();
    let BfsStep::Finished(outcome) = result else {
        panic!("{result:?}")
    };
    assert!(
        matches!(outcome.end(&meta).unwrap(), PlainEnd::Capacity { kind: CapacityKind::TableFull, partial } if partial.distinct == 8)
    );
}

#[test]
fn bfs_frontier_overflow_restarts_from_init_and_tries_smaller_allocations() {
    let meta = base_meta(vec![0], vec![]);
    let clock = ManualClock::default();
    let (mut machine, _) = BfsMachine::new(&meta, plain(), WEBGPU, &clock, None).unwrap();
    machine
        .advance(BfsEvent::Initialized("mock".into()))
        .unwrap();
    let result = complete_batch(
        &mut machine,
        BfsControl {
            stopped: STOP_DONE,
            depth: 3,
            ..Default::default()
        },
        BfsStats {
            added: 8,
            err: ERR_FRONTIER_FULL | ERR_TABLE_FULL,
            ..Default::default()
        },
    );
    assert!(
        matches!(result, BfsStep::Action(BfsAction::Restart(b)) if (b.slots, b.frontier) == (8, 8))
    );
    clock.advance(Duration::from_millis(2));
    let result = machine.advance(BfsEvent::Restarted(false)).unwrap();
    assert!(matches!(result, BfsStep::Action(BfsAction::Restart(b)) if b.frontier == 4));
    let result = machine.advance(BfsEvent::Restarted(true)).unwrap();
    assert!(matches!(
        result,
        BfsStep::Action(BfsAction::Submit { first_level: 0, .. })
    ));
    let result = complete_batch(
        &mut machine,
        BfsControl {
            stopped: STOP_DONE,
            depth: 2,
            ..Default::default()
        },
        BfsStats {
            gen_all: 3,
            added: 3,
            ..Default::default()
        },
    );
    let BfsStep::Finished(outcome) = result else {
        panic!("{result:?}")
    };
    assert_eq!(
        (
            outcome.totals.gen_all,
            outcome.totals.distinct,
            outcome.frontier
        ),
        (4, 3, 4)
    );
    assert!(outcome.stop.is_none());
    assert_eq!(outcome.frontier_restarts, [serde_json::json!([2, 4, 2.0])]);
}

#[test]
fn bfs_caps_each_storage_buffer_and_uses_the_smaller_device_limit() {
    let mut meta = base_meta(vec![0, 1, 2, 3], vec![]);
    meta.words = 4;
    let clock = ManualClock::default();
    for limits in [
        WEBGPU,
        DeviceLimits {
            max_buffer_size: 64 << 20,
            ..WEBGPU
        },
    ] {
        let cfg = PlainConfig {
            slots: u64::MAX,
            max_slots: u64::MAX,
            frontier: u64::MAX,
            max_frontier: u64::MAX,
            ..plain()
        };
        let (mut machine, result) = BfsMachine::new(&meta, cfg, limits, &clock, None).unwrap();
        let BfsStep::Action(BfsAction::Initialize(b)) = result else {
            panic!("{result:?}")
        };
        let cap = limits.storage_bytes();
        assert_eq!(
            (b.slots, b.table_bytes, b.frontier, b.frontier_bytes),
            (cap / 8, cap, cap / 32, cap)
        );
        let result = machine
            .advance(BfsEvent::Initialized("mock".into()))
            .unwrap();
        assert!(matches!(
            result,
            BfsStep::Action(BfsAction::Submit {
                grow_at: u64::MAX,
                front_at: u64::MAX,
                ..
            })
        ));
        let result = complete_batch(
            &mut machine,
            BfsControl {
                stopped: STOP_DONE,
                ..Default::default()
            },
            BfsStats {
                err: ERR_TABLE_FULL,
                ..Default::default()
            },
        );
        assert!(
            matches!(result, BfsStep::Finished(outcome) if outcome.stop.unwrap().err == ERR_TABLE_FULL)
        );
    }
}

#[test]
fn ordered_bfs_commits_the_earliest_representative_and_drains() {
    use crate::bfs::{SymCommitResult, SymExpandResult};
    let mut meta = base_meta(vec![0], vec![]);
    meta.view = true;
    let clock = ManualClock::default();
    let cfg = PlainConfig {
        max_frontier: 2,
        ..plain()
    };
    let (mut machine, first) = BfsMachine::new(&meta, cfg, WEBGPU, &clock, None).unwrap();
    assert!(
        matches!(first, BfsStep::Action(BfsAction::Initialize(b)) if b.candidate_capacity == crate::bfs::MIN_SYM_CANDS)
    );
    assert!(matches!(
        machine
            .advance(BfsEvent::Initialized("mock".into()))
            .unwrap(),
        BfsStep::Action(BfsAction::Submit {
            ordered: true,
            count: 1,
            ..
        })
    ));
    let step = complete_batch(
        &mut machine,
        BfsControl {
            n: 1,
            widest: 1,
            ..Default::default()
        },
        BfsStats {
            added: 1,
            ..Default::default()
        },
    );
    assert!(matches!(
        step,
        BfsStep::Action(BfsAction::ExpandSpan {
            current: 0,
            offset: 0,
            count: 1
        })
    ));
    let expansion = SymExpandResult {
        n_cand: 2,
        gen_all: 2,
        gen_in: 2,
        ..Default::default()
    };
    assert!(matches!(
        machine
            .advance(BfsEvent::SpanExpanded(expansion, 2))
            .unwrap(),
        BfsStep::Action(BfsAction::ReadCandidates(2))
    ));
    let step = machine
        .advance(BfsEvent::Candidates(vec![9, 9], vec![1, 0]))
        .unwrap();
    assert!(
        matches!(step, BfsStep::Action(BfsAction::Commit { next: 1, base: 0, winners }) if *winners == [1])
    );
    let commit = SymCommitResult {
        added: 1,
        ..Default::default()
    };
    assert!(matches!(
        machine.advance(BfsEvent::Committed(commit)).unwrap(),
        BfsStep::Action(BfsAction::ExpandSpan {
            current: 1,
            offset: 0,
            count: 1
        })
    ));
    let last = SymExpandResult {
        gen_all: 1,
        gen_in: 1,
        ..Default::default()
    };
    let BfsStep::Finished(out) = machine.advance(BfsEvent::SpanExpanded(last, 2)).unwrap() else {
        panic!("no unseen successor remains")
    };
    assert_eq!(out.stop, None);
    assert_eq!(
        out.totals,
        Totals {
            init: 1,
            gen_all: 4,
            gen_in: 3,
            distinct: 2,
            depth: 1,
            widest: 1
        }
    );
    assert!(machine.advance(BfsEvent::Resumed).is_err());
}

#[test]
fn exponent_tables_fit_irregular_binding_limits() {
    let meta = base_meta(vec![0], vec![]);
    let clock = ManualClock::default();
    let limits = DeviceLimits {
        max_buffer_size: 24 * 8,
        ..WEBGPU
    };
    let cfg = PlainConfig {
        log2_grows: true,
        ..plain()
    };
    let (mut machine, _) = BfsMachine::new(&meta, cfg, limits, &clock, None).unwrap();
    machine
        .advance(BfsEvent::Initialized("mock".into()))
        .unwrap();
    let step = complete_batch(
        &mut machine,
        BfsControl {
            stopped: STOP_DONE,
            ..Default::default()
        },
        BfsStats {
            added: 8,
            err: ERR_TABLE_FULL,
            ..Default::default()
        },
    );
    assert!(matches!(
        step,
        BfsStep::Action(BfsAction::GrowTable {
            slots: 16,
            bytes: 128,
            added: 8
        })
    ));
    assert!(
        machine
            .advance(BfsEvent::TableGrown(Some((12, 0.0))))
            .is_err()
    );
}

fn trace_config(limits: DeviceLimits) -> TraceConfig {
    TraceConfig {
        words: 1,
        cursor_words: 1,
        max_run: 128,
        check_deadlock: true,
        flags: base_meta(vec![0], vec![]).check_flags(),
        limits,
    }
}

fn counts(kids: Vec<u32>, pruned: Vec<u32>) -> TraceCounts {
    let n = kids.len();
    TraceCounts {
        generated: kids
            .iter()
            .zip(&pruned)
            .map(|(&k, &p)| k.saturating_add(p))
            .collect(),
        kids,
        over: vec![NO_SLOT; n],
        site: vec![NO_SITE; n],
        npruned: pruned,
    }
}

#[test]
fn trace_builds_prefix_offsets_and_reconstructs_emitted_records() {
    let clock = ManualClock::default();
    let machine = TraceMachine::new(trace_config(WEBGPU), TraceMode::Unordered, 3, &clock).unwrap();
    assert!(matches!(
        machine.action(),
        TraceAction::Count { parents: 3 }
    ));
    let machine = machine
        .advance(TraceEvent::Counted(counts(vec![2, 1, 0], vec![1, 0, 0])))
        .unwrap();
    let TraceAction::Emit {
        offsets,
        words: 1,
        cursor_words: 1,
    } = machine.action()
    else {
        panic!("{:?}", machine.action())
    };
    assert_eq!(
        (offsets.done, offsets.total_kids, offsets.total_pruned),
        (3, 3, 1)
    );
    assert_eq!(offsets.kids, [0, 2, 3]);
    assert_eq!(offsets.pruned, [0, 1, 1]);
    clock.advance(Duration::from_millis(9));
    let machine = machine
        .advance(TraceEvent::Emitted(Emitted {
            kids: States {
                words: vec![3, 4, 5],
                fingerprints: vec![3, 4, 5],
                codes: vec![0, 2, 0],
            },
            slots: vec![0, 2, 1],
            pruned_codes: vec![1],
            pruned_slots: vec![1],
            pruned_after: vec![1],
            pruned_its: vec![42],
        }))
        .unwrap();
    let result = machine.finish().unwrap();
    assert_eq!(result.elapsed, Duration::from_millis(9));
    assert_eq!(result.recovery.maximum, 3);
    assert!(result.recovery.pruned);
    let TraceOutput::Unordered(expansion) = result.output else {
        panic!("expected expansion")
    };
    assert_eq!(expansion.kids.words, [3, 4, 5]);
    assert_eq!(expansion.parents, [0, 0, 1]);
    assert_eq!(expansion.slots, [0, 2, 1]);
    assert_eq!(expansion.dead, Some(2));
    assert_eq!(expansion.pruned[0].it, [42]);
    assert_eq!(expansion.pruned[0].after_kids, 1);
}

#[test]
fn trace_clamps_prefix_and_refuses_an_oversized_binding_before_emit() {
    let clock = ManualClock::default();
    let cfg = trace_config(WEBGPU);
    let machine = TraceMachine::new(cfg, TraceMode::Unordered, 2, &clock).unwrap();
    let machine = machine
        .advance(TraceEvent::Counted(counts(vec![4_000_000; 2], vec![0; 2])))
        .unwrap();
    assert!(matches!(machine.action(), TraceAction::Emit { offsets, .. } if offsets.done == 1));
    for mode in [TraceMode::Unordered, TraceMode::Ordered] {
        let too_many = (WEBGPU.storage_bytes() / 8 + 1).try_into().unwrap();
        let machine = TraceMachine::new(cfg, mode, 1, &clock).unwrap();
        assert!(
            machine
                .advance(TraceEvent::Counted(counts(vec![too_many], vec![0])))
                .is_err()
        );
        let machine = TraceMachine::new(cfg, mode, 1, &clock).unwrap();
        assert!(
            machine
                .advance(TraceEvent::Counted(counts(vec![SATURATED], vec![0])))
                .is_err()
        );
    }
}

#[test]
fn trace_orders_counted_rows_and_skips_empty_emission() {
    let clock = ManualClock::default();
    let cfg = trace_config(WEBGPU);
    let machine = TraceMachine::new(cfg, TraceMode::Ordered, 2, &clock).unwrap();
    let machine = machine
        .advance(TraceEvent::Counted(counts(vec![1, 0], vec![0, 0])))
        .unwrap();
    let TraceAction::EmitOrdered { offsets, .. } = machine.action() else {
        panic!("{:?}", machine.action())
    };
    assert_eq!(offsets.ends(), [1, 1]);
    let row = vec![warpspec_trace::Build {
        slot: 0,
        copy: 0,
        cursor: vec![0],
        result: warpspec_trace::Candidate::Kept {
            state: vec![1],
            key: 1,
            code: 0,
        },
    }];
    let machine = machine
        .advance(TraceEvent::OrderedEmitted(vec![row, vec![]]))
        .unwrap();
    assert!(
        matches!(machine.finish().unwrap().output, TraceOutput::Ordered(rows) if rows.len() == 2 && rows[0].len() == 1)
    );
    let empty = TraceMachine::new(cfg, TraceMode::Ordered, 2, &clock)
        .unwrap()
        .advance(TraceEvent::Counted(counts(vec![0, 0], vec![0, 0])))
        .unwrap();
    assert!(matches!(empty.action(), TraceAction::Finished));
    assert!(
        matches!(empty.finish().unwrap().output, TraceOutput::Ordered(rows) if rows == [vec![], vec![]])
    );
}

#[test]
fn bfs_drains_in_flight_batches_in_submission_order() {
    let meta = base_meta(vec![0], vec![]);
    let clock = ManualClock::default();
    let cfg = PlainConfig {
        max_in_flight: 2,
        ..plain()
    };
    let (mut machine, _) = BfsMachine::new(&meta, cfg, WEBGPU, &clock, None).unwrap();
    let mut advance = |event| machine.advance(event).unwrap();
    assert!(matches!(
        advance(BfsEvent::Initialized("mock".into())),
        BfsStep::Action(BfsAction::Submit { first_level: 0, .. })
    ));
    assert!(matches!(
        advance(BfsEvent::Submitted),
        BfsStep::Action(BfsAction::Wait)
    ));
    assert!(matches!(
        advance(BfsEvent::Waited(0.25)),
        BfsStep::Action(BfsAction::Poll)
    ));
    assert!(matches!(
        advance(BfsEvent::Polled(false)),
        BfsStep::Action(BfsAction::Submit { first_level: 4, .. })
    ));
    assert!(matches!(
        advance(BfsEvent::Submitted),
        BfsStep::Action(BfsAction::Submit { first_level: 8, .. })
    ));
    assert!(matches!(
        advance(BfsEvent::Submitted),
        BfsStep::Action(BfsAction::Wait)
    ));
    assert!(matches!(
        advance(BfsEvent::Waited(0.5)),
        BfsStep::Action(BfsAction::Poll)
    ));
    assert!(matches!(
        advance(BfsEvent::Polled(true)),
        BfsStep::Action(BfsAction::Wait)
    ));
    assert!(matches!(
        advance(BfsEvent::Waited(0.75)),
        BfsStep::Action(BfsAction::Poll)
    ));
    assert!(matches!(
        advance(BfsEvent::Polled(true)),
        BfsStep::Action(BfsAction::Control)
    ));
    assert!(matches!(
        advance(BfsEvent::Control(BfsControl {
            stopped: STOP_DONE,
            ..Default::default()
        })),
        BfsStep::Action(BfsAction::Stats)
    ));
    assert!(
        matches!(advance(BfsEvent::Stats(BfsStats { added: 1, ..Default::default() })),
        BfsStep::Finished(outcome) if outcome.gpu_s == 1.5)
    );
}

#[test]
fn trace_refuses_an_incomplete_emit() {
    let clock = ManualClock::default();
    let machine = TraceMachine::new(trace_config(WEBGPU), TraceMode::Unordered, 1, &clock)
        .unwrap()
        .advance(TraceEvent::Counted(counts(vec![1], vec![0])))
        .unwrap();
    assert!(
        machine
            .advance(TraceEvent::Emitted(Emitted::default()))
            .is_err()
    );
}
