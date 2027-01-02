//! What a state's key decides: a state without one stops the search and is never kept, and
//! keys that are zero or agree in half their bits still name different states.

use std::time::Instant;

use warpspec_lir::meta::{InitCutoff, InitError, InitItem, ModelMeta, Stop};
use warpspec_store::cset;

use super::super::compact::MockDeviceCompact;
use super::super::{PLAIN, admit, base_meta, plain_cfg};
use super::MockBfsModel;
use crate::abi::{ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL};
use crate::bfs::{PlainConfig, run_plain};
use crate::compact::{DeviceCompactConfig, run_device_compact};
use crate::error::{CapacityKind, SearchError};
use crate::{LevelStop, Totals};

/// `meta` as the unordered loop searches it, and under a VIEW as the ordered loop does
fn both_loops(meta: &ModelMeta) -> [ModelMeta; 2] {
    let mut ordered = meta.clone();
    ordered.view = true;
    [meta.clone(), ordered]
}

/// 0 -> 1 -> 2, whose last state has no key; what its key function would give is state 0's
/// key, so a search that used it would take the state for a repeat and pass
const CHAIN: MockBfsModel = MockBfsModel {
    succ: |s| vec![(s + 1).min(2)],
    fp: |s| if s == 2 { 1 } else { s + 1 },
    keyless: Some(2),
    inv: |_| 0,
    deadlock: true,
    mem_words: 0,
};

#[test]
fn a_successor_without_a_key_stops_the_search_and_is_not_kept() {
    let meta = base_meta(vec![0], vec![]);
    for meta in both_loops(&meta) {
        let out = run_plain(&CHAIN, admit(&meta), &plain_cfg(64, 64), Instant::now()).unwrap();
        assert_eq!(out.stop, Some(Stop::new(ERR_ENCODING, 0)));
        assert_eq!((out.totals.distinct, out.totals.gen_all), (2, 3));
    }

    let mut symmetric = meta.clone();
    symmetric.symmetry = true;
    for meta in [meta, symmetric] {
        let mut dev = MockDeviceCompact::new(CHAIN.succ, CHAIN.fp, CHAIN.inv, 64, 64, 64);
        dev.keyless = CHAIN.keyless;
        let cfg = DeviceCompactConfig {
            slots: 64,
            frontier: 64,
            cands: 64,
            buckets: cset::MIN_NB,
            levels: false,
            progress: None,
        };
        let out = run_device_compact(&mut dev, admit(&meta), &cfg, Instant::now()).unwrap();
        assert_eq!(out.stop, Some(Stop::new(ERR_ENCODING, 0)));
        assert_eq!((out.totals.distinct, out.totals.gen_all), (2, 3));
    }
}

#[test]
fn an_initial_state_without_a_key_has_no_verdict() {
    // state 1 breaks Inv after the keyless state 2, so a verdict would have to pass over it
    let dev = MockBfsModel {
        inv: |s| u32::from(s == 1),
        ..CHAIN
    };
    for meta in both_loops(&base_meta(vec![0, 2, 1], vec!["Inv"])) {
        let out = run_plain(&dev, admit(&meta), &plain_cfg(64, 64), Instant::now());
        assert!(
            matches!(
                out,
                Err(SearchError::Init(InitError::Code {
                    item: InitItem::Kept(1),
                    code: warpspec_abi::INV_OVERFLOW,
                }))
            ),
            "{out:?}"
        );
    }
}

/// State 0 steps to 20 states, more than the table's first 16 slots hold
const FORK: MockBfsModel = MockBfsModel {
    succ: |s| if s == 0 { (10..30).collect() } else { vec![s] },
    fp: |s| s + 1,
    keyless: None,
    inv: |_| 0,
    deadlock: true,
    mem_words: 0,
};

const SMALL_TABLE: PlainConfig = PlainConfig {
    slots: 16,
    max_slots: 64,
    frontier: 64,
    max_frontier: 64,
    ..PLAIN
};

#[test]
fn a_refill_keeps_the_failure_the_full_attempt_found() {
    // the refilled level meets state 10 again as a repeat, which it does not check
    let broken = MockBfsModel {
        inv: |s| if s == 10 { 2 } else { 0 },
        ..FORK
    };
    let keyless = MockBfsModel {
        succ: |s| match s {
            0 => std::iter::once(2).chain(10..30).collect(),
            _ => vec![s],
        },
        keyless: Some(2),
        ..FORK
    };
    for (dev, stop) in [
        (&broken, Stop::new(ERR_INVARIANT, 2)),
        (&keyless, Stop::new(ERR_ENCODING, 0)),
    ] {
        for meta in both_loops(&base_meta(vec![0], vec!["A", "B"])) {
            let out = run_plain(dev, admit(&meta), &SMALL_TABLE, Instant::now()).unwrap();
            assert_eq!(out.stop, Some(stop));
            assert_eq!(out.totals.distinct, 21);
            assert_eq!(out.slots, 64);

            let fixed = PlainConfig {
                max_slots: 16,
                ..SMALL_TABLE
            };
            let out = run_plain(dev, admit(&meta), &fixed, Instant::now()).unwrap();
            assert_eq!(
                LevelStop::try_from(out.stop.expect("a full table stops the search")),
                Ok(LevelStop::Capacity(CapacityKind::TableFull))
            );
            assert_eq!(out.totals.distinct, 16);
        }
    }
}

#[test]
fn zero_and_half_equal_keys_name_different_states() {
    let counts = |fp: fn(u64) -> u64| {
        let dev = MockBfsModel { fp, ..FORK };
        both_loops(&base_meta(vec![0], vec![])).map(|meta| {
            let out = run_plain(&dev, admit(&meta), &SMALL_TABLE, Instant::now()).unwrap();
            assert_eq!(out.stop, None);
            let Totals {
                init,
                distinct,
                gen_all,
                ..
            } = out.totals;
            (init, distinct, gen_all)
        })
    };
    let expected = [(1, 21, 41); 2];
    assert_eq!(counts(|s| s), expected);
    assert_eq!(counts(|s| s << 32 | 7), expected);
    assert_eq!(counts(|s| 7 << 32 | s), expected);
}

#[test]
fn a_zero_key_is_a_class_of_its_own_in_init() {
    // states 0 and 1 share key 0, so only the first is checked
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| s >> 1,
        inv: |s| u32::from(s == 1 || s == 3),
        ..MockBfsModel::default()
    };
    let mut meta = base_meta(vec![0, 1, 3], vec!["Inv"]);
    meta.view = true;
    let out = run_plain(&dev, admit(&meta), &plain_cfg(64, 64), Instant::now()).unwrap();
    assert_eq!(
        out.stop,
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 3,
                distinct: 2,
            },
        ))
    );
}

#[test]
fn a_full_table_bit_is_not_a_missing_key() {
    assert_eq!(
        LevelStop::try_from(Stop::new(ERR_TABLE_FULL | ERR_ENCODING, 0)),
        Ok(LevelStop::Capacity(CapacityKind::TableFull))
    );
    assert_eq!(
        LevelStop::try_from(Stop::new(ERR_ENCODING, 0)),
        Ok(LevelStop::Replay(Stop::new(ERR_ENCODING, 0)))
    );
}
