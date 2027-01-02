//! Two-pass counterexample reconstruction.

use eyre::Result;
use warpspec_lir::admission::{Admitted, Refusal, Trace};
use warpspec_lir::meta::ChecksRefusal;
use warpspec_trace::search::RecoveryCounts;
use warpspec_trace::twopass::{Emitted, Offsets};
use warpspec_trace::{Expand, States, Target};

use super::{InvFn, admit, base_meta};
use crate::error::SearchError;
use crate::trace::{TraceCounts, TraceDevice, Tracer};

struct MockTrace {
    succ: fn(u64) -> Vec<(u64, u32)>,
    inv: InvFn,
}

impl TraceDevice for MockTrace {
    type Uploaded = Vec<u64>;
    type Error = SearchError;

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn wide_keys(&self) -> bool {
        false
    }

    fn initial_stream(&mut self) -> Result<Option<Vec<warpspec_trace::Candidate>>, SearchError> {
        Ok(None)
    }

    // the records a device reads back, decoded by the one decoder every device uses
    fn emit_ordered(
        &mut self,
        uploaded: &Vec<u64>,
        o: &warpspec_trace::twopass::OrderedOffsets,
        words: usize,
        cursor_words: usize,
    ) -> Result<Vec<warpspec_trace::Row>, SearchError> {
        let mut r = crate::trace::OrderedRecords::zeroed(o.total(), words, cursor_words);
        let mut at = 0;
        for &s in &uploaded[..o.ends().len()] {
            for (t, slot) in (self.succ)(s) {
                r.slot[at] = slot;
                r.outcome[at] = warpspec_abi::TracedBuild::Kept.as_wire();
                r.site[at] = warpspec_abi::NO_SITE;
                r.words[at] = t;
                r.key[at] = t + 1;
                r.inv[at] = (self.inv)(t);
                at += 1;
            }
        }
        r.rows(o, words, cursor_words)
            .map_err(SearchError::OrderedRecord)
    }

    fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        let fps = states[..n].iter().map(|&s| s + 1).collect();
        let codes = states[..n].iter().map(|&s| (self.inv)(s)).collect();
        Ok((fps, codes))
    }

    fn count(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, TraceCounts), SearchError> {
        let mut kids = Vec::with_capacity(n);
        let mut generated = Vec::with_capacity(n);
        for &s in &states[..n] {
            let k = (self.succ)(s).len() as u32;
            kids.push(k);
            generated.push(k);
        }
        Ok((
            states[..n].to_vec(),
            TraceCounts {
                kids,
                generated,
                over: vec![warpspec_trace::twopass::NO_SLOT; n],
                site: vec![warpspec_abi::NO_SITE; n],
                npruned: vec![0; n],
            },
        ))
    }

    fn emit(
        &mut self,
        uploaded: &Vec<u64>,
        o: &Offsets,
        _words: usize,
        _cursor_words: usize,
    ) -> Result<Emitted, SearchError> {
        let mut words = Vec::with_capacity(o.total_kids);
        let mut fps = Vec::with_capacity(o.total_kids);
        let mut codes = Vec::with_capacity(o.total_kids);
        let mut slots = Vec::with_capacity(o.total_kids);
        for &s in &uploaded[..o.done] {
            for (t, slot) in (self.succ)(s) {
                words.push(t);
                fps.push(t + 1);
                codes.push((self.inv)(t));
                slots.push(slot);
            }
        }
        Ok(Emitted {
            kids: States {
                words,
                fingerprints: fps.into_iter().map(u128::from).collect(),
                codes,
            },
            slots,
            pruned_codes: Vec::new(),
            pruned_slots: Vec::new(),
            pruned_after: Vec::new(),
            pruned_its: Vec::new(),
        })
    }
}

#[test]
fn two_pass_tracer_reconstructs_shortest_counterexample() {
    // 0 -> 1 (slot 1), 0 -> 2 (slot 2); 1 -> 3 (slot 3); 2 -> 4 (slot 4); state 3 fails inv 1
    let mut meta = base_meta(vec![0], vec!["Bad"]);
    meta.tlc_action_ids = vec![0, 1, 2, 3, 4];
    for max_run in [1, 64] {
        let dev = MockTrace {
            succ: |s| match s {
                0 => vec![(1, 1), (2, 2)],
                1 => vec![(3, 3)],
                2 => vec![(4, 4)],
                _ => vec![],
            },
            inv: |s| if s == 3 { 1 } else { 0 },
        };
        let mut tracer = Tracer::new(dev, admit(&meta), max_run).unwrap();
        let path = warpspec_trace::reconstruct(&mut tracer, Target::Invariant(1), 1000).unwrap();
        assert_eq!(path.states, vec![vec![0], vec![1], vec![3]]);
        assert_eq!(path.slots, vec![1, 3]);
        // the ordered walk ends at the same state, through the device's ordered records
        let ordered = warpspec_trace::reconstruct_ordered(&mut tracer, 1000).unwrap();
        assert_eq!(
            ordered
                .edges()
                .map(|e| (e.parent, e.slot, e.result.clone()))
                .collect::<Vec<_>>(),
            [
                (
                    0,
                    1,
                    warpspec_trace::Candidate::Kept {
                        state: vec![1],
                        key: warpspec_trace::Admission::New,
                        code: 0
                    }
                ),
                (
                    1,
                    3,
                    warpspec_trace::Candidate::Kept {
                        state: vec![3],
                        key: warpspec_trace::Admission::New,
                        code: 1
                    }
                ),
            ]
        );
        assert_eq!(
            tracer.recovery_counts(),
            Some(RecoveryCounts {
                maximum: 2,
                pruned: false,
                failed: false
            })
        );
    }
}

#[test]
fn ordered_init_distinguishes_pruning_from_a_bad_generated_count() {
    use crate::trace::OrderedRecordError;

    let device = || MockTrace {
        succ: |_| vec![],
        inv: |_| 0,
    };
    for init in [vec![], vec![7, 7]] {
        let mut meta = base_meta(init, vec!["Safe"]);
        let mut tracer = Tracer::new(device(), admit(&meta), 1).unwrap();
        let stream = tracer.ordered_init().unwrap().unwrap();
        assert_eq!(stream.len(), meta.init.len());
        for candidate in stream {
            assert_eq!(
                candidate,
                warpspec_trace::Candidate::Kept {
                    state: vec![7],
                    key: 8,
                    code: 0
                }
            );
        }
        meta.init_generated += 1;
        let mut tracer = Tracer::new(device(), admit(&meta), 1).unwrap();
        assert!(matches!(
            tracer.ordered_init(),
            Err(SearchError::OrderedRecord(OrderedRecordError::PrunedInit))
        ));
    }
    let mut bad = base_meta(vec![7, 7], vec![]);
    bad.init_generated = 1;
    assert!(matches!(
        bad.init_emission(),
        Err(warpspec_lir::meta::InitError::Generated {
            generated: 1,
            listed: 2
        })
    ));
    assert!(matches!(
        Admitted::<Trace>::check(&bad),
        Err(Refusal::Checks(ChecksRefusal::Init(_)))
    ));
}
