//! Shared GPU counterexample trace reconstruction orchestration (`warpspec_trace::Expand`).
//!
//! Both CUDA (`ws_tr_*`) and Metal (`msl/trace.metal`) expand a run of states in two passes
//! (`warpspec_trace::twopass`): count successors/pruned records/overflows, turn counts into
//! prefix offsets on the host, then emit successors and pruned records at those offsets.

use warpspec_lir::meta::{InitEvidence, InitItem, ModelMeta, PrunedFail};
use warpspec_trace::search::RecoveryCounts;
use warpspec_trace::twopass::{Counted, Emitted, NO_SITE, NO_SLOT, Offsets, OrderedOffsets};
use warpspec_trace::{Build, Candidate, Expand, Expansion, Row, States};

/// Maximum states one trace expansion takes.
pub const MAX_RUN: usize = 1 << 18;
/// Maximum bytes of successors and pruned records one expansion holds; a run needing more is
/// expanded in parts.
pub const KIDS_BYTES: u64 = 256 << 20;

/// Per-parent counts returned by the `ws_tr_count` pass.
#[derive(Clone, Debug)]
pub struct TraceCounts {
    pub kids: Vec<u32>,
    pub generated: Vec<u32>,
    pub over: Vec<u32>,
    pub site: Vec<u64>,
    pub npruned: Vec<u32>,
}

/// Backend adapter for the shared two-pass GPU tracer ([`Tracer`]).
pub trait TraceDevice {
    /// Holds the uploaded parent states buffer from [`Self::count`] so [`Self::emit`] reuses
    /// it without a second upload.
    type Uploaded;
    type Error: std::fmt::Display;

    fn stopped_error(msg: String) -> Self::Error;

    /// True when the model uses 128-bit fingerprints and eval cannot supply its keys
    fn wide_keys(&self) -> bool {
        false
    }

    /// Complete Init in generation order when metadata omits pruned words or keys are wide
    fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>, Self::Error> {
        Ok(None)
    }

    /// One record per counted build copy, including prunes and failures
    /// Size buffers for at least one whole parent, even if it exceeds the byte budget
    fn emit_ordered(
        &mut self,
        _uploaded: &Self::Uploaded,
        _offsets: &OrderedOffsets,
    ) -> Result<Vec<Build>, Self::Error> {
        Err(Self::stopped_error(
            "device lacks ordered build evidence".into(),
        ))
    }

    /// Evaluates fingerprints and invariant codes on `n` states via `ws_tr_eval`.
    fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;

    /// Uploads `states` (`n` states) and runs `ws_tr_count`.
    fn count(
        &mut self,
        states: &[u64],
        n: usize,
    ) -> Result<(Self::Uploaded, TraceCounts), Self::Error>;

    /// Runs `ws_tr_emit` over the first `o.done` states of `uploaded` into freshly sized
    /// output buffers and reads back the emitted successors and pruned records.
    fn emit(
        &mut self,
        uploaded: &Self::Uploaded,
        o: &Offsets,
        words: usize,
        cursor_words: usize,
    ) -> Result<Emitted, Self::Error>;
}

/// Platform-independent two-pass GPU tracer implementing [`warpspec_trace::Expand`].
pub struct Tracer<D> {
    dev: D,
    recovery: RecoveryCounts,
    words: usize,
    init: Vec<u64>,
    evidence: InitEvidence,
    actions: Vec<u32>,
    init_generated: u64,
    init_pruned: Vec<u32>,
    init_at: Vec<u32>,
    cursor_words: usize,
    check_deadlock: bool,
    max_run: usize,
}

impl<D: TraceDevice> Tracer<D> {
    fn count(&mut self, states: &[u64]) -> Result<(D::Uploaded, TraceCounts), D::Error> {
        let n = states.len() / self.words;
        if !states.len().is_multiple_of(self.words) || !(1..=self.max_run).contains(&n) {
            return Err(D::stopped_error(format!(
                "invalid trace expansion of {n} states"
            )));
        }
        let (uploaded, c) = self.dev.count(states, n)?;
        if [
            c.generated.len(),
            c.kids.len(),
            c.npruned.len(),
            c.over.len(),
            c.site.len(),
        ] != [n; 5]
        {
            return Err(D::stopped_error("incomplete count pass".into()));
        }
        for ((&generated, &kept), &slot) in c.generated.iter().zip(&c.kids).zip(&c.over) {
            self.recovery.maximum = self.recovery.maximum.max(generated);
            self.recovery.pruned |= generated > kept;
            self.recovery.failed |= slot != NO_SLOT;
        }
        Ok((uploaded, c))
    }
    /// Build a tracer only after checking model eligibility and parsing the initial state tables
    pub fn new(dev: D, meta: &ModelMeta, max_run: usize) -> Result<Self, D::Error> {
        crate::checks_pruned(meta).map_err(|e| D::stopped_error(e.to_string()))?;
        let init = meta
            .init_evidence()
            .map_err(|e| D::stopped_error(e.to_string()))?;
        let codes = meta.pruned.codes();
        Ok(Self {
            dev,
            recovery: RecoveryCounts::default(),
            words: meta.words,
            init: meta.init.clone(),
            init_pruned: init
                .pruned()
                .iter()
                .map(|&failure| match failure {
                    PrunedFail::Invariant(code) => code,
                    PrunedFail::Property { .. } | PrunedFail::Truncated => 0,
                })
                .collect(),
            init_at: meta.init_at.clone(),
            evidence: init,
            actions: meta.tlc_action_ids.clone(),
            init_generated: meta.init_generated,
            cursor_words: codes.map_or(1, |c| c.cursor_words.max(1)),
            check_deadlock: meta.check_deadlock,
            max_run: max_run.clamp(1, MAX_RUN),
        })
    }

    pub fn dev(&self) -> &D {
        &self.dev
    }

    pub fn dev_mut(&mut self) -> &mut D {
        &mut self.dev
    }
}

impl<D: TraceDevice> Expand for Tracer<D> {
    type Error = D::Error;

    fn action_ids(&self) -> &[u32] {
        &self.actions
    }

    fn check_deadlock(&self) -> bool {
        self.check_deadlock
    }

    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, Self::Error> {
        self.recovery = RecoveryCounts::default();
        if let Some(stream) = self.dev.initial_stream()? {
            if stream.len() as u64 != self.init_generated {
                return Err(D::stopped_error("incomplete Init stream".into()));
            }
            return Ok(Some(stream));
        }
        if self.dev.wide_keys() {
            return Err(D::stopped_error(
                "wide keys require an ordered Init stream".into(),
            ));
        }
        let states = self.init()?;
        if states.len() as u64 != self.init_generated || !self.init_pruned.is_empty() {
            return Err(D::stopped_error("missing pruned Init words".into()));
        }
        let mut roots = Vec::with_capacity(states.len());
        for (at, item) in self.evidence.items() {
            let InitItem::Kept(i) = item else {
                return Err(D::stopped_error("missing pruned Init".into()));
            };
            if at as usize != roots.len() {
                return Err(D::stopped_error("invalid Init ordinal".into()));
            }
            roots.push(Candidate::Kept {
                state: states.words[i * self.words..(i + 1) * self.words].to_vec(),
                key: states.fingerprints[i],
                code: states.codes[i],
            });
        }
        Ok(Some(roots))
    }

    fn ordered_expand(&mut self, states: &[u64]) -> Result<Option<Vec<Row>>, Self::Error> {
        let (uploaded, c) = self.count(states)?;
        let bytes = std::mem::size_of::<Build>().saturating_add(
            self.words
                .saturating_add(self.cursor_words)
                .saturating_mul(16),
        );
        let offsets = OrderedOffsets::new(&c.generated, KIDS_BYTES as usize / bytes)
            .map_err(|e| D::stopped_error(e.to_string()))?;
        let records = if offsets.total() == 0 {
            Vec::new()
        } else {
            self.dev.emit_ordered(&uploaded, &offsets)?
        };
        let rows = offsets
            .rows(records)
            .map_err(|e| D::stopped_error(e.into()))?;
        for (i, row) in rows.iter().enumerate() {
            let kept = row
                .iter()
                .filter(|b| matches!(b.result, Candidate::Kept { .. }))
                .count();
            let failed_prunes = row
                .iter()
                .filter(|b| matches!(b.result, Candidate::Pruned { code, .. } if code != 0))
                .count();
            let failure = row.iter().find_map(|b| match b.result {
                Candidate::Overflow { site, .. }
                | Candidate::Fault { site, .. }
                | Candidate::BeforeInsertion { site, .. } => Some((b.slot, site)),
                _ => None,
            });
            if kept != c.kids[i] as usize
                || failed_prunes != c.npruned[i] as usize
                || failure.map_or(NO_SLOT, |f| f.0) != c.over[i]
                || failure.is_some_and(|(_, site)| c.site[i] != NO_SITE && c.site[i] != site)
            {
                return Err(D::stopped_error(
                    "ordered stream contradicts count pass".into(),
                ));
            }
        }
        Ok(Some(rows))
    }

    fn recovery_counts(&self) -> Option<RecoveryCounts> {
        Some(self.recovery)
    }

    fn words(&self) -> usize {
        self.words
    }

    fn max_run(&self) -> usize {
        self.max_run
    }

    fn init_pruned(&self) -> &[u32] {
        &self.init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.init_at
    }

    fn init(&mut self) -> Result<States, Self::Error> {
        self.recovery = RecoveryCounts::default();
        let n = self.init.len() / self.words.max(1);
        let (fingerprints, codes) = self.dev.eval(&self.init, n)?;
        self.evidence
            .seed(&codes, &fingerprints)
            .map_err(|e| D::stopped_error(e.to_string()))?;
        Ok(States {
            words: self.init.clone(),
            fingerprints: fingerprints.into_iter().map(u128::from).collect(),
            codes,
        })
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, Self::Error> {
        let w = self.words.max(1);
        let (uploaded, counts) = self.count(states)?;
        // A saturated count stops here, before the emit pass's buffers are sized from it.
        let counted = Counted::new(
            counts.kids,
            counts.generated,
            counts.over,
            counts.site,
            counts.npruned,
        )
        .map_err(|e| D::stopped_error(e.to_string()))?;
        let cw = self.cursor_words;
        // A successor's words, fingerprint, code and slot; a pruned record's code, slot,
        // kept-before count and cursor.
        let o = counted.offsets((w as u64) * 8 + 16, (cw as u64) * 8 + 12, KIDS_BYTES);
        let mut e = Emitted::default();
        if o.total_kids + o.total_pruned > 0 {
            e = self.dev.emit(&uploaded, &o, w, cw)?;
        }
        Ok(counted.expansion(&o, self.check_deadlock, cw, e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mock::base_meta;
    use warpspec_abi::search_counts::WorkerStop;
    use warpspec_trace::{Admission, Edge, OrderedEnd, reconstruct_ordered};

    struct Device<const WIDE: bool, const MISMATCH: bool>;
    impl<const WIDE: bool, const MISMATCH: bool> TraceDevice for Device<WIDE, MISMATCH> {
        fn wide_keys(&self) -> bool {
            WIDE
        }
        type Uploaded = Vec<u64>;
        type Error = String;
        fn stopped_error(msg: String) -> String {
            msg
        }
        fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), String> {
            Ok((states.to_vec(), vec![0; n]))
        }
        fn count(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, TraceCounts), String> {
            Ok((
                states.to_vec(),
                TraceCounts {
                    generated: states.iter().map(|&s| if s == 3 { 1 } else { 2 }).collect(),
                    kids: states.iter().map(|&s| u32::from(s != 3)).collect(),
                    over: vec![NO_SLOT; n],
                    site: vec![NO_SITE; n],
                    npruned: states
                        .iter()
                        .map(|&s| u32::from((s == 3) ^ MISMATCH))
                        .collect(),
                },
            ))
        }
        fn emit(
            &mut self,
            _: &Vec<u64>,
            _: &Offsets,
            _: usize,
            _: usize,
        ) -> Result<Emitted, String> {
            Err("display-only buffers".into())
        }
        fn emit_ordered(
            &mut self,
            states: &Vec<u64>,
            o: &OrderedOffsets,
        ) -> Result<Vec<Build>, String> {
            let mut builds = Vec::new();
            for (&s, &end) in states.iter().zip(o.ends()) {
                builds.push(Build {
                    slot: 0,
                    cursor: vec![s, 9],
                    copy: 0,
                    result: Candidate::Pruned {
                        state: vec![40 + s],
                        code: u32::from(s == 3),
                    },
                });
                if s != 3 {
                    let next = if s == 1 { 3 } else { s };
                    builds.push(Build {
                        slot: 1,
                        cursor: vec![s, 10],
                        copy: 0,
                        result: Candidate::Kept {
                            state: vec![next],
                            key: next.into(),
                            code: 0,
                        },
                    });
                }
                assert_eq!(builds.len(), end);
            }
            Ok(builds)
        }
    }

    #[test]
    fn wide_init_requires_full_keys() {
        let meta = base_meta(vec![0], vec![]);
        let mut tracer = Tracer::new(Device::<true, false>, &meta, 1).unwrap();
        assert!(tracer.ordered_init().is_err());
    }
    #[test]
    fn pruned_counts_must_match_each_parent() {
        let meta = base_meta(vec![0, 3], vec!["Inv"]);
        let mut tracer = Tracer::new(Device::<false, true>, &meta, 2).unwrap();
        assert!(tracer.ordered_expand(&[0, 3]).is_err());
    }
    #[test]
    fn chunked_replay_keeps_physical_builds_and_action_positions() {
        let mut meta = base_meta(vec![0, 1, 2], vec!["Inv"]);
        meta.tlc_action_ids = vec![7, 7];
        meta.init_at = vec![2, 1, 0];
        let run = |chunk| {
            reconstruct_ordered(
                &mut Tracer::new(Device::<false, false>, &meta, chunk).unwrap(),
                100,
            )
            .unwrap()
        };
        let p = run(1);
        assert_eq!(
            p.roots()[0].result,
            Candidate::Kept {
                state: vec![2],
                key: Admission::New,
                code: 0
            }
        );
        assert_eq!(
            (p.initial(), p.end, p.steps()),
            (1, OrderedEnd::Successor, &[(1, 1), (3, 0)][..])
        );
        assert_eq!(
            p.edges().cloned().collect::<Vec<_>>(),
            [
                Edge {
                    parent: 1,
                    occurrence: 1,
                    action: 7,
                    action_index: 1,
                    slot: 1,
                    cursor: vec![1, 10],
                    copy: 0,
                    result: Candidate::Kept {
                        state: vec![3],
                        key: Admission::New,
                        code: 0
                    }
                },
                Edge {
                    parent: 3,
                    occurrence: 0,
                    action: 7,
                    action_index: 0,
                    slot: 0,
                    cursor: vec![3, 9],
                    copy: 0,
                    result: Candidate::Pruned {
                        state: vec![43],
                        code: 1
                    }
                },
            ]
        );
        assert_eq!(
            p.counts,
            WorkerStop {
                initial: 3,
                generated: 10,
                distinct: 4,
                queue: 0,
                diameter: 2
            }
        );
        assert_eq!(run(2), p);
        assert_eq!(run(MAX_RUN), p);
    }
}
