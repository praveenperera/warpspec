//! The host's producer of replay rows: Next run on the CPU for [`warpspec_trace::Expand`], with
//! the chunks of several workers joined in the one-worker order

use super::*;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use color_eyre::eyre::Result;
use warpspec_abi::check_order::CheckMode;
use crate::generated::{FpKey, GenSink, Spec};
use warpspec_trace::row::{Overflow, PrunedKid};
use warpspec_trace::{Expand, Expansion, Seen, States};

/// When the host can skip invariant checks or stop collecting later successors in a batch
/// because no open goal reads kept codes or a single invariant goal is already satisfied
#[derive(Clone, Copy)]
pub(super) enum StopPolicy {
    /// General search (multiple goals, deadlock, or overflow); `check_kept` is false when no
    /// goal inspects kept-state invariant codes
    General { check_kept: bool },
    /// Single invariant-failure search (`first_inv_event` or single-target `reconstruct`):
    /// once a guaranteed-unseen kept failure (chunk 0 / sequential only) or pruned failure is
    /// met, later siblings skip `invariants_hold`, and once buffered successors in the batch
    /// pass `limit` (or immediately when `None`) no more successors need to be collected
    SingleInv {
        code: Option<u32>,
        kept: bool,
        /// Only chunk 0 (and single-worker sequential expansion) has an exact `seen ∪ here`
        /// view of earlier states in the batch; later parallel chunks must not let a kept-state
        /// hit suppress checks or drop siblings in case an earlier chunk already emitted its fp
        kept_stops: bool,
        pruned: bool,
        limit: Option<usize>,
    },
}

impl StopPolicy {
    pub(super) fn for_targets(targets: &[Target], checks: PrunedChecks, limit: u64) -> Self {
        if let [target] = targets
            && let Some((code, kept, pruned)) = target.inv_filter()
        {
            return Self::SingleInv {
                code: Some(code),
                kept,
                kept_stops: true,
                pruned: pruned && checks == PrunedChecks::Checked,
                limit: Some(usize::try_from(limit).unwrap_or(usize::MAX)),
            };
        }
        Self::General { check_kept: targets.iter().any(|t| t.inv_filter().is_some_and(|(_, k, _)| k)) }
    }

    fn for_chunk(self, chunk: usize) -> Self {
        match self {
            Self::SingleInv { code, kept, pruned, limit, .. } => Self::SingleInv {
                code,
                kept,
                kept_stops: chunk == 0,
                pruned,
                limit,
            },
            other => other,
        }
    }

    fn check_kept(self, hit: bool) -> bool {
        match self {
            Self::General { check_kept } => check_kept,
            Self::SingleInv { kept, .. } => kept && !hit,
        }
    }

    fn matches_kept(self, code: u32) -> bool {
        match self {
            Self::General { .. } => false,
            Self::SingleInv { kept: true, kept_stops: true, code: want, .. } => code != 0 && want.is_none_or(|w| code == w),
            Self::SingleInv { .. } => false,
        }
    }

    fn matches_pruned(self, code: u32) -> bool {
        match self {
            Self::General { .. } => false,
            Self::SingleInv { pruned: true, code: Some(want), .. } => code == want,
            Self::SingleInv { pruned: true, code: None, .. } => {
                code != 0 && crate::generated::PrunedFail::parse(code).invariant_code() != 0
            }
            Self::SingleInv { pruned: false, .. } => false,
        }
    }

    fn can_stop_collecting(self, buffered_in_batch: usize) -> bool {
        match self {
            Self::General { .. } => false,
            Self::SingleInv { limit, .. } => limit.is_none_or(|l| buffered_in_batch > l),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Collection {
    Searching,
    Matched,
    Done,
}

/// What Next emits from the states of one batch, for the shared search: each successor the
/// search has not seen, with its invariant code checked as Next emits it, the pruned
/// successors that fail a check with how many kept successors came before each, and the
/// first states with no successor or with one outside the encoding
struct Collect<'a, P: Spec> {
    seen: &'a (dyn Seen + Sync),
    /// The keys this batch already checked, so a successor met twice is checked once
    here: FpSet<P::Fp>,
    out: Expansion,
    /// The index in the batch of the state being expanded, and the successors it returned
    parent: u32,
    kept: u32,
    overflowed: bool,
    stop: StopPolicy,
    state: Collection,
}

impl<'a, P: Spec> Collect<'a, P> {
    fn new(seen: &'a (dyn Seen + Sync), stop: StopPolicy) -> Self {
        Self {
            seen,
            here: FpSet::default(),
            out: Expansion::default(),
            parent: 0,
            kept: 0,
            overflowed: false,
            stop,
            state: Collection::Searching,
        }
    }

    /// Expands `s`, the state at index `i` of the batch
    fn expand(&mut self, i: usize, s: &P::St) {
        self.parent = i as u32;
        self.kept = 0;
        self.overflowed = false;
        let dead = P::successors(s, false, self) == 0 && P::meta().check_deadlock;
        // the slot and site are recovered only along the path the search selects
        let overflow = self.overflowed.then_some(Overflow { slot: warpspec_abi::NO_SLOT, site: None });
        self.out.finish_parent(i, dead, overflow);
    }

    fn matched(&mut self) {
        self.state = if self.stop.can_stop_collecting(self.out.kept_len()) {
            Collection::Done
        } else {
            Collection::Matched
        };
    }
}

impl<P: Spec> GenSink<P::St> for Collect<'_, P> {
    fn generated(&mut self) {}

    fn emit(&mut self, t: &P::St) {
        if self.state == Collection::Done {
            return;
        }
        let fp = P::fp(t);
        let key = key_of(fp);
        if self.seen.contains(key) {
            return;
        }
        // the search checks a state only once, where it first meets it, as TLC does;
        // earlier-level keys are skipped above, while same-level duplicates stay in `kids`
        // so the buffered limit counts them identically across thread counts and backends
        let fresh = !self.seen.in_level(key) && self.here.insert(fp);
        let code = if fresh && self.stop.check_kept(self.state == Collection::Matched) { P::invariants_hold(t) } else { 0 };
        self.out.push_kept(self.parent, warpspec_abi::NO_SLOT, &t.as_ref()[..P::W], key, code);
        self.kept = self.kept.saturating_add(1);
        if warpspec_trace::trapped(code) {
            self.state = Collection::Done;
        } else if self.state == Collection::Matched || self.stop.matches_kept(code) {
            self.matched();
        }
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn pruned(&mut self, code: u32) {
        if self.state == Collection::Done {
            return;
        }
        if code != 0 {
            self.overflowed |= code == warpspec_abi::PRUNED_TRUNCATED;
            self.out.push_pruned(PrunedKid::unplaced(self.parent, self.kept, code));
            if self.stop.matches_pruned(code) {
                self.matched();
            }
        }
    }
}

/// A key as the shared search holds it: the 64-bit fingerprint, or all 128 bits of a wide one
fn key_of<K: FpKey>(k: K) -> u128 {
    let mut w = [0u64; 2];
    k.put(&mut w[..K::WORDS]);
    u128::from(w[0]) | (u128::from(w[1]) << 64)
}

/// States of one batch are expanded in chunks of this many, one chunk per worker
const CHUNK: usize = 1024;

/// The host's successor function for the shared search ([`warpspec_trace::Expand`]): Next
/// run on the CPU, on `threads` workers, or for a model that writes TLC's registers on one,
/// in the search's order, with the registers each state was expanded with kept for naming
/// the slots of a path through it
pub(super) struct HostExpand<P: Spec> {
    threads: usize,
    /// Whether the model writes registers, so states are expanded one at a time in order
    in_order: bool,
    /// Whether initial states have their invariants checked: not where Init's failures were
    /// settled before the search
    init_checks: bool,
    /// Whether only the frontier's registers are kept
    pub(super) frontier: bool,
    /// Early-stop policy for single first-failure searches
    stop: StopPolicy,
    /// Each kept initial state's invariant failures, in the cfg's order
    init_failures: Vec<Vec<u32>>,
    init_at: Vec<u32>,
    /// The registers each state was expanded with, by key, where `in_order`
    pub(super) regs: FpMap<P::Fp, BTreeMap<i64, i64>>,
}

impl<P: Spec> HostExpand<P> {
    pub(super) fn new(threads: usize, init_checks: bool, frontier: bool, stop: StopPolicy) -> Self {
        Self {
            threads: threads.max(1),
            in_order: P::meta().runtime.is_some_and(|r| r.one_worker),
            init_checks,
            frontier,
            stop,
            init_failures: Vec::new(),
            init_at: Vec::new(),
            regs: FpMap::default(),
        }
    }

    /// The registers the search expanded `s` with, where the model writes them
    pub(super) fn regs_of(&self, s: &P::St) -> Option<&BTreeMap<i64, i64>> {
        self.regs.get(&P::fp(s))
    }
}

impl<P: Spec> Expand for HostExpand<P> {
    type Error = std::convert::Infallible;

    fn check_deadlock(&self) -> bool {
        P::meta().check_deadlock
    }

    fn words(&self) -> usize {
        P::W
    }

    fn max_run(&self) -> usize {
        // one state at a time keeps the registers each state reads the search's
        if self.in_order { 1 } else { CHUNK.saturating_mul(self.threads) }
    }

    fn init_pruned(&self) -> &[u32] {
        P::meta().init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.init_at
    }

    fn init_failures(&self, i: usize) -> Option<&[u32]> {
        self.init_failures.get(i).map(Vec::as_slice)
    }

    fn level(&mut self, depth: usize) {
        // TLCGet("level") evaluates as the search did: at each level's depth, on every worker
        crate::rt::set_level(depth as u64 + 1);
        if self.frontier {
            self.regs.clear();
        }
    }

    fn drop_paths(&mut self) {
        self.frontier = true;
        self.regs.clear();
        if let StopPolicy::SingleInv { limit, .. } = &mut self.stop {
            *limit = None;
        }
    }

    fn init(&mut self) -> Result<States, Self::Error> {
        let mut states = States::default();
        let mut seen = FpSet::default();
        let mut pruned_at = Vec::new();
        self.init_failures.clear();
        self.init_at.clear();
        let init = P::init();
        for (at, item) in crate::init_order::replay::<P>(CheckMode::Bfs) {
            match item {
                crate::init_order::Item::Kept(k) => {
                    let s = &init[k];
                    let fp = P::fp(s);
                    // a state Init repeats is checked once, where the search first meets it
                    if seen.insert(fp) {
                        // an initial state ends a trace for each invariant it fails, as
                        // `--continue` notes every one there
                        let mut failures = Vec::new();
                        if self.init_checks {
                            P::invariant_failures(s, &mut |code| failures.push(code));
                        }
                        states.push(&s.as_ref()[..P::W], key_of(fp), failures.first().copied().unwrap_or(0));
                        self.init_failures.push(failures);
                        self.init_at.push(at);
                    }
                }
                crate::init_order::Item::Pruned(j) => pruned_at.push((j, at)),
            }
        }
        pruned_at.sort_by_key(|&(j, _)| j);
        self.init_at.extend(pruned_at.into_iter().map(|(_, at)| at));
        crate::rt::start_rest();
        Ok(states)
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, Self::Error> {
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

    fn expand_unseen(&mut self, states: &[u64], seen: &(dyn Seen + Sync)) -> Result<Expansion, Self::Error> {
        let w = P::W.max(1);
        let n = states.len() / w;
        if self.in_order {
            let mut c = Collect::<P>::new(seen, self.stop);
            for (i, words) in states.chunks_exact(w).enumerate() {
                let s = P::load(words);
                self.regs.insert(P::fp(&s), crate::rt::snapshot());
                c.expand(i, &s);
                if c.state == Collection::Done {
                    break;
                }
            }
            return Ok(c.out);
        }
        let chunks = n.div_ceil(CHUNK);
        let idx = AtomicUsize::new(0);
        let stop_at = AtomicUsize::new(usize::MAX);
        let stop = self.stop;
        let work = || {
            let mut mine = Vec::new();
            loop {
                let k = idx.fetch_add(1, Ordering::Relaxed);
                if k >= chunks || k >= stop_at.load(Ordering::Acquire) {
                    break;
                }
                let mut c = Collect::<P>::new(seen, stop.for_chunk(k));
                for (i, words) in states.chunks_exact(w).enumerate().skip(k * CHUNK).take(CHUNK) {
                    c.expand(i, &P::load(words));
                    if c.state == Collection::Done {
                        stop_at.fetch_min(k + 1, Ordering::AcqRel);
                        break;
                    }
                }
                mine.push((k, c.state == Collection::Done, c.out));
            }
            mine
        };
        // a narrow batch, or one worker, runs here: a deep chain of levels would otherwise
        // start a thread for each
        let workers = self.threads.clamp(1, chunks.max(1));
        let mut outs: Vec<(usize, bool, Expansion)> = if workers == 1 {
            work()
        } else {
            std::thread::scope(|sc| {
                let handles: Vec<_> = (0..workers).map(|_| sc.spawn(work)).collect();
                handles.into_iter().flat_map(|h| h.join().expect("trace worker panicked")).collect()
            })
        };
        outs.sort_by_key(|(k, ..)| *k);
        // the chunks' parents already index the whole batch, so they join in order; stop at
        // the earliest chunk that settled the search so later chunks' dropped parents never leak
        Ok(Expansion::join(outs.into_iter().map(|(_, stopped, out)| (stopped, out))))
    }
}
