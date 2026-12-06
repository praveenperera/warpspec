//! A single-threaded breadth-first search with TLC's counts, over any [`Model`]
//!
//! It counts as TLC does: distinct states by the model's fingerprint, states generated (Init's
//! plus every successor Next generates) and depth, and stops at the first invariant violation,
//! encoding overflow or deadlock in that order, as lir/tests/host/bfs.h does

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

use crate::StateBuf;

/// What the search needs from a model
pub trait Model {
    /// u64 words per state
    fn words(&self) -> usize;
    /// Init's states that satisfy the CONSTRAINT, back to back
    fn init(&self) -> &[u64];
    /// Init's states as TLC counts them generated
    fn init_generated(&self) -> u64;
    fn check_deadlock(&self) -> bool;
    /// Appends `s`'s successors to `out`; returns the successors Next generated
    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32;
    /// 0 when every invariant holds, else the code of the first that fails
    fn invariants_hold(&self, s: &[u64]) -> u32;
    fn fingerprint(&self, s: &[u64]) -> u64;
    /// The codes of Init's states the CONSTRAINT prunes that fail a check TLC still makes on
    /// them; none for a model that makes no such checks
    fn init_pruned(&self) -> &[u32] {
        &[]
    }
    /// For each of `init_pruned`, how many of `init`'s states Init lists before it; None for a
    /// model that does not say
    fn init_pruned_at(&self) -> Option<&[u32]> {
        Some(&[])
    }
}

/// Why the search stopped early
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// An invariant failed; the code `invariants_hold` returned
    Invariant(u32),
    /// A value left the range its encoding holds
    Encoding,
    Deadlock,
    /// A state CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes on it,
    /// with the code `Sink::pruned` or `INIT_PRUNED` gives
    Pruned(u32),
}

/// TLC's counts for one search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub distinct: u64,
    pub generated: u64,
    pub depth: u64,
    pub stop: Option<Stop>,
}

/// Fingerprints are already mixed, so the visited set hashes them as they are
#[derive(Default)]
struct FpHasher(u64);

impl Hasher for FpHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, _: &[u8]) {
        unreachable!("only u64 fingerprints are hashed")
    }

    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}

type Seen = HashSet<u64, BuildHasherDefault<FpHasher>>;

/// Searches `m` from its initial states to the end or the first stop
pub fn search<M: Model + ?Sized>(m: &M) -> Counts {
    let w = m.words();
    let mut seen = Seen::default();
    let mut cur: Vec<u64> = Vec::new();
    let mut next: Vec<u64> = Vec::new();
    let mut out = StateBuf::new(w);
    let mut generated = m.init_generated();
    let counts = |seen: &Seen, generated, depth, stop| Counts {
        distinct: seen.len() as u64,
        generated,
        depth,
        stop,
    };
    // TLC checks Init's states in Init's order, pruned or kept, and stops on the first that
    // fails; every one of `init_pruned` fails, so the first of them is the one that can stop it
    let pruned_at = match (m.init_pruned().first(), m.init_pruned_at()) {
        (Some(&c), Some(at)) => at.first().map(|&a| (a as usize, c)),
        _ => None,
    };
    for (i, s) in m.init().chunks_exact(w).enumerate() {
        if let Some((a, c)) = pruned_at
            && a <= i
        {
            return counts(&seen, generated, 1, Some(Stop::Pruned(c)));
        }
        if !seen.insert(m.fingerprint(s)) {
            continue;
        }
        let c = m.invariants_hold(s);
        if c != 0 {
            return counts(&seen, generated, 1, Some(Stop::Invariant(c)));
        }
        cur.extend_from_slice(s);
    }
    if let Some(&c) = m.init_pruned().first() {
        return counts(&seen, generated, 1, Some(Stop::Pruned(c)));
    }
    let mut depth = u64::from(!cur.is_empty());
    while !cur.is_empty() {
        next.clear();
        for s in cur.chunks_exact(w) {
            out.clear();
            let n = m.successors(s, &mut out);
            generated += out.generated_count();
            // a failed check on a pruned successor stops the run where Next met it, so before
            // an overflow only when it came first
            if let Some(p) = out.pruned().first()
                && (p.overflows == 0 || !out.overflowed())
            {
                return counts(&seen, generated, depth, Some(Stop::Pruned(p.code)));
            }
            if out.overflowed() {
                return counts(&seen, generated, depth, Some(Stop::Encoding));
            }
            if n == 0 && m.check_deadlock() {
                return counts(&seen, generated, depth, Some(Stop::Deadlock));
            }
            for t in out.states() {
                if !seen.insert(m.fingerprint(t)) {
                    continue;
                }
                let c = m.invariants_hold(t);
                if c != 0 {
                    return counts(&seen, generated, depth + 1, Some(Stop::Invariant(c)));
                }
                next.extend_from_slice(t);
            }
        }
        if !next.is_empty() {
            depth += 1;
        }
        std::mem::swap(&mut cur, &mut next);
    }
    counts(&seen, generated, depth, None)
}
