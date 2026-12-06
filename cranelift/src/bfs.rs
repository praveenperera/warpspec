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
    /// The place in Init's order of each kept initial state, then each `init_pruned` entry;
    /// empty when the places are the entries' own indices
    fn init_at(&self) -> &[u32] {
        &[]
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
    let init = m.init();
    let kept = init.len() / w;
    let pruned = m.init_pruned();
    let init_at = m.init_at();
    let mut order: Vec<(u32, bool, usize)> = Vec::with_capacity(kept + pruned.len());
    for i in 0..kept {
        order.push((init_at.get(i).copied().unwrap_or(i as u32), false, i));
    }
    for j in 0..pruned.len() {
        order.push((
            init_at.get(kept + j).copied().unwrap_or((kept + j) as u32),
            true,
            j,
        ));
    }
    order.sort_by_key(|&(at, _, _)| at);
    for (_, is_pruned, idx) in order {
        if is_pruned {
            let c = pruned[idx];
            if c != 0 {
                return counts(&seen, generated, 1, Some(Stop::Pruned(c)));
            }
            continue;
        }
        let s = &init[idx * w..(idx + 1) * w];
        if !seen.insert(m.fingerprint(s)) {
            continue;
        }
        let c = m.invariants_hold(s);
        if c != 0 {
            return counts(&seen, generated, 1, Some(Stop::Invariant(c)));
        }
        cur.extend_from_slice(s);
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

#[cfg(test)]
mod tests {
    use super::*;

    struct MockInit {
        init: Vec<u64>,
        codes: Vec<u32>,
        pruned: Vec<u32>,
        init_at: Vec<u32>,
    }

    impl Model for MockInit {
        fn words(&self) -> usize {
            1
        }
        fn init(&self) -> &[u64] {
            &self.init
        }
        fn init_generated(&self) -> u64 {
            (self.init.len() + self.pruned.len()) as u64
        }
        fn check_deadlock(&self) -> bool {
            false
        }
        fn init_pruned(&self) -> &[u32] {
            &self.pruned
        }
        fn init_at(&self) -> &[u32] {
            &self.init_at
        }
        fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
            out.push(s);
            1
        }
        fn invariants_hold(&self, s: &[u64]) -> u32 {
            self.codes[s[0] as usize]
        }
        fn fingerprint(&self, s: &[u64]) -> u64 {
            s[0] + 1
        }
    }

    #[test]
    fn init_failures_follow_init_at_order() {
        // state 0 fails code 2 before state 1 fails code 1
        let m = MockInit {
            init: vec![0, 1],
            codes: vec![2, 1],
            pruned: Vec::new(),
            init_at: Vec::new(),
        };
        assert_eq!(search(&m).stop, Some(Stop::Invariant(2)));

        // pruned failure at init_at = 0 beats kept failure at init_at = 1
        let m = MockInit {
            init: vec![0, 1],
            codes: vec![1, 0],
            pruned: vec![2],
            init_at: vec![1, 2, 0],
        };
        assert_eq!(search(&m).stop, Some(Stop::Pruned(2)));
    }
}
