//! A single-threaded breadth-first search with TLC's counts, over any [`Model`]
//!
//! It follows TLC's sequential check-order and stop-precedence contract (`Init` in `init_at`
//! order with duplicate-fingerprint skipping -> per-state `Next` event stream in emission order
//! interleaving kept invariants, pruned checks, and overflows -> deadlock when `n == 0` and no
//! overflow occurred), mirroring `warpspec_host::check_order`.

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

use crate::{SinkEvent, StateBuf};

/// What the search needs from a model
pub trait Model {
    /// u64 words per state
    fn words(&self) -> usize;
    /// Init's states that satisfy the CONSTRAINT, back to back
    fn init(&self) -> &[u64];
    /// Init's states as TLC counts them generated
    fn init_generated(&self) -> u64;
    /// Whether Init raised after the listed prefix, before the first expansion
    fn init_stopped(&self) -> bool {
        false
    }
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
    /// Init raised after the checked prefix
    Init,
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

/// How a probe's count ended: only whether it ran to the end, never which check stopped it,
/// since a probe may have left checks out and so has no verdict to give
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeEnd {
    /// Every reachable state was counted
    Exhausted,
    /// The walk stopped before the end
    Halted,
}

/// What [`count`] gives for a probe: states and depth, with no verdict
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeCounts {
    /// Distinct states found
    pub distinct: u64,
    /// States generated, repeats included
    pub generated: u64,
    /// The depth of the deepest state found
    pub depth: u64,
    /// How the probe ended
    pub end: ProbeEnd,
}

impl From<Counts> for ProbeCounts {
    /// A verdict search's counts with its verdict forgotten, to compare with a probe's
    fn from(c: Counts) -> Self {
        ProbeCounts {
            distinct: c.distinct,
            generated: c.generated,
            depth: c.depth,
            end: match c.stop {
                None => ProbeEnd::Exhausted,
                Some(_) => ProbeEnd::Halted,
            },
        }
    }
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

/// One initial-state item ordered by `init_at`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InitItem {
    Kept(usize),
    Pruned(usize),
}

/// Sorts Init's kept states and pruned failures into TLC's generation order (`init_at`).
fn init_items<M: Model + ?Sized>(m: &M, kept: usize) -> Vec<(u32, InitItem)> {
    let pruned = m.init_pruned();
    let init_at = m.init_at();
    let mut order = Vec::with_capacity(kept + pruned.len());
    for i in 0..kept {
        order.push((
            init_at.get(i).copied().unwrap_or(i as u32),
            InitItem::Kept(i),
        ));
    }
    for j in 0..pruned.len() {
        order.push((
            init_at.get(kept + j).copied().unwrap_or((kept + j) as u32),
            InitItem::Pruned(j),
        ));
    }
    order.sort_by_key(|&(at, _)| at);
    order
}

/// Evaluates Init in TLC's generation order, admitting distinct kept states into `seen` and
/// `cur` and stopping at the first kept invariant or pruned-check failure.
fn check_init<M: Model + ?Sized>(m: &M, seen: &mut Seen, cur: &mut Vec<u64>) -> Option<Stop> {
    let w = m.words();
    let init = m.init();
    let kept = init.len() / w;
    let pruned = m.init_pruned();
    for (_, item) in init_items(m, kept) {
        match item {
            InitItem::Pruned(j) => {
                let c = pruned[j];
                if c != 0 {
                    return Some(Stop::Pruned(c));
                }
            }
            InitItem::Kept(i) => {
                let s = &init[i * w..(i + 1) * w];
                if !seen.insert(m.fingerprint(s)) {
                    continue;
                }
                let c = m.invariants_hold(s);
                if c != 0 {
                    return Some(Stop::Invariant(c));
                }
                cur.extend_from_slice(s);
            }
        }
    }
    m.init_stopped().then_some(Stop::Init)
}

/// Evaluates one expanded state's `StateBuf` in TLC's exact check-order and stop-precedence:
/// - Fast path (`events().is_empty()`): zero overhead when every generated successor is kept.
/// - Event-stream path (`!events().is_empty()`): walks kept states, pruned checks, and
///   overflows in emission order, stopping at the very first failure.
/// - Deadlock only triggers if `n == 0`, no overflow occurred, and `check_deadlock()` is true.
///
/// On a stop, returns `(gen_in_step, stop_depth, stop)` where `gen_in_step` counts only the
/// successors generated up to the stop (not later successors of the same expansion), and
/// `stop_depth` is `depth + 1` whenever a new state at `depth + 1` has already been discovered
/// in this level (either before or at the stop).
#[inline]
fn check_step<M: Model + ?Sized>(
    m: &M,
    n: u32,
    depth: u64,
    out: &StateBuf,
    seen: &mut Seen,
    next: &mut Vec<u64>,
) -> Option<(u64, u64, Stop)> {
    let events = out.events();
    let max_gen = out.generated_count();
    let mut found_deeper = !next.is_empty();
    let mut gen_in_step = 0u64;

    if events.is_empty() {
        if n == 0 && m.check_deadlock() {
            return Some((0, depth + u64::from(found_deeper), Stop::Deadlock));
        }
        for t in out.states() {
            gen_in_step += 1;
            if !seen.insert(m.fingerprint(t)) {
                continue;
            }
            let c = m.invariants_hold(t);
            if c != 0 {
                return Some((gen_in_step.min(max_gen), depth + 1, Stop::Invariant(c)));
            }
            next.extend_from_slice(t);
        }
        return None;
    }

    let mut states = out.states();
    for (i, &ev) in events.iter().enumerate() {
        match ev {
            SinkEvent::Kept => {
                gen_in_step += 1;
                if let Some(t) = states.next() {
                    if !seen.insert(m.fingerprint(t)) {
                        continue;
                    }
                    found_deeper = true;
                    let c = m.invariants_hold(t);
                    if c != 0 {
                        return Some((gen_in_step.min(max_gen), depth + 1, Stop::Invariant(c)));
                    }
                    next.extend_from_slice(t);
                }
            }
            SinkEvent::Constrained => {
                gen_in_step += 1;
            }
            SinkEvent::Pruned(code) => {
                if code != 0 {
                    // A multi-copy constrained branch emits all `m` Constrained events before its
                    // `m` Pruned events; TLC stops on the first failing copy (`gen_in_step - m + 1`).
                    let burst = events[i..]
                        .iter()
                        .take_while(|e| matches!(e, SinkEvent::Pruned(_)))
                        .count();
                    let first_gen = gen_in_step.saturating_sub((burst as u64).saturating_sub(1));
                    return Some((
                        first_gen.min(max_gen),
                        depth + u64::from(found_deeper),
                        Stop::Pruned(code),
                    ));
                }
            }
            SinkEvent::Overflow => {
                // Note: standalone `bfs::Model` has no `TracedModel` stage metadata to distinguish
                // `Next`-stage overflows (uncounted by TLC) from `CONSTRAINT`/`ACTION_CONSTRAINT`
                // overflows (counted by TLC); full `warpspec check` runs `warpspec_host`, which
                // resolves fault stages through `check_order::SafetyStop::of_overflow`.
                return Some((
                    gen_in_step.min(max_gen),
                    depth + u64::from(found_deeper),
                    Stop::Encoding,
                ));
            }
        }
    }
    if n == 0 && !out.overflowed() && m.check_deadlock() {
        return Some((
            gen_in_step.min(max_gen),
            depth + u64::from(found_deeper),
            Stop::Deadlock,
        ));
    }
    None
}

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
    if let Some(stop) = check_init(m, &mut seen, &mut cur) {
        return counts(&seen, generated, 1, Some(stop));
    }
    // TLC reports depth 1 once Init generated any state, even when CONSTRAINT pruned all of them
    let mut depth = u64::from(!cur.is_empty() || generated > 0);
    while !cur.is_empty() {
        next.clear();
        for s in cur.chunks_exact(w) {
            out.clear();
            let n = m.successors(s, &mut out);
            if let Some((gen_in_step, stop_depth, stop)) =
                check_step(m, n, depth, &out, &mut seen, &mut next)
            {
                return counts(&seen, generated + gen_in_step, stop_depth, Some(stop));
            }
            generated += out.generated_count();
        }
        if !next.is_empty() {
            depth += 1;
        }
        std::mem::swap(&mut cur, &mut next);
    }
    counts(&seen, generated, depth, None)
}

/// Counts the probe `p`'s states as [`search`] walks them, with the verdict forgotten: a probe
/// may have left out the checks TLC makes on pruned states, so its walk ends where a check it
/// kept fails without saying which, and only [`search`] over a [`crate::CompiledModel`] reports
/// one
pub fn count(p: &crate::CompiledProbe) -> ProbeCounts {
    ProbeCounts::from(search(&p.walk()))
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

        // all initial states pruned with no check failure reports depth 1 as TLC does
        let m = MockInit {
            init: Vec::new(),
            codes: Vec::new(),
            pruned: vec![0, 0, 0],
            init_at: Vec::new(),
        };
        assert_eq!(
            search(&m),
            Counts {
                distinct: 0,
                generated: 3,
                depth: 1,
                stop: None,
            }
        );

        // no initial states generated reports depth 0
        let m = MockInit {
            init: Vec::new(),
            codes: Vec::new(),
            pruned: Vec::new(),
            init_at: Vec::new(),
        };
        assert_eq!(
            search(&m),
            Counts {
                distinct: 0,
                generated: 0,
                depth: 0,
                stop: None,
            }
        );
    }

    struct StepCase {
        deadlock: bool,
        run: fn(&mut StateBuf) -> u32,
        inv: fn(u64) -> u32,
    }

    impl Model for StepCase {
        fn words(&self) -> usize {
            1
        }
        fn init(&self) -> &[u64] {
            &[0]
        }
        fn init_generated(&self) -> u64 {
            1
        }
        fn check_deadlock(&self) -> bool {
            self.deadlock
        }
        fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
            if s[0] == 0 { (self.run)(out) } else { 0 }
        }
        fn invariants_hold(&self, s: &[u64]) -> u32 {
            (self.inv)(s[0])
        }
        fn fingerprint(&self, s: &[u64]) -> u64 {
            s[0] + 1
        }
    }

    #[test]
    fn step_check_order_follows_emission_precedence() {
        // 1. Kept invariant failure before pruned failure -> Invariant wins
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.push(&[1]);
                out.generated();
                out.push_pruned(2);
                2
            },
            inv: |x| if x == 1 { 1 } else { 0 },
        };
        assert_eq!(search(&m).stop, Some(Stop::Invariant(1)));

        // 2. Pruned failure before kept invariant failure -> Pruned wins
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.push_pruned(2);
                out.generated();
                out.push(&[1]);
                2
            },
            inv: |x| if x == 1 { 1 } else { 0 },
        };
        assert_eq!(search(&m).stop, Some(Stop::Pruned(2)));

        // 3. Pruned failure before overflow -> Pruned wins
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.push_pruned(3);
                out.generated();
                out.overflow();
                2
            },
            inv: |_| 0,
        };
        assert_eq!(search(&m).stop, Some(Stop::Pruned(3)));

        // 4. Overflow before pruned failure -> Encoding wins
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.overflow();
                out.generated();
                out.push_pruned(3);
                2
            },
            inv: |_| 0,
        };
        assert_eq!(search(&m).stop, Some(Stop::Encoding));

        // 5. Overflow with n == 0 outranks deadlock
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.overflow();
                0
            },
            inv: |_| 0,
        };
        assert_eq!(search(&m).stop, Some(Stop::Encoding));

        // 6. All successors constrained (n > 0, no kept) is NOT deadlock in BFS
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                1
            },
            inv: |_| 0,
        };
        assert_eq!(search(&m).stop, None);

        // 7. Plain deadlock (n == 0, no overflow)
        let m = StepCase {
            deadlock: true,
            run: |_| 0,
            inv: |_| 0,
        };
        assert_eq!(
            search(&m),
            Counts {
                distinct: 1,
                generated: 1,
                depth: 1,
                stop: Some(Stop::Deadlock),
            }
        );

        // 8. Stop counts: 1 initial state + 2 kept successors, first fails invariant ->
        //    only 2 generated (init + failing successor), depth 2, distinct 2.
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.push(&[1]);
                out.generated();
                out.push(&[2]);
                2
            },
            inv: |x| if x == 1 { 1 } else { 0 },
        };
        assert_eq!(
            search(&m),
            Counts {
                distinct: 2,
                generated: 2,
                depth: 2,
                stop: Some(Stop::Invariant(1)),
            }
        );

        // 9. Pruned failure after a newly admitted successor reports depth 2 (the depth of
        //    the new state already discovered in this level) and counts both successors.
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.push(&[1]);
                out.generated();
                out.push_pruned(2);
                out.generated();
                out.push(&[3]);
                3
            },
            inv: |_| 0,
        };
        assert_eq!(
            search(&m),
            Counts {
                distinct: 2,
                generated: 3,
                depth: 2,
                stop: Some(Stop::Pruned(2)),
            }
        );

        // 10. Multi-copy pruned burst: 3 Constrained events emitted before 3 Pruned(2) events
        //     stops on the first copy (init 1 + 1 = 2 generated, not 4).
        let m = StepCase {
            deadlock: true,
            run: |out| {
                out.generated();
                out.generated();
                out.generated();
                out.push_pruned(2);
                out.push_pruned(2);
                out.push_pruned(2);
                3
            },
            inv: |_| 0,
        };
        assert_eq!(
            search(&m),
            Counts {
                distinct: 1,
                generated: 2,
                depth: 1,
                stop: Some(Stop::Pruned(2)),
            }
        );
    }
}
