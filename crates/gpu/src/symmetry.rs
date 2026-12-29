//! Deterministic 1-worker BFS tie-breaking for GPU `SYMMETRY` and `VIEW` searches.
//!
//! When multiple parent states in the same BFS level generate distinct states that share a
//! fingerprint `fp` (either a `SYMMETRY` orbit or a `VIEW` projection), 1-worker TLC expands
//! the state reached from the earliest parent in the frontier (and within one parent, the
//! earliest successor in `Next`'s order). Parallel GPU warps/SIMD groups otherwise race on
//! atomic visited-set insertion and frontier appends, causing non-deterministic generated
//! counts and potentially evaluating invariants or successors on the wrong representative.
//!
//! Under `SYMMETRY` or `VIEW`, GPU backends expand parents against the read-only visited set
//! and tag each non-visited candidate with `key = (parent_idx << 32) | succ_ord`.
//! [`select_winners`] keeps the minimum-`key` candidate per distinct `fp` and returns the
//! winning candidate indices in ascending `key` order so the next frontier preserves exact
//! 1-worker BFS order.

use warpspec_store::spill::par_sort;

/// Packs `(parent_idx, succ_ord)` into a single monotonically ordered `u64` tie-break key.
#[inline]
pub fn pack_key(parent_idx: u32, succ_ord: u32) -> u64 {
    (u64::from(parent_idx) << 32) | u64::from(succ_ord)
}

/// Reject partial device reads before choosing a representative for any orbit
pub(crate) fn read_winners(n: u64, fps: &[u64], keys: &[u64]) -> Result<Vec<u32>, String> {
    if fps.len() as u64 != n || keys.len() as u64 != n || u32::try_from(n).is_err() {
        #[cfg(kani)]
        macro_rules! format {
            ($($args:tt)*) => {{
                let _ = format_args!($($args)*);
                String::new()
            }};
        }
        return Err(format!(
            "expected {n} symmetry candidates, got {} fingerprints and {} keys",
            fps.len(),
            keys.len()
        ));
    }
    Ok(select_winners(fps, keys))
}

/// Selects the unique winning candidate for each distinct orbit fingerprint in `fps` by
/// minimum `key`, returning winning indices in ascending `key` order (exact 1-worker BFS
/// order).
///
/// Panics if `fps.len() != keys.len()` or if `fps.len() > u32::MAX as usize`.
pub fn select_winners(fps: &[u64], keys: &[u64]) -> Vec<u32> {
    assert_eq!(fps.len(), keys.len(), "candidate fps and keys must align");
    let m = fps.len();
    if m == 0 {
        return Vec::new();
    }
    assert!(
        u32::try_from(m).is_ok(),
        "candidate batch of {m} entries exceeds u32 index range"
    );

    // Sort by (fp, key, idx): equal fingerprints are adjacent with the minimum key first.
    let mut entries: Vec<(u64, u64, u32)> = fps
        .iter()
        .zip(keys.iter())
        .enumerate()
        .map(|(i, (&fp, &key))| (fp, key, i as u32))
        .collect();
    if m >= (1 << 16) {
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        par_sort(&mut entries, |e| e.0, threads);
    } else {
        entries.sort_unstable();
    }
    entries.dedup_by_key(|e| e.0);

    // Order the surviving winners by key so the next frontier keeps exact 1-worker BFS order.
    let mut winners: Vec<(u64, u32)> = entries.into_iter().map(|e| (e.1, e.2)).collect();
    if winners.len() >= (1 << 16) {
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        par_sort(&mut winners, |w| w.0, threads);
    } else {
        winners.sort_unstable();
    }
    winners.into_iter().map(|w| w.1).collect()
}

#[cfg(any(test, kani))]
fn check_winners(fps: &[u64], keys: &[u64]) -> usize {
    let winners = read_winners(fps.len() as u64, fps, keys).unwrap();
    let mut seen = [false; 3];
    let mut previous = None;
    let mut count = 0;
    for _ in 0..keys.len() {
        let i = (0..keys.len())
            .filter(|&i| previous.is_none_or(|rank| keys[i] > rank))
            .min_by_key(|&i| keys[i])
            .unwrap();
        previous = Some(keys[i]);
        let class = fps[i] as usize;
        if !seen[class] {
            assert!(winners[count] as usize == i);
            count += 1;
            seen[class] = true;
        }
    }
    assert!(winners.len() == count);
    count
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn key_order() {
        let a: (u32, u32) = kani::any();
        let b: (u32, u32) = kani::any();
        let x = pack_key(a.0, a.1);
        let y = pack_key(b.0, b.1);
        assert!(x.cmp(&y) == a.cmp(&b));
        kani::cover!(x == y);
        kani::cover!(x > y && a.1 < b.1);
        kani::cover!(x < y && a.0 == b.0 && y == u64::MAX);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn first_per_class() {
        let n = kani::any::<usize>() % 5;
        let fps: [u64; 4] = kani::any();
        let keys: [u64; 4] = kani::any();
        for i in 0..n {
            kani::assume(fps[i] < 3);
            for j in 0..i {
                kani::assume(keys[j] != keys[i]);
            }
        }
        let winners = check_winners(&fps[..n], &keys[..n]);
        kani::cover!(n == 0);
        kani::cover!(n == 4 && winners == 1 && keys[3] == 0);
        kani::cover!(n == 4 && winners == 3 && keys[0] == u64::MAX);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn incomplete_candidates() {
        let n: u64 = kani::any();
        let f = kani::any::<usize>() % 5;
        let k = kani::any::<usize>() % 5;
        kani::assume(f as u64 != n || k as u64 != n);
        assert!(read_winners(n, &[0; 4][..f], &[0; 4][..k]).is_err());
        kani::cover!(n == 4 && f == 4 && k == 3);
        kani::cover!(n == 4 && k == 4 && f == 3);
        kani::cover!(n == u64::MAX && k == f);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn select_winners_empty_and_single() {
        assert!(select_winners(&[], &[]).is_empty());
        assert_eq!(select_winners(&[42], &[pack_key(0, 0)]), vec![0]);
    }

    #[test]
    fn select_winners_picks_earliest_parent_then_succ_and_orders_frontier() {
        // Simulated scrambled GPU warp arrival order:
        // - Orbit 100 reached by parent 5 succ 0 (idx 0) and parent 1 succ 2 (idx 1) -> idx 1 wins
        // - Orbit 200 reached by parent 0 succ 3 (idx 2) and parent 0 succ 1 (idx 3) -> idx 3 wins
        // - Orbit 300 reached by parent 2 succ 0 (idx 4) -> idx 4 wins
        let fps = [100, 100, 200, 200, 300];
        let keys = [
            pack_key(5, 0),
            pack_key(1, 2),
            pack_key(0, 3),
            pack_key(0, 1),
            pack_key(2, 0),
        ];
        // Ascending key order: (0,1)=idx 3, (1,2)=idx 1, (2,0)=idx 4
        assert_eq!(select_winners(&fps, &keys), vec![3, 1, 4]);
    }

    #[test]
    fn select_winners_parallel_sort_path_matches_sequential() {
        let orbits = (1 << 16) + 512;
        let n = orbits * 2;
        // Two parents per orbit colliding in reverse GPU order:
        // first half has higher parent_idx, second half has lower parent_idx.
        let mut fps = Vec::with_capacity(n);
        let mut keys = Vec::with_capacity(n);
        for i in 0..orbits {
            fps.push((i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            keys.push(pack_key((orbits + i) as u32, 0));
        }
        for i in 0..orbits {
            fps.push((i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            keys.push(pack_key(i as u32, 0));
        }
        let got = select_winners(&fps, &keys);
        assert_eq!(got.len(), orbits);
        // Winners must be indices orbits..n (the lower parent_idx entries), in exact order 0..orbits!
        let want: Vec<u32> = (orbits as u32..n as u32).collect();
        assert_eq!(got, want);
    }

    #[test]
    fn key_order_across_word_boundaries() {
        let values = [0, 1, i32::MAX as u32, 1 << 31, u32::MAX];
        let pairs = || values.into_iter().flat_map(|a| values.map(|b| (a, b)));
        for a in pairs() {
            for b in pairs() {
                assert_eq!(pack_key(a.0, a.1).cmp(&pack_key(b.0, b.1)), a.cmp(&b));
            }
        }
    }

    #[test]
    fn every_small_arrival_order_matches_serial_selection() {
        for n in 0..=4 {
            for f in 0..=4 {
                for k in 0..=4 {
                    assert_eq!(
                        read_winners(n, &[0; 4][..f], &[0; 4][..k]).is_ok(),
                        n == f as u64 && f == k
                    );
                }
            }
            for ranks in 0..4u64.pow(n as u32) {
                let keys: [u64; 4] = std::array::from_fn(|i| (ranks >> (2 * i)) & 3);
                let keys = &keys[..n as usize];
                if (0..keys.len()).any(|i| keys[..i].contains(&keys[i])) {
                    continue;
                }
                for labels in 0..3u64.pow(n as u32) {
                    let fps: [u64; 4] = std::array::from_fn(|i| labels / 3u64.pow(i as u32) % 3);
                    check_winners(&fps[..keys.len()], keys);
                }
            }
        }
        assert!(read_winners(u64::from(u32::MAX) + 1, &[], &[]).is_err());
    }

    #[test]
    fn parallel_sort_boundary_preserves_rank_and_drops_late_duplicates() {
        for n in [65_535u32, 65_536, 65_537] {
            let mut fps: Vec<_> = (0..n)
                .map(|i| u64::from(i).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                .collect();
            let keys: Vec<_> = (0..n).rev().map(|i| pack_key(i << 15, i)).collect();
            let mut expected: Vec<_> = (0..n).rev().collect();
            assert_eq!(read_winners(n.into(), &fps, &keys).unwrap(), expected);
            fps[0] = fps[n as usize - 1];
            expected.pop();
            assert_eq!(read_winners(n.into(), &fps, &keys).unwrap(), expected);
        }
    }

    use warpspec_abi::check_order::OtherSuccessor::{self, Failed, Pruned};
    use warpspec_abi::search_counts::{ExpansionDelta, VisitEnd};
    use warpspec_abi::{
        BuildOutcome::{self, *},
        FORK_SITE, FaultKind, PrunedCodes, StepEvent, decode_build, pack_build,
    };

    const LIMIT: u32 = 1 << 30;
    const CUT: u32 = 1 << 27;
    type Slot = (BuildOutcome, u32, Option<u32>, u32);

    #[derive(Default)]
    struct Batch {
        generated: [u64; 2],
        discarded: [u64; 2],
        inserted: u64,
        first: Option<OtherSuccessor>,
    }

    fn ordered_batch(declared: usize, events: &[(u32, u32, Slot)]) -> Option<Batch> {
        if events.len() != declared {
            return None;
        }
        let mut batch = Batch::default();
        let mut prune = None;
        let mut fault = None;
        for &(parent, i, (kind, count, tag, code)) in events {
            let rank = pack_key(parent, i);
            let b = decode_build(pack_build(kind, count));
            batch.generated[parent as usize] += u64::from(b.copies);
            if b.outcome == Disabled {
                if tag.is_some() || code != 0 {
                    return None;
                }
                continue;
            }
            let step = StepEvent::from_u32(tag?)?;
            match (b.stops_search(), b.outcome, step) {
                (false, Built, StepEvent::Kept) if code == 0 => batch.inserted += 1,
                (false, Constrained, StepEvent::Constrained) if code == 0 => {
                    batch.discarded[parent as usize] += u64::from(b.copies);
                }
                (false, Constrained, StepEvent::Pruned) if code >> 31 == 0 => {
                    PrunedCodes::CANONICAL.decode_pruned(code)?;
                    batch.discarded[parent as usize] += u64::from(b.copies);
                    if prune.is_none_or(|(at, _)| rank < at) {
                        prune = Some((rank, code));
                    }
                }
                (true, Overflow, StepEvent::Overflow) => {
                    assert_eq!(FaultKind::from_code(code)?.to_code(), code);
                    assert_eq!(b.overflow_site(rank + 1), rank + 1);
                }
                (true, _, StepEvent::Overflow) if code == 0 => {
                    assert_eq!(b.overflow_site(rank + 1), FORK_SITE);
                }
                _ => return None,
            }
            if (b.stops_search() || code == CUT) && fault.is_none_or(|at| rank < at) {
                fault = Some(rank);
            }
        }
        batch.first = OtherSuccessor::before(u64::MAX, prune, fault);
        Some(batch)
    }

    #[test]
    fn ordered_batches_match_parent_then_successor_order() {
        let cases = [
            (Built, 1, Some(0), 0),
            (Built, LIMIT - 1, Some(0), 0),
            (Disabled, LIMIT, None, 0),
            (Constrained, LIMIT - 1, Some(1), 0),
            (Constrained, 1, Some(3), 1),
            (Constrained, 1, Some(3), (1 << 28) | 1),
            (Constrained, 1, Some(3), CUT),
            (Built, 0, Some(2), 0),
            (Constrained, LIMIT, Some(2), 0),
            (Overflow, 0, Some(2), 2),
            (Overflow, 1, Some(2), 1),
        ];
        for n in 0..=3 {
            for mut choices in 0..(2 * cases.len()).pow(n) {
                let mut events = Vec::new();
                for i in 0..n {
                    events.push((choices as u32 & 1, i, cases[(choices / 2) % cases.len()]));
                    choices /= 2 * cases.len();
                }
                let batch = ordered_batch(events.len(), &events).unwrap();
                events.sort_by_key(|&(p, i, _)| (p, i));
                let mut expected = None;
                let mut copies = [0u128; 2];
                let mut pruned = [0u128; 2];
                let mut discoveries = 0u128;
                for (p, i, (kind, count, _, code)) in events {
                    if kind == Disabled {
                        continue;
                    }
                    let rank = u64::from(p) * (1 << 32) + u64::from(i);
                    let fork = count == 0 || count >= LIMIT;
                    let amount = if fork { 1 } else { u128::from(count) };
                    copies[p as usize] += amount;
                    if fork || kind == Overflow {
                        expected.get_or_insert(Failed(rank));
                    } else if kind == Constrained {
                        pruned[p as usize] += amount;
                        if code != 0 {
                            expected.get_or_insert(Pruned(rank, code));
                        }
                    } else {
                        discoveries += 1;
                    }
                }
                assert_eq!(batch.first, expected);
                assert_eq!(batch.generated.map(u128::from), copies);
                assert_eq!(batch.discarded.map(u128::from), pruned);
                let delta = ExpansionDelta::from_visit(
                    batch.generated.iter().sum(),
                    0,
                    batch.inserted,
                    VisitEnd::Settled,
                )
                .unwrap();
                assert_eq!(u128::from(delta.generated), copies.iter().sum::<u128>());
                assert_eq!(u128::from(delta.inserted), discoveries);
                assert_eq!(delta.inserted, delta.enqueued);
            }
        }
    }

    #[test]
    fn incomplete_or_invalid_event_streams_cannot_pass() {
        let kept = (Built, 1, Some(0), 0);
        for n in 1..=3 {
            let mut events: Vec<_> = (0..n).map(|i| (i % 2, i, kept)).collect();
            let n = events.len();
            assert!(ordered_batch(n, &events).unwrap().first.is_none());
            assert!(ordered_batch(n, &events[..n - 1]).is_none());
            assert!(ordered_batch(n - 1, &events).is_none());
            for i in 0..n {
                for bad in [
                    (Built, 1, None, 0),
                    (Built, 1, Some(4), 0),
                    (Disabled, 1, Some(0), 0),
                    (Built, 1, Some(0), 1),
                    (Built, LIMIT, Some(0), 0),
                    (Constrained, 1, Some(1), 1),
                    (Overflow, 1, Some(2), 129),
                    (Constrained, 1, Some(3), 0),
                    (Constrained, 1, Some(3), CUT | 1),
                    (Constrained, 1, Some(3), 1 << 31),
                ] {
                    events[i].2 = bad;
                    assert!(ordered_batch(n, &events).is_none());
                }
                events[i].2 = kept;
            }
        }
    }
}
