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
mod test_support {
    use super::read_winners;

    /// Compares [`read_winners`] with a serial scan in key order, for classes 0..3 and distinct
    /// keys, and returns how many it kept
    pub(super) fn check_winners(fps: &[u64], keys: &[u64]) -> usize {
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
}

#[cfg(kani)]
mod kani_proofs {
    use super::test_support::check_winners;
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
    use super::test_support::check_winners;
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
}
