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
}
