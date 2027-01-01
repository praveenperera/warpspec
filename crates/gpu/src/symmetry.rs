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

#[cfg(not(kani))]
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
    sort(&mut entries, |e| e.0);
    entries.dedup_by_key(|e| e.0);

    // Order the surviving winners by key so the next frontier keeps exact 1-worker BFS order.
    let mut winners: Vec<(u64, u32)> = entries.into_iter().map(|e| (e.1, e.2)).collect();
    sort(&mut winners, |w| w.0);
    winners.into_iter().map(|w| w.1).collect()
}

/// The length from which [`sort`] uses every core
const PARALLEL_FROM: usize = 1 << 16;

/// Sorts `v`, whose order `top` gives the leading part of
#[cfg(not(kani))]
fn sort<T: Copy + Ord + Send + Sync + Default>(v: &mut Vec<T>, top: impl Fn(&T) -> u64 + Sync) {
    if v.len() < PARALLEL_FROM {
        v.sort_unstable();
        return;
    }
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    par_sort(v, top, threads);
}

/// The same order below [`PARALLEL_FROM`]. Kani compiles no threads, and its bounds do not reach
/// through the standard library's sort, which the proofs take as correct
#[cfg(kani)]
fn sort<T: Ord>(v: &mut [T], _top: impl Fn(&T) -> u64) {
    assert!(v.len() < PARALLEL_FROM);
    for end in 1..v.len() {
        let mut i = end;
        while i > 0 && v[i] < v[i - 1] {
            v.swap(i, i - 1);
            i -= 1;
        }
    }
}

#[cfg(any(test, kani))]
mod test_support {
    use super::read_winners;

    /// Asserts that [`read_winners`] keeps the candidate of least key in each class, in key order,
    /// for distinct keys, and returns how many it kept
    pub(super) fn check_winners<const N: usize>(fps: [u64; N], keys: [u64; N]) -> usize {
        let mut least = [true; N];
        let mut classes = 0;
        for i in 0..N {
            for j in 0..N {
                least[i] &= fps[j] != fps[i] || keys[i] <= keys[j];
            }
            classes += usize::from(least[i]);
        }
        let winners = read_winners(N as u64, &fps, &keys).unwrap();
        assert!(winners.len() == classes);
        let mut previous = None;
        for &i in &winners {
            let i = i as usize;
            assert!(least[i] && previous.is_none_or(|key| key < keys[i]));
            previous = Some(keys[i]);
        }
        classes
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

    /// Any `N` candidates of classes 0..3 with distinct keys
    fn candidates<const N: usize>() -> ([u64; N], [u64; N]) {
        let fps: [u64; N] = kani::any();
        let keys: [u64; N] = kani::any();
        for i in 0..N {
            kani::assume(fps[i] < 3);
            for j in 0..i {
                kani::assume(keys[j] != keys[i]);
            }
        }
        (fps, keys)
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn first_of_up_to_two() {
        assert!(check_winners([], []) == 0);
        let (fps, keys) = candidates::<1>();
        assert!(check_winners(fps, keys) == 1);
        let (fps, keys) = candidates::<2>();
        let winners = check_winners(fps, keys);
        kani::cover!(winners == 1 && keys[1] == 0);
        kani::cover!(winners == 2 && keys[0] == u64::MAX);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn first_of_three() {
        let (fps, keys) = candidates::<3>();
        let winners = check_winners(fps, keys);
        kani::cover!(winners == 1 && keys[2] == 0);
        kani::cover!(winners == 3 && keys[0] == u64::MAX);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn first_of_four() {
        let (fps, keys) = candidates::<4>();
        let winners = check_winners(fps, keys);
        kani::cover!(winners == 1 && keys[3] == 0);
        kani::cover!(winners == 3 && keys[0] == u64::MAX);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn incomplete_candidates() {
        for f in 0..=4 {
            for k in 0..=4 {
                let n: u64 = kani::any();
                kani::assume(f as u64 != n || k as u64 != n);
                assert!(read_winners(n, &[0; 4][..f], &[0; 4][..k]).is_err());
                kani::cover!(n == 4 && f == 4 && k == 3);
                kani::cover!(n == 4 && k == 4 && f == 3);
                kani::cover!(n == u64::MAX && k == f);
            }
        }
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
    fn every_small_arrival_order_keeps_the_first_of_each_class() {
        for n in 0..=4 {
            for f in 0..=4 {
                for k in 0..=4 {
                    assert_eq!(
                        read_winners(n, &[0; 4][..f], &[0; 4][..k]).is_ok(),
                        n == f as u64 && f == k
                    );
                }
            }
        }
        assert!(read_winners(u64::from(u32::MAX) + 1, &[], &[]).is_err());
        assert_eq!(check_arrivals::<0>(), 1);
        assert_eq!(check_arrivals::<1>(), 4 * 3);
        assert_eq!(check_arrivals::<2>(), 4 * 3 * 9);
        assert_eq!(check_arrivals::<3>(), 4 * 3 * 2 * 27);
        assert_eq!(check_arrivals::<4>(), 4 * 3 * 2 * 81);
    }

    /// Checks `N` candidates for every choice of distinct keys 0..4 and classes 0..3, and returns
    /// how many choices there are
    fn check_arrivals<const N: usize>() -> usize {
        let digits = |of: usize, base: usize| {
            std::array::from_fn(|i| (of / base.pow(i as u32) % base) as u64)
        };
        let mut checked = 0;
        for ranks in 0..4usize.pow(N as u32) {
            let keys: [u64; N] = digits(ranks, 4);
            if (0..N).any(|i| keys[..i].contains(&keys[i])) {
                continue;
            }
            for labels in 0..3usize.pow(N as u32) {
                check_winners(digits(labels, 3), keys);
                checked += 1;
            }
        }
        checked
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
