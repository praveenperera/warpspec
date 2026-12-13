//! Fallible Java object sorting. Comparison direction determines which TLC error escapes
use super::{Ordering, R};

/// Shorter arrays use one run extended by binary insertion
const MIN_MERGE: usize = 32;
const GALLOP: usize = 7;

pub(super) fn java_sort(
    a: &mut [usize],
    cmp: &mut impl FnMut(usize, usize) -> R<Ordering>,
) -> R<()> {
    let mut min = a.len();
    let mut round = 0;
    while min >= MIN_MERGE {
        round |= min & 1;
        min >>= 1;
    }
    min += round;
    let mut runs = Vec::<(usize, usize)>::new();
    let mut pos = 0;
    let mut threshold = GALLOP;
    while pos < a.len() {
        let len = extend(&mut a[pos..], min, cmp)?;
        runs.push((pos, len));
        pos += len;
        // collapse before forcing the remaining merges, even on the final run
        for force in [false, true] {
            if force && pos < a.len() {
                break;
            }
            while runs.len() > 1 {
                let mut n = runs.len() - 2;
                let len = |i: usize| runs[i].1;
                if force
                    || (n > 0 && len(n - 1) <= len(n) + len(n + 1))
                    || (n > 1 && len(n - 2) <= len(n - 1) + len(n))
                {
                    if n > 0 && len(n - 1) < len(n + 1) {
                        n -= 1
                    }
                } else if len(n) > len(n + 1) {
                    break;
                }
                let (base, left) = runs[n];
                let right = runs.remove(n + 1).1;
                runs[n].1 += right;
                merge(&mut a[base..base + left + right], left, &mut threshold, cmp)?;
            }
        }
    }
    Ok(())
}

fn extend(
    a: &mut [usize],
    min: usize,
    cmp: &mut impl FnMut(usize, usize) -> R<Ordering>,
) -> R<usize> {
    let n = a.len();
    if n < 2 {
        return Ok(n);
    }
    // TimSort.countRunAndMakeAscending
    let mut run = 2;
    if cmp(a[1], a[0])?.is_lt() {
        while run < n && cmp(a[run], a[run - 1])?.is_lt() {
            run += 1;
        }
        a[..run].reverse();
    } else {
        while run < n && cmp(a[run], a[run - 1])?.is_ge() {
            run += 1;
        }
    }
    let n = run.max(min.min(n));
    // TimSort.binarySort
    for start in run..n {
        let pivot = a[start];
        let (mut left, mut right) = (0, start);
        while left < right {
            let mid = (left + right) / 2;
            if cmp(pivot, a[mid])?.is_lt() {
                right = mid;
            } else {
                left = mid + 1;
            }
        }
        a.copy_within(left..start, left + 1);
        a[left] = pivot;
    }
    Ok(n)
}

/// Find the lower or upper bound from the end nearest the current merge cursor
fn bound(
    a: &[usize],
    key: usize,
    upper: bool,
    back: bool,
    cmp: &mut impl FnMut(usize, usize) -> R<Ordering>,
) -> R<usize> {
    let mut before = |i: usize| cmp(key, a[i]).map(|o| o.is_gt() || (upper && o.is_eq()));
    let (mut lo, mut hi) = (0, a.len());
    let mut step = 0;
    while step < a.len() {
        let i = if back { a.len() - 1 - step } else { step };
        let left = before(i)?;
        if left {
            lo = i + 1
        } else {
            hi = i
        }
        if left == back {
            break;
        }
        step = step * 2 + 1;
    }
    while lo < hi {
        let mid = (lo + hi) / 2;
        if before(mid)? { lo = mid + 1 } else { hi = mid }
    }
    Ok(lo)
}

/// Consume a prefix in mergeLo or a suffix in mergeHi, preserving stable order
fn take(src: &mut &[usize], dst: &mut [usize], cursor: &mut usize, n: usize, back: bool) {
    if back {
        let (rest, chunk) = src.split_at(src.len() - n);
        dst[*cursor - n..*cursor].copy_from_slice(chunk);
        *cursor -= n;
        *src = rest;
    } else {
        let (chunk, rest) = src.split_at(n);
        dst[*cursor..*cursor + n].copy_from_slice(chunk);
        *cursor += n;
        *src = rest;
    }
}

fn merge(
    a: &mut [usize],
    mid: usize,
    threshold: &mut usize,
    cmp: &mut impl FnMut(usize, usize) -> R<Ordering>,
) -> R<()> {
    let start = bound(&a[..mid], a[mid], true, false, cmp)?;
    if start == mid {
        return Ok(());
    }
    let end = mid + bound(&a[mid..], a[mid - 1], false, true, cmp)?;
    if end == mid {
        return Ok(());
    }
    let dst = &mut a[start..end];
    let copy = dst.to_vec();
    let (mut l, mut r) = copy.split_at(mid - start);
    let back = l.len() > r.len();
    let mut cursor = if back { dst.len() } else { 0 };
    let head = |xs: &[usize]| xs[if back { xs.len() - 1 } else { 0 }];
    let done =
        |l: &[usize], r: &[usize]| l.len() <= usize::from(!back) || r.len() <= usize::from(back);
    // trimming establishes the first winner and reserves the opposite endpoint
    take(
        if back { &mut l } else { &mut r },
        dst,
        &mut cursor,
        1,
        back,
    );
    let mut limit = *threshold;
    'merge: while !done(l, r) {
        let mut wins = [0; 2];
        loop {
            let right = cmp(head(r), head(l))?.is_lt() != back;
            take(
                if right { &mut r } else { &mut l },
                dst,
                &mut cursor,
                1,
                back,
            );
            if done(l, r) {
                break 'merge;
            }
            wins[usize::from(!right)] = 0;
            wins[usize::from(right)] += 1;
            if wins[usize::from(right)] >= limit {
                break;
            }
        }
        loop {
            let k = bound(l, head(r), true, back, cmp)?;
            let nl = if back { l.len() - k } else { k };
            take(&mut l, dst, &mut cursor, nl, back);
            if done(l, r) {
                break 'merge;
            }
            take(&mut r, dst, &mut cursor, 1, back);
            if done(l, r) {
                break 'merge;
            }
            let k = bound(r, head(l), false, back, cmp)?;
            let nr = if back { r.len() - k } else { k };
            take(&mut r, dst, &mut cursor, nr, back);
            if done(l, r) {
                break 'merge;
            }
            take(&mut l, dst, &mut cursor, 1, back);
            if done(l, r) {
                break 'merge;
            }
            limit = limit.saturating_sub(1);
            if nl < GALLOP && nr < GALLOP {
                limit += 2;
                break;
            }
        }
    }
    *threshold = limit.max(1);
    let (nl, nr) = (l.len(), r.len());
    if back {
        take(&mut l, dst, &mut cursor, nl, true)
    }
    take(&mut r, dst, &mut cursor, nr, back);
    if !back {
        take(&mut l, dst, &mut cursor, nl, false)
    }
    Ok(())
}
