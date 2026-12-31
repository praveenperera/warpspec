//! The order VectorClocks' `CausalOrder` gives a log, as TLC's Java computes it
//! (`tlc2.overrides.VectorClocks.causalOrder`), apart from the values: each line is reduced
//! to its host, its own time and its vector clock, by host index
//!
//! The Java sorts each host's lines by their own time, links each line to the line of
//! another host its clock last heard from, and then, pass after pass, takes the head of each
//! host's list that waits on no other line. It visits the hosts in the order of a Java hash
//! map keyed by TLC values, whose hash codes come from the fingerprint polynomial `-fp`
//! picks, at random where it is not given: the order follows that polynomial's where it is
//! known, and is given otherwise only where every polynomial's agrees

use crate::fp64::{Fp64, Key, POLYS, compute_if_absent_order};

/// One line of the log
#[derive(Clone, Debug)]
pub struct Line {
    /// The host that logged it, an index below the number of hosts
    pub host: usize,
    /// Its clock's time at its own host
    pub time: i64,
    /// Its clock's time at each host its domain lists, in any order
    pub clock: Vec<(usize, i64)>,
}

/// The indices of `lines` in the order TLC's `CausalOrder` gives them, where `hosts` are the
/// hosts in the order the log first names them, each line's host an index into them, and
/// `fp` is TLC's `-fp` where it is known; or why TLC's order is not known: the Java fails, or
/// returns fewer lines than it was given, or the order depends on a polynomial not given
pub fn causal_order(
    lines: &[Line],
    hosts: &[Key<'_>],
    fp: Option<usize>,
) -> Result<Vec<usize>, String> {
    // the orders TLC's hash map may visit the hosts in
    let mut orders: Vec<Vec<usize>> = Vec::new();
    let polys = match fp {
        Some(i) if i < POLYS.len() => i..i + 1,
        Some(i) => return Err(format!("under -fp {i}, which names no polynomial")),
        None => 0..POLYS.len(),
    };
    for i in polys {
        let f = Fp64::new(i).expect("an index below POLYS.len()");
        let hashes: Vec<i32> = hosts.iter().map(|&k| f.hash_code(k)).collect();
        let order = compute_if_absent_order(&hashes).ok_or_else(|| {
            format!(
                "with {} hosts, more than the 12 TLC's hash map holds before it grows, which this does not follow",
                hosts.len()
            )
        })?;
        if !orders.contains(&order) {
            orders.push(order);
        }
    }
    let hosts = hosts.len();
    // A) each host's lines, in the log's order, sorted stably by their own time as Java's
    // `List.sort` does
    let mut lists: Vec<Vec<usize>> = vec![Vec::new(); hosts];
    for (i, l) in lines.iter().enumerate() {
        let list = lists
            .get_mut(l.host)
            .ok_or_else(|| format!("with a line of host {} past the {hosts} hosts", l.host))?;
        list.push(i);
    }
    for list in &mut lists {
        list.sort_by_key(|&i| lines[i].time);
    }
    // B) each line's parents: for each host its clock knows a later time of than the lines
    // before it on its own host, the line of that host at that time
    let mut children = vec![Vec::new(); lines.len()];
    let mut waiting = vec![0; lines.len()];
    for (host, list) in lists.iter().enumerate() {
        let mut global = vec![0i64; hosts];
        for &i in list {
            global[host] = lines[i].time;
            for &(other, time) in &lines[i].clock {
                let Some(known) = global.get_mut(other) else {
                    return Err(format!(
                        "with a clock naming host {other}, which logged no line, where the Java fails"
                    ));
                };
                if *known < time {
                    *known = time;
                    // the Java casts the time to an int and takes the line at time - 1
                    let parent = usize::try_from(time - 1)
                        .ok()
                        .and_then(|idx| lists[other].get(idx))
                        .ok_or_else(|| {
                            format!(
                                "with a clock time {time} past the lines of its host, where the Java fails"
                            )
                        })?;
                    // Each line is visited once, so duplicate links to it are adjacent.
                    if children[*parent].last() != Some(&i) {
                        children[*parent].push(i);
                        waiting[i] += 1;
                    }
                }
            }
        }
    }
    let mut first: Option<Vec<usize>> = None;
    for order in &orders {
        let sorted = take_roots(&lists, &children, waiting.clone(), order);
        if sorted.len() != lines.len() {
            return Err(
                "of a log whose clocks link its lines in a cycle, where the Java returns fewer lines than it was given".to_string(),
            );
        }
        match &first {
            None => first = Some(sorted),
            Some(f) if *f != sorted => {
                return Err(
                    "of a log of concurrent lines whose order follows the order TLC's hash map visits the hosts in, which the fingerprint polynomial TLC picks at random for each run decides (warpspec tlc -fp N fixes it)".to_string(),
                );
            }
            Some(_) => {}
        }
    }
    Ok(first.unwrap_or_default())
}

/// C) Visit hosts in Java order, taking at most one ready line per host per pass.
/// A pass that makes no progress leaves a cycle.
fn take_roots(
    lists: &[Vec<usize>],
    children: &[Vec<usize>],
    mut waiting: Vec<usize>,
    order: &[usize],
) -> Vec<usize> {
    let n = waiting.len();
    let mut heads = vec![0usize; lists.len()];
    let mut sorted = Vec::with_capacity(n);
    while sorted.len() < n {
        let before = sorted.len();
        for &h in order {
            let Some(&i) = lists[h].get(heads[h]) else {
                continue;
            };
            if waiting[i] == 0 {
                heads[h] += 1;
                sorted.push(i);
                for &c in &children[i] {
                    waiting[c] -= 1;
                }
            }
        }
        if sorted.len() == before {
            break;
        }
    }
    sorted
}

#[cfg(test)]
mod tests {
    use super::*;

    fn line(host: usize, clock: &[(usize, i64)]) -> Line {
        let time = clock.iter().find(|(h, _)| *h == host).map_or(0, |c| c.1);
        Line {
            host,
            time,
            clock: clock.to_vec(),
        }
    }

    const TWO: [Key<'static>; 2] = [Key::Str("0"), Key::Str("1")];

    #[test]
    fn a_message_comes_after_its_send_whatever_the_log_order() {
        // host 1 receives what host 0 sent at its time 1, logged first
        let lines = [line(1, &[(0, 1), (1, 1)]), line(0, &[(0, 1)])];
        assert_eq!(causal_order(&lines, &TWO, None), Ok(vec![1, 0]));
    }

    #[test]
    fn mutual_dependencies_stop_without_a_partial_order() {
        let lines = [line(0, &[(0, 1), (1, 1)]), line(1, &[(0, 1), (1, 1)])];
        let error = causal_order(&lines, &TWO, None).unwrap_err();
        assert!(error.contains("cycle"), "{error}");
    }

    #[test]
    fn concurrent_lines_follow_the_polynomial_given() {
        // neither line knows of the other, so the host the hash map lists first goes first
        let lines = [line(0, &[(0, 1)]), line(1, &[(1, 1)])];
        let err = causal_order(&lines, &TWO, None).unwrap_err();
        assert!(err.contains("-fp N fixes it"), "{err}");
        let orders: Vec<_> = (0..POLYS.len())
            .map(|i| causal_order(&lines, &TWO, Some(i)).expect("one order"))
            .collect();
        assert!(orders.contains(&vec![0, 1]) && orders.contains(&vec![1, 0]));
    }

    #[test]
    fn a_time_past_the_hosts_lines_is_refused() {
        let lines = [line(0, &[(0, 1), (1, 3)]), line(1, &[(1, 1)])];
        let err = causal_order(&lines, &TWO, Some(0)).unwrap_err();
        assert!(err.contains("past the lines"), "{err}");
    }
}
