//! Rechecking a lasso on the recorded graph before it is reported

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use warpspec_lir::meta::{Check, Fair};

use crate::error::LiveError;
use crate::live::LiveDevice;
use crate::live::product::State;

fn bit(words: &[u64], atom: u32) -> bool {
    words[atom as usize / 64] >> (atom % 64) & 1 != 0
}

fn state_ok(chk: &Check, sbits: &HashMap<u32, Cow<'_, [u64]>>, q: usize, s: u32) -> bool {
    let Some(bits) = sbits.get(&s) else {
        return false;
    };
    chk.nodes[q]
        .lits
        .iter()
        .all(|&l| l & 2 != 0 || bit(bits, l >> 2) == (l & 1 != 0))
}

fn step_ok(chk: &Check, q: usize, ebits: &[u64]) -> bool {
    chk.nodes[q]
        .lits
        .iter()
        .all(|&l| l & 2 == 0 || bit(ebits, l >> 2) == (l & 1 != 0))
}

/// Validates a lasso of product cells against the recorded graph in a single streaming pass
/// over the relevant BFS levels with O(|lasso| + |fair|) memory (retaining no edge arrays).
pub(super) fn validate_lasso<D: LiveDevice>(
    run: &State<D>,
    chk: &Check,
    fair: &[Fair],
    stem: &[u32],
    cycle: &[u32],
) -> Result<Result<(), String>, LiveError> {
    let k = chk.nodes.len() as u32;
    let split = |v: u32| (v / k, (v % k) as usize);
    let Some(&first) = stem.first() else {
        return Ok(Err("the stem is empty".into()));
    };
    if stem.last() != cycle.first() || cycle.first() != cycle.last() || cycle.len() < 2 {
        return Ok(Err(format!(
            "the cycle does not close at the stem's end: stem {stem:?}, cycle {cycle:?}"
        )));
    }

    let sw = run.live.state_words();
    let ew = run.live.step_words();
    let states: HashSet<u32> = stem.iter().chain(cycle).map(|&v| v / k).collect();
    let mut sbits: HashMap<u32, Cow<'_, [u64]>> = HashMap::with_capacity(states.len());
    for &s in &states {
        sbits.insert(s, run.dev.read_state_bits(s, sw)?);
    }

    let (s0, q0) = split(first);
    if s0 >= run.n_init || !chk.nodes[q0].init || !state_ok(chk, &sbits, q0, s0) {
        return Ok(Err(format!(
            "the stem starts at cell {first} (state {s0}, node {q0}), not an initial one"
        )));
    }

    // Group each lasso transition `(a -> b)` by `(s, t)` after checking tableau successor and
    // target-state literals; any step failing those cannot be backed by any graph edge.
    struct StepReq {
        idx: usize,
        q: usize,
        in_cycle: bool,
    }
    let stem_steps = stem.windows(2).map(|w| (w[0], w[1], false));
    let cycle_steps = cycle.windows(2).map(|w| (w[0], w[1], true));
    let all_steps: Vec<(u32, u32, bool)> = stem_steps.chain(cycle_steps).collect();
    let mut by_pair: HashMap<(u32, u32), Vec<StepReq>> = HashMap::with_capacity(all_steps.len());
    let mut wanted_sources: HashSet<u32> = HashSet::with_capacity(all_steps.len());
    for (idx, &(a, b, in_cycle)) in all_steps.iter().enumerate() {
        let ((s, q), (t, q2)) = (split(a), split(b));
        if !chk.nodes[q].succ.contains(&(q2 as u32)) || !state_ok(chk, &sbits, q2, t) {
            return Ok(Err(format!("no product edge from cell {a} to cell {b}")));
        }
        wanted_sources.insert(s);
        by_pair
            .entry((s, t))
            .or_default()
            .push(StepReq { idx, q, in_cycle });
    }

    let ring = &cycle[..cycle.len() - 1];
    // Pre-compute which fairness constraints are already satisfied by the cycle's state bits
    // so edge streaming skips reading step bits once transitions and remaining constraints hold.
    let mut fair_ok: Vec<bool> = fair
        .iter()
        .map(|f| {
            let mut enabled = ring
                .iter()
                .map(|&v| sbits.get(&split(v).0).is_some_and(|b| bit(b, f.enabled)));
            if f.strong {
                !enabled.any(|x| x)
            } else {
                enabled.any(|x| !x)
            }
        })
        .collect();

    let mut step_matched = vec![false; all_steps.len()];

    let mut check_edge = |e: u64, s: u32, t: u32| -> Result<(), LiveError> {
        let Some(reqs) = by_pair.get(&(s, t)) else {
            return Ok(());
        };
        let needs_any = reqs
            .iter()
            .any(|r| !step_matched[r.idx] || (r.in_cycle && fair_ok.iter().any(|&ok| !ok)));
        if !needs_any {
            return Ok(());
        }
        let eb = run.dev.read_step_bits(e, ew)?;
        for r in reqs {
            if step_ok(chk, r.q, &eb) {
                step_matched[r.idx] = true;
                if r.in_cycle {
                    for (j, f) in fair.iter().enumerate() {
                        if !fair_ok[j] && bit(&eb, f.step) {
                            fair_ok[j] = true;
                        }
                    }
                }
            }
        }
        Ok(())
    };

    // Check stuttering edges `(s -> s)` for states on the lasso.
    for &s in &states {
        check_edge(u64::from(s), s, s)?;
    }

    // Stream real edges only from BFS levels containing lasso source states.
    let n = u64::from(run.n);
    let mut levels: Vec<usize> = wanted_sources
        .iter()
        .filter_map(|&s| {
            // `run.levels` partitions recorded state ids into contiguous sorted ranges.
            let idx = run.levels.partition_point(|l| l.states.1 <= s);
            run.levels
                .get(idx)
                .is_some_and(|l| (l.states.0..l.states.1).contains(&s))
                .then_some(idx)
        })
        .collect();
    levels.sort_unstable();
    levels.dedup();
    for l in levels {
        let band = run.levels[l];
        let (lo, hi) = (n + u64::from(band.edges.0), n + u64::from(band.edges.1));
        run.dev.scan_edges(lo, hi, &mut check_edge)?;
    }

    for (idx, &(a, b, _)) in all_steps.iter().enumerate() {
        if !step_matched[idx] {
            return Ok(Err(format!("no product edge from cell {a} to cell {b}")));
        }
    }

    for (i, set) in chk.accept.iter().enumerate() {
        if !ring.iter().any(|&v| set.contains(&(split(v).1 as u32))) {
            return Ok(Err(format!("the cycle misses acceptance set {i}")));
        }
    }
    for (j, f) in fair.iter().enumerate() {
        if !fair_ok[j] {
            return Ok(Err(format!(
                "the cycle is unfair to constraint {j} ({})",
                if f.strong { "SF" } else { "WF" }
            )));
        }
    }
    Ok(Ok(()))
}
