//! The level loop of a plain search under `SYMMETRY` or `VIEW`, where states that share a key
//! can differ in their successors, invariants and counts: of each class the search keeps the
//! state one worker meets first.
//!
//! Init is seeded on one thread in Init's order. Every later level expands its parents in
//! spans against a table no kernel writes meanwhile, picks each new key's first candidate by
//! `(parent, successor)` ([`crate::symmetry::read_winners`]), and commits those in that order.

use std::time::Instant;

use warpspec_lir::meta::{InitCutoff, ModelMeta, Stop, first_failure};

use super::growth::Recovery;
use super::run::Run;
use super::{BfsDevice, PlainConfig, PlainOutcome};
use crate::Totals;
use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL, span_full};
use crate::symmetry::read_winners;

/// Searches `meta` on `dev`, starting over from Init when a frontier loses states.
pub(super) fn search<D: BfsDevice>(
    dev: &D,
    meta: &ModelMeta,
    cfg: &PlainConfig,
    t_setup: Instant,
) -> Result<PlainOutcome, D::Error> {
    let (mut run, mut state) = Run::open(dev, meta, cfg, t_setup)?;
    let mut phase = Phase::Seed;
    loop {
        let end = match phase {
            Phase::Seed => seed(&mut run, &mut state)?,
            Phase::Expand(level) => expand(&mut run, &mut state, level)?,
        };
        let (totals, failures) = match end {
            LevelEnd::Next(next) => {
                phase = next;
                continue;
            }
            LevelEnd::InitView(totals, cut) => {
                return Ok(run.finish(totals, Some(Stop::init_view(cut))));
            }
            LevelEnd::Last(totals, failures) => (totals, failures),
        };
        match run.buffers.after_errors(failures.err) {
            Recovery::Restart => {
                if let Some(fresh) = run.restart(state)? {
                    state = fresh;
                    phase = Phase::Seed;
                    continue;
                }
            }
            // a phase ends on a full table only once it cannot grow
            Recovery::Refill | Recovery::None => {}
        }
        let stop = run.stop(totals.depth, failures.err, failures.inv)?;
        return Ok(run.finish(totals, stop));
    }
}

/// What the search runs next.
enum Phase {
    /// Init, whose counts the device starts afresh.
    Seed,
    Expand(Level),
}

/// A level to expand: `parents` states in `front[totals.depth % 2]`, and the search's counts
/// once it held them.
struct Level {
    totals: Totals,
    parents: u64,
}

/// How a phase ended.
enum LevelEnd {
    Next(Phase),
    /// The VIEW fails on an initial state, so TLC checks Init and stops.
    InitView(Totals, InitCutoff),
    /// No level follows: the queue drained, or the level stopped on these failures.
    Last(Totals, Failures),
}

/// The error bits and the lowest failure code a level has met. A retry adds to them, so what
/// stopped an earlier attempt stays.
#[derive(Clone, Copy, Debug, Default)]
struct Failures {
    err: u64,
    inv: u32,
}

impl Failures {
    fn add(&mut self, err: u64, inv: u32) {
        self.err |= err;
        self.inv = first_failure(self.inv, inv);
    }
}

/// Inserts Init's states in Init's order.
fn seed<D: BfsDevice>(run: &mut Run<'_, D>, state: &mut D::State) -> Result<LevelEnd, D::Error> {
    let since = Instant::now();
    let (dev, meta) = (run.dev, run.meta);
    let batch = dev.submit_batch(
        state,
        0,
        1,
        meta.init_states() as u64,
        true,
        run.buffers.grow_at(),
        run.buffers.front_at(),
    )?;
    run.gpu_s += dev.wait_batch(batch)?;
    let c = dev.read_control(state)?;
    let st = dev.read_stats(state)?;
    if run.cfg.levels && run.cfg.log_post_level {
        run.level(c.depth, c.n, since);
    }

    let totals = Totals {
        init: c.n,
        // the seed kernel counts no generated states; Init's count comes from the model
        gen_all: st.gen_all.saturating_add(meta.init_generated),
        gen_in: st.gen_in,
        distinct: st.added,
        depth: c.depth,
        widest: c.widest,
    };
    if st.err == 0 && meta.view_init_error {
        let cut = InitCutoff {
            generated: meta.init_generated,
            distinct: st.added,
        };
        return Ok(LevelEnd::InitView(totals, cut));
    }
    match run.buffers.after_errors(st.err) {
        Recovery::Refill => {
            if run.grow_table(state, st.added, true)? {
                dev.resume(state, &c, true)?;
                return Ok(LevelEnd::Next(Phase::Seed));
            }
        }
        // the search starts over, or ends on these failures
        Recovery::Restart | Recovery::None => {}
    }
    if st.err == 0 && c.n != 0 {
        let parents = c.n;
        return Ok(LevelEnd::Next(Phase::Expand(Level { totals, parents })));
    }
    let failures = Failures {
        err: st.err,
        inv: st.inv,
    };
    Ok(LevelEnd::Last(totals, failures))
}

/// Expands a level in spans of its parents, committing each span's winners before the next.
fn expand<D: BfsDevice>(
    run: &mut Run<'_, D>,
    state: &mut D::State,
    Level {
        mut totals,
        parents,
    }: Level,
) -> Result<LevelEnd, D::Error> {
    let dev = run.dev;
    let depth = totals.depth;
    let cur = (depth % 2) as usize;
    if totals.distinct >= run.buffers.grow_at() {
        run.grow_table(state, totals.distinct, false)?;
    }
    if parents >= run.buffers.front_at() {
        run.grow_frontier(state, cur, parents)?;
    }
    if let Some(hook) = run.cfg.progress {
        hook(depth, totals.gen_all, totals.distinct, parents);
    }

    let since = Instant::now();
    let mut failures = Failures::default();
    let mut kept = 0u64;
    let mut done = 0u64;
    let mut span = parents.min(u64::from(u32::MAX));
    while done < parents {
        let count = span.min(parents - done);
        let exp = dev.sym_expand_span(state, cur, done, count)?;
        run.gpu_s += exp.gpu_s_nanos as f64 * 1e-9;
        let cap = dev.sym_cand_cap(state).min(u64::from(u32::MAX));
        let full = span_full(exp.err, exp.n_cand, cap);
        if full != 0 && count > 1 {
            // staging has changed neither the table nor the frontier
            span = count / 2;
            continue;
        }
        totals.gen_all = totals.gen_all.saturating_add(exp.gen_all);
        totals.gen_in = totals.gen_in.saturating_add(exp.gen_in);
        if full != 0 {
            // a partial expansion cannot establish a violation
            failures.add(full, 0);
            break;
        }
        if exp.n_cand != 0 {
            let (fps, keys) = dev.sym_read_candidates(state, exp.n_cand)?;
            let winners = read_winners(exp.n_cand, &fps, &keys).map_err(D::stopped_error)?;
            let committed = commit(run, state, 1 - cur, kept, &winners, &mut totals.distinct)?;
            kept += winners.len() as u64;
            if committed.err & ERR_TABLE_FULL != 0 {
                // later spans could hold another member of a dropped class, and a failure of
                // this expansion has no order against the partial commit's
                if exp.err == 0 {
                    failures.add(committed.err, committed.inv);
                } else {
                    failures.add(ERR_TABLE_FULL, 0);
                }
                break;
            }
            failures.add(committed.err, committed.inv);
            if kept > run.buffers.frontier() {
                failures.add(ERR_FRONTIER_FULL, 0);
            }
        }
        failures.add(exp.err, exp.inv);
        // spans are in parent order, so nothing later can precede a failure found here
        if failures.err != 0 {
            break;
        }
        done += count;
    }

    if run.cfg.levels {
        if run.cfg.log_post_level {
            run.level(depth + 1, kept, since);
        } else {
            run.level(depth, parents, since);
        }
    }
    if failures.err != 0 || kept == 0 {
        return Ok(LevelEnd::Last(totals, failures));
    }
    totals.depth = depth + 1;
    totals.widest = totals.widest.max(kept);
    let parents = kept;
    Ok(LevelEnd::Next(Phase::Expand(Level { totals, parents })))
}

/// Inserts `winners` and stores them at `front[next][base..]`, adding the new ones to
/// `distinct`. A commit the table had no room for runs again in a larger one, which skips the
/// winners already inserted.
fn commit<D: BfsDevice>(
    run: &mut Run<'_, D>,
    state: &mut D::State,
    next: usize,
    base: u64,
    winners: &[u32],
    distinct: &mut u64,
) -> Result<Failures, D::Error> {
    while *distinct + winners.len() as u64 >= run.buffers.grow_at() {
        run.grow_table(state, *distinct, false)?;
    }
    let mut failures = Failures::default();
    loop {
        let c = run.dev.sym_commit_winners(state, next, base, winners)?;
        run.gpu_s += c.gpu_s_nanos as f64 * 1e-9;
        *distinct += c.added;
        let full = c.err & ERR_TABLE_FULL != 0;
        if full && run.buffers.table_can_grow() && run.grow_table(state, *distinct, true)? {
            failures.add(c.err & !ERR_TABLE_FULL, c.inv);
            continue;
        }
        failures.add(c.err, c.inv);
        return Ok(failures);
    }
}
