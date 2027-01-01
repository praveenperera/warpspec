//! The level loop of a plain search whose equal keys are equal states: the kernels race for
//! each state, and the GPU runs batches of levels on its own until its control words stop it.

use std::collections::VecDeque;
use std::time::Instant;

use warpspec_lir::meta::{InitCutoff, ModelMeta, Stop};

use super::growth::{Next, Recovery};
use super::run::Run;
use super::{BfsControl, BfsDevice, PlainConfig, PlainOutcome};
use crate::abi::STOP_DONE;
use crate::{Progress, Totals};

/// Searches `meta` on `dev`, growing the table in place and starting over when a frontier
/// loses states.
pub(super) fn search<D: BfsDevice>(
    dev: &D,
    meta: &ModelMeta,
    cfg: &PlainConfig,
    t_setup: Instant,
) -> Result<PlainOutcome, D::Error> {
    let (mut run, mut state) = Run::open(dev, meta, cfg, t_setup)?;
    let mut batches = Batches::new(meta, cfg);
    loop {
        let c = if cfg.max_in_flight <= 1 {
            batches.run_serial(&mut run, &state)?
        } else {
            batches.run_pipelined(&mut run, &state)?
        };
        let st = dev.read_stats(&state)?;
        let totals = Totals {
            init: meta.init_states() as u64,
            // the seed kernel counts no generated states; Init's count comes from the model
            gen_all: st.gen_all.saturating_add(meta.init_generated),
            gen_in: st.gen_in,
            distinct: st.added,
            depth: c.depth,
            widest: c.widest,
        };

        let action = if !meta.view_init_error {
            run.buffers.next(&c, &st)
        } else if st.err != 0 {
            Next::Ended(run.buffers.after_errors(st.err))
        } else {
            // the VIEW fails on an initial state, so TLC checks Init and stops, once Init
            // neither failed a check nor filled a buffer
            let cut = InitCutoff {
                generated: meta.init_generated,
                distinct: st.added,
            };
            return Ok(run.finish(totals, Some(Stop::init_view(cut))));
        };
        match action {
            Next::Grow { table, frontier } => {
                if table {
                    run.grow_table(&mut state, st.added, false)?;
                }
                if frontier {
                    run.grow_frontier(&mut state, (c.depth % 2) as usize, c.n)?;
                }
                dev.resume(&mut state, &c, false)?;
                batches.next = c.depth;
                continue;
            }
            Next::Ended(Recovery::Refill) => {
                if run.grow_table(&mut state, st.added, true)? {
                    dev.resume(&mut state, &c, true)?;
                    batches.next = c.depth;
                    continue;
                }
            }
            Next::Ended(Recovery::Restart) => {
                if let Some(fresh) = run.restart(state)? {
                    state = fresh;
                    batches = Batches::new(meta, cfg);
                    continue;
                }
            }
            Next::Ended(Recovery::None) => {}
        }
        let stop = run.stop(c.depth, st.err, st.inv)?;
        return Ok(run.finish(totals, stop));
    }
}

/// The batches of levels a search queues.
struct Batches {
    /// The level the next batch starts with.
    next: u64,
    /// Levels a batch holds.
    levels: u64,
    /// The depth and states of the level the last batch left to expand.
    input: Option<(u64, u64)>,
}

impl Batches {
    fn new(meta: &ModelMeta, cfg: &PlainConfig) -> Self {
        Self {
            next: 0,
            levels: if cfg.levels || meta.view_init_error {
                1
            } else {
                u64::from(cfg.batch.max(1))
            },
            input: None,
        }
    }

    fn submit<D: BfsDevice>(
        &mut self,
        run: &Run<'_, D>,
        state: &D::State,
    ) -> Result<D::InFlight, D::Error> {
        let batch = run.dev.submit_batch(
            state,
            self.next,
            self.levels,
            run.meta.init_states() as u64,
            false,
            run.buffers.grow_at(),
            run.buffers.front_at(),
        )?;
        self.next += self.levels;
        Ok(batch)
    }

    /// Runs one batch at a time until the search stops, and returns its control words.
    fn run_serial<D: BfsDevice>(
        &mut self,
        run: &mut Run<'_, D>,
        state: &D::State,
    ) -> Result<BfsControl, D::Error> {
        loop {
            let since = Instant::now();
            let batch = self.submit(run, state)?;
            run.gpu_s += run.dev.wait_batch(batch)?;
            let c = run.dev.read_control(state)?;
            if run.cfg.levels {
                if run.cfg.log_post_level {
                    run.level(c.depth, c.n, since);
                } else if let Some((depth, n)) = self.input {
                    run.level(depth, n, since);
                }
            }
            self.input = Some((c.depth, c.n));
            if let Some(hook) = run.cfg.progress
                && c.stopped != STOP_DONE
            {
                report(run, state, hook, &c)?;
            }
            if run.meta.view_init_error || c.stopped != 0 {
                return Ok(c);
            }
        }
    }

    /// Keeps `max_in_flight` batches queued until the search stops, and returns its control
    /// words. A batch queued past the stop runs no level.
    fn run_pipelined<D: BfsDevice>(
        &mut self,
        run: &mut Run<'_, D>,
        state: &D::State,
    ) -> Result<BfsControl, D::Error> {
        let mut queued = VecDeque::from([self.submit(run, state)?]);
        let mut progress_due = Instant::now();
        while let Some(batch) = queued.pop_front() {
            let since = Instant::now();
            run.gpu_s += run.dev.wait_batch(batch)?;
            if run.cfg.levels {
                let c = run.dev.read_control(state)?;
                run.level(c.depth, c.n, since);
            }
            if let Some(hook) = run.cfg.progress
                && queued.is_empty()
            {
                let c = run.dev.read_control(state)?;
                report(run, state, hook, &c)?;
                progress_due = Instant::now() + run.cfg.progress_every;
            }
            if run.dev.poll_stopped(state)? || run.meta.view_init_error {
                continue;
            }
            // the counters are only settled with nothing queued, so a due report drains it
            let report_due = run.cfg.progress.is_some() && Instant::now() >= progress_due;
            let depth = if run.cfg.levels || report_due {
                1
            } else {
                run.cfg.max_in_flight
            };
            while queued.len() < depth {
                queued.push_back(self.submit(run, state)?);
            }
        }
        run.dev.read_control(state)
    }
}

fn report<D: BfsDevice>(
    run: &Run<'_, D>,
    state: &D::State,
    hook: Progress,
    c: &BfsControl,
) -> Result<(), D::Error> {
    let (gen_all, distinct) = run.dev.read_progress_counts(state, c)?;
    let generated = gen_all.saturating_add(run.meta.init_generated);
    hook(c.depth, generated, distinct, c.n);
    Ok(())
}
