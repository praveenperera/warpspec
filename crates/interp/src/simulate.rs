//! Random-walk simulation on tier 0 (`warpspec-interp`), matching `crates/host/src/simulate.rs`
//! and TLC's `-simulate`: computes all initial states first before checking initial-state
//! constraints and invariants, walks `traces` behaviors (or `--replay N`) of up to `depth`
//! steps seeded with SplitMix64 by `(seed, trace_id)`, checks invariants, deadlock, and
//! `[][A]_v` action properties, and optionally writes behaviors to `{prefix}_{worker}_{id}`.

use std::path::PathBuf;
use std::rc::Rc;
use std::time::Instant;

use serde_json::json;

use crate::action::{Label, Sink, Succ, enumerate_init, enumerate_named};
use crate::check::{
    InitStep, InitTotals, InvariantErrorAt, Limits, NextCause, PropertyKind, Pruner, Replay, Stop,
    Trace, Verdict, run_startup, show_state,
};
use crate::diag::write_sim_behavior_file;
use crate::early::Known;
use crate::error::Fault;
use crate::eval::{Ctx, Machine, St, Stage};
use crate::load::Program;
use crate::memory::BudgetedVec;
use crate::value::Value;

/// Options for tier-0 random-walk simulation.
#[derive(Clone, Debug)]
pub struct SimOptions {
    pub traces: u64,
    pub depth: u64,
    pub seed: u64,
    /// When `Some(id)`, replay only behavior `id` (matching `--replay N`).
    pub replay: Option<u64>,
    pub refuse_draws: bool,
    pub file: Option<PathBuf>,
    pub workers: u32,
    /// Behaviors per worker for `-simulate file=` naming (`None` when `num=` was omitted).
    pub per_worker: Option<u64>,
}

/// Statistics collected by a tier-0 simulation run.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct SimStats {
    pub traces_completed: u64,
    pub states_generated: u64,
    pub max_depth_reached: u64,
    pub mean_depth: f64,
    pub failing_trace: Option<u64>,
    pub seconds: f64,
    pub states_per_s: f64,
}

/// Result of a tier-0 simulation run.
#[derive(Clone, Debug, PartialEq)]
pub struct SimReport {
    pub verdict: Verdict,
    pub stats: SimStats,
    pub trace: Option<Trace>,
    pub prints: Vec<Vec<String>>,
    pub notes: Vec<String>,
    pub changed_world: bool,
    pub drew_random: bool,
}

/// SplitMix64 output mixer, identical to `crates/host/src/simulate.rs`.
fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

struct Rng(u64);

impl Rng {
    const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

    fn for_trace(seed: u64, id: u64) -> Self {
        Self(mix(seed) ^ mix(id.wrapping_add(Self::GAMMA)))
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(Self::GAMMA);
        mix(self.0)
    }

    fn below(&mut self, n: u64) -> u64 {
        let mut m = u128::from(self.next()) * u128::from(n);
        if (m as u64) < n {
            let threshold = n.wrapping_neg() % n;
            while (m as u64) < threshold {
                m = u128::from(self.next()) * u128::from(n);
            }
        }
        (m >> 64) as u64
    }

    fn pick(&mut self, n: usize) -> usize {
        (1..n).fold(0, |p, j| if self.below(j as u64 + 1) == 0 { j } else { p })
    }
}

/// Runs random-walk simulation on `prog`.
pub(crate) fn run(
    prog: &Program,
    sim: &SimOptions,
    limits: Limits,
    stack: usize,
) -> Result<SimReport, Stop> {
    if !prog.temporal.is_empty() {
        return Err(Stop::Unsupported(
            "tier-0 --simulate does not check temporal liveness PROPERTIES; pass --skip-liveness to check safety and action properties".into(),
        ));
    }
    let start = Instant::now();
    let cutoff = crate::value::Cutoff {
        deadline: std::cell::Cell::new(limits.max_elapsed.map(|d| start + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, cutoff, limits.memory, stack);
    let r = run_inner(&m, prog, sim, start);
    if let Some(why) = m.memory.stopped() {
        return Err(Stop::Memory(why));
    }
    r.map_err(|e| match e {
        Stop::Unsupported(_) | Stop::MaybeEval(_) if m.expired() => Stop::Limit(limits.passed()),
        other => other,
    })
}

fn run_inner(
    m: &Machine<'_>,
    prog: &Program,
    sim: &SimOptions,
    start: Instant,
) -> Result<SimReport, Stop> {
    if let Some(message) = run_startup(m, prog)? {
        return Ok(SimReport {
            verdict: Verdict::Assumption { message },
            stats: SimStats {
                seconds: start.elapsed().as_secs_f64(),
                ..Default::default()
            },
            trace: None,
            prints: m.prints.take(),
            notes: prog.notes.clone(),
            changed_world: m.changed_world.get(),
            drew_random: m.drew.get(),
        });
    }
    let Some(init_expr) = &prog.init else {
        return Err(Stop::Config(
            "The configuration file did not specify the initial state predicate.".into(),
        ));
    };

    // Phase 1: Compute ALL initial states at level 0 before checking constraints/invariants
    // (matching TLC's simulator, which completes Init before checking any initial state so
    // Init's register writes finish first and `TLCGet("level")` stays 0 throughout Init).
    let mut raw_init: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut buf: Vec<Option<Value>> = vec![None; prog.vars.len()];
    m.stage.set(Stage::Init);
    m.level.set(0);
    let init_res = {
        let mut emit = |t: Succ<'_>, _act: &crate::action::Act, _known: &Known| {
            m.budget().tick()?;
            raw_init.push(t.iter().cloned().collect(), Some(&m.memory), || {
                "simulation initial states".into()
            })?;
            m.level.set(0);
            Ok(true)
        };
        let mut sink = Sink::new(&mut emit);
        enumerate_init(m, init_expr, &mut buf, &mut sink, None)
    };
    m.stage.set(Stage::Search);

    if let Err(e) = init_res {
        return match e.fault {
            Fault::Unsupported(w) => Err(Stop::Unsupported(w)),
            Fault::MaybeEval(w) => Err(Stop::MaybeEval(w)),
            f => {
                let secs = start.elapsed().as_secs_f64();
                let at = if e.partial.is_some() {
                    InitStep::Incomplete
                } else {
                    InitStep::State(InitTotals::SoFar)
                };
                Ok(SimReport {
                    verdict: Verdict::InitError {
                        message: f.message().to_string(),
                        at,
                    },
                    stats: SimStats {
                        states_generated: raw_init.len() as u64,
                        failing_trace: Some(0),
                        seconds: secs,
                        states_per_s: rate(raw_init.len() as u64, secs),
                        ..Default::default()
                    },
                    trace: None,
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    drew_random: m.drew.get(),
                })
            }
        };
    }

    // Phase 2: Check CONSTRAINTs and invariants on each initial state at level 1.
    // TLC counts all generated initial states before checking constraints/invariants.
    let mut init_states: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut states_generated: u64 = raw_init.len() as u64;
    for st_vals in raw_init.drain(..) {
        let kept = match check_constraints(m, prog, None, &st_vals, 1) {
            Ok(b) => b,
            Err((_, Fault::Unsupported(w))) => return Err(Stop::Unsupported(w)),
            Err((_, Fault::MaybeEval(w))) => return Err(Stop::MaybeEval(w)),
            Err((by, f)) => {
                let trace = render_sim_trace(
                    prog,
                    &[(st_vals, None)],
                    "init evaluation",
                    None,
                    &format!("Error: Evaluating constraint failed: {}", f.message()),
                );
                let secs = start.elapsed().as_secs_f64();
                return Ok(SimReport {
                    verdict: Verdict::InitError {
                        message: format!("{by:?}: {}", f.message()),
                        at: InitStep::State(InitTotals::SoFar),
                    },
                    stats: SimStats {
                        traces_completed: 0,
                        states_generated,
                        failing_trace: Some(0),
                        seconds: secs,
                        states_per_s: rate(states_generated, secs),
                        ..Default::default()
                    },
                    trace: Some(trace),
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    drew_random: m.drew.get(),
                });
            }
        };
        if let Some((inv_idx, breach)) = check_invariants(m, prog, &st_vals, 1)
            .map_err(|f| Stop::Unsupported(f.message().to_string()))?
        {
            let name = prog.invariants[inv_idx].0.clone();
            let (verdict, trace) = match breach {
                SimBreach::False => (
                    Verdict::Violated {
                        invariant: name.clone(),
                    },
                    render_sim_trace(
                        prog,
                        &[(st_vals, None)],
                        "invariant",
                        Some(&name),
                        &format!("Error: Invariant {name} is violated by the initial state:"),
                    ),
                ),
                SimBreach::Error(message) => (
                    Verdict::InvariantError {
                        invariant: name.clone(),
                        message,
                        at: InvariantErrorAt::Initial(InitTotals::SoFar),
                    },
                    render_sim_trace(
                        prog,
                        &[(st_vals, None)],
                        "invariant evaluation error",
                        Some(&name),
                        &format!("Error: Evaluating invariant {name} failed."),
                    ),
                ),
            };
            let secs = start.elapsed().as_secs_f64();
            return Ok(SimReport {
                verdict,
                stats: SimStats {
                    traces_completed: 0,
                    states_generated,
                    failing_trace: Some(0),
                    seconds: secs,
                    states_per_s: rate(states_generated, secs),
                    ..Default::default()
                },
                trace: Some(trace),
                prints: m.prints.take(),
                notes: prog.notes.clone(),
                changed_world: m.changed_world.get(),
                drew_random: m.drew.get(),
            });
        }
        if kept {
            init_states
                .push(st_vals, Some(&m.memory), || {
                    "simulation kept initial states".into()
                })
                .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
        }
    }

    if init_states.is_empty() {
        return Err(Stop::Unsupported(
            "no initial state satisfies Init and the CONSTRAINT, so --simulate has no behavior to walk".into(),
        ));
    }

    if sim.refuse_draws && init_states.len() > 1 {
        return Err(Stop::Unsupported(
            "tier-0 --simulate with -seed refuses a choice of initial state that depends on TLC's RNG".into(),
        ));
    }

    let trace_range = match sim.replay {
        Some(id) => {
            if id >= sim.traces {
                return Err(Stop::Unsupported(format!(
                    "--replay {id}: the run walks behaviors 0 to {}",
                    sim.traces.saturating_sub(1)
                )));
            }
            id..id + 1
        }
        None => 0..sim.traces,
    };

    let next_name: Rc<str> = Rc::from("Next");
    let multi_action = crate::diag::next_action_names(prog).len() > 1;
    let mut traces_completed: u64 = 0;
    let mut max_depth_reached: u64 = 0;
    let mut total_depth: u64 = 0;
    let workers = u64::from(sim.workers.max(1));

    for trace_id in trace_range {
        if m.expired() {
            return Err(Stop::Limit("simulation time limit reached".into()));
        }
        let mut rng = Rng::for_trace(sim.seed, trace_id);
        // Always consume `rng.below(init_states.len())` matching `crates/host/src/simulate.rs`
        // and `src/sim_file.rs` so the same seed walks identical behaviors across backends.
        let init_idx = rng.below(init_states.len() as u64) as usize;

        let mut path: BudgetedVec<(Vec<Value>, Option<Label>)> = BudgetedVec::new();
        path.push(
            (init_states[init_idx].clone(), None),
            Some(&m.memory),
            || "simulation trace path".into(),
        )
        .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
        let mut steps_taken: u64 = 0;

        for step in 0..sim.depth {
            let cur_depth = step + 1;
            let cur = path.as_slice().last().expect("path non-empty").0.clone();
            m.level.set(cur_depth);
            buf.iter_mut().for_each(|x| *x = None);

            let prints_before = m.prints.borrow().len();
            let changed_before = m.changed_world.get();
            let regs_before = if sim.refuse_draws && multi_action {
                Some(m.regs.borrow().clone())
            } else {
                None
            };

            let mut kept_succs: BudgetedVec<(Vec<Value>, Label)> = BudgetedVec::new();
            let mut step_fail: Option<(Verdict, Trace)> = None;
            let mut step_emitted: u64 = 0;

            let step_res = {
                let mut emit = |t: Succ<'_>, act: &crate::action::Act, _known: &Known| {
                    let out = (|| -> Result<bool, Fault> {
                        m.budget().tick()?;
                        step_emitted += 1;
                        states_generated += 1;
                        // Under `-seed` (`refuse_draws`), if more than one candidate successor
                        // exists, TLC's seeded RNG decides which action/branch is checked first;
                        // refuse before reporting an enumeration-order violation.
                        if sim.refuse_draws && step_emitted > 1 {
                            return Err(Fault::unsupported(
                                "tier-0 --simulate with -seed refuses a step choice that depends on TLC's RNG",
                            ));
                        }
                        let next_vals: Vec<Value> = t.iter().cloned().collect();
                        let label = act.label();
                        let kept =
                            match check_constraints(m, prog, Some(&cur), &next_vals, cur_depth + 1)
                            {
                                Ok(b) => b,
                                Err((_, Fault::Unsupported(w))) => {
                                    return Err(Fault::Unsupported(w));
                                }
                                Err((_, Fault::MaybeEval(w))) => return Err(Fault::MaybeEval(w)),
                                Err((by, f)) => {
                                    let cause = match f {
                                        Fault::Assert(_) => NextCause::ConstraintAssert(by),
                                        Fault::Module(_) => NextCause::ConstraintModule(by),
                                        Fault::Overflow(_) => NextCause::ConstraintOverflow(by),
                                        _ => NextCause::ConstraintEval(by),
                                    };
                                    let mut fail_path = path.as_slice().to_vec();
                                    fail_path.push((next_vals, Some(label)));
                                    let trace = render_sim_trace(
                                        prog,
                                        &fail_path,
                                        "next evaluation",
                                        Some(&act.name),
                                        &format!(
                                            "Error: Evaluating constraint failed: {}",
                                            f.message()
                                        ),
                                    );
                                    if step_fail.is_none() {
                                        step_fail = Some((
                                            Verdict::NextError {
                                                action: Some(act.name.to_string()),
                                                message: f.message().to_string(),
                                                cause,
                                            },
                                            trace,
                                        ));
                                    }
                                    return Ok(sim.refuse_draws);
                                }
                            };
                        if let Some((inv_idx, breach)) =
                            check_invariants(m, prog, &next_vals, cur_depth + 1)?
                        {
                            if step_fail.is_none() {
                                let name = prog.invariants[inv_idx].0.clone();
                                let mut fail_path = path.as_slice().to_vec();
                                fail_path.push((next_vals, Some(label)));
                                step_fail = Some(match breach {
                                    SimBreach::False => (
                                        Verdict::Violated {
                                            invariant: name.clone(),
                                        },
                                        render_sim_trace(
                                            prog,
                                            &fail_path,
                                            "invariant",
                                            Some(&name),
                                            &format!("Error: Invariant {name} is violated."),
                                        ),
                                    ),
                                    SimBreach::Error(message) => (
                                        Verdict::InvariantError {
                                            invariant: name.clone(),
                                            message,
                                            at: InvariantErrorAt::Successor(Replay::Quiet),
                                        },
                                        render_sim_trace(
                                            prog,
                                            &fail_path,
                                            "invariant evaluation error",
                                            Some(&name),
                                            &format!("Error: Evaluating invariant {name} failed."),
                                        ),
                                    ),
                                });
                            }
                            return Ok(sim.refuse_draws);
                        }
                        if let Some((prop_idx, breach)) =
                            check_action_props(m, prog, &cur, &next_vals, cur_depth)?
                        {
                            if step_fail.is_none() {
                                let name = prog.action_props[prop_idx].0.clone();
                                let mut fail_path = path.as_slice().to_vec();
                                fail_path.push((next_vals, Some(label)));
                                step_fail = Some(match breach {
                                    SimBreach::False => (
                                        Verdict::PropertyViolated {
                                            kind: PropertyKind::Action,
                                            property: name.clone(),
                                        },
                                        render_sim_trace(
                                            prog,
                                            &fail_path,
                                            "action",
                                            Some(&name),
                                            &format!("Error: Action property {name} is violated."),
                                        ),
                                    ),
                                    SimBreach::Error(message) => (
                                        Verdict::NextError {
                                            action: Some(name.clone()),
                                            message,
                                            cause: NextCause::Eval,
                                        },
                                        render_sim_trace(
                                            prog,
                                            &fail_path,
                                            "next evaluation",
                                            Some(&name),
                                            &format!(
                                                "Error: Evaluating action property {name} failed."
                                            ),
                                        ),
                                    ),
                                });
                            }
                            return Ok(sim.refuse_draws);
                        }
                        if kept {
                            kept_succs.push((next_vals, label), Some(&m.memory), || {
                                "simulation step successors".into()
                            })?;
                        }
                        Ok(true)
                    })();
                    // Always restore parent level before the next sibling action/branch runs.
                    m.level.set(cur_depth);
                    out
                };
                let mut sink = Sink::new(&mut emit);
                enumerate_named(m, &prog.next, &None, &cur, &mut buf, &next_name, &mut sink)
            };

            if let Err(e) = step_res {
                return match e.fault {
                    Fault::Unsupported(w) => Err(Stop::Unsupported(w)),
                    Fault::MaybeEval(w) => Err(Stop::MaybeEval(w)),
                    _ if sim.refuse_draws && (multi_action || step_emitted > 0) => {
                        Err(Stop::Unsupported(
                            "tier-0 --simulate with -seed refuses a step where action order determines whether a fault or successor is observed".into(),
                        ))
                    }
                    f => {
                        let cause = if e.partial.is_some() {
                            NextCause::Incomplete
                        } else {
                            match f {
                                Fault::Assert(_) => NextCause::Assert,
                                Fault::Module(_) => NextCause::Module,
                                Fault::Overflow(_) => NextCause::Overflow,
                                _ => NextCause::Eval,
                            }
                        };
                        let trace = render_sim_trace(
                            prog,
                            &path,
                            "next evaluation",
                            e.action.as_deref(),
                            &format!("Error: Evaluating Next failed: {}", f.message()),
                        );
                        let secs = start.elapsed().as_secs_f64();
                        Ok(SimReport {
                            verdict: Verdict::NextError {
                                action: e.action.map(|a| a.to_string()),
                                message: f.message().to_string(),
                                cause,
                            },
                            stats: SimStats {
                                traces_completed,
                                states_generated,
                                max_depth_reached,
                                mean_depth: mean(total_depth, traces_completed),
                                failing_trace: Some(trace_id),
                                seconds: secs,
                                states_per_s: rate(states_generated, secs),
                            },
                            trace: Some(trace),
                            prints: m.prints.take(),
                            notes: prog.notes.clone(),
                            changed_world: m.changed_world.get(),
                            drew_random: m.drew.get(),
                        })
                    }
                };
            }

            if let Some(before_regs) = regs_before
                && (m.prints.borrow().len() != prints_before
                    || m.changed_world.get() != changed_before
                    || *m.regs.borrow() != before_regs)
            {
                return Err(Stop::Unsupported(
                    "tier-0 --simulate with -seed refuses a multi-action step with runtime effects whose order depends on TLC's RNG".into(),
                ));
            }

            if let Some((verdict, trace)) = step_fail {
                let secs = start.elapsed().as_secs_f64();
                return Ok(SimReport {
                    verdict,
                    stats: SimStats {
                        traces_completed,
                        states_generated,
                        max_depth_reached,
                        mean_depth: mean(total_depth, traces_completed),
                        failing_trace: Some(trace_id),
                        seconds: secs,
                        states_per_s: rate(states_generated, secs),
                    },
                    trace: Some(trace),
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    drew_random: m.drew.get(),
                });
            }

            if kept_succs.is_empty() {
                if prog.check_deadlock {
                    let trace =
                        render_sim_trace(prog, &path, "deadlock", None, "Error: Deadlock reached.");
                    let secs = start.elapsed().as_secs_f64();
                    return Ok(SimReport {
                        verdict: Verdict::Deadlock,
                        stats: SimStats {
                            traces_completed,
                            states_generated,
                            max_depth_reached,
                            mean_depth: mean(total_depth, traces_completed),
                            failing_trace: Some(trace_id),
                            seconds: secs,
                            states_per_s: rate(states_generated, secs),
                        },
                        trace: Some(trace),
                        prints: m.prints.take(),
                        notes: prog.notes.clone(),
                        changed_world: m.changed_world.get(),
                        drew_random: m.drew.get(),
                    });
                }
                break;
            }

            let pick_idx = rng.pick(kept_succs.len());
            let last = kept_succs.len() - 1;
            kept_succs.as_mut_slice().swap(pick_idx, last);
            let (next_st, next_label) = kept_succs.pop().expect("non-empty kept_succs");
            path.push((next_st, Some(next_label)), Some(&m.memory), || {
                "simulation trace path".into()
            })
            .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
            steps_taken += 1;
        }

        if let Some(prefix) = &sim.file {
            // 0-based worker and local_id matching `src/sim_file.rs::write_behaviors`.
            let pw = sim
                .per_worker
                .unwrap_or_else(|| (sim.traces / workers).max(1))
                .max(1);
            let worker = (trace_id / pw).min(workers - 1);
            let local_id = if worker < workers - 1 {
                trace_id % pw
            } else {
                trace_id - worker * pw
            };
            let flat: Vec<(Vec<Value>, Option<String>)> = path
                .iter()
                .map(|(s, l)| (s.clone(), l.as_ref().map(|x| x.name.to_string())))
                .collect();
            write_sim_behavior_file(prefix, worker, local_id, prog, &flat)
                .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
        }

        traces_completed += 1;
        max_depth_reached = max_depth_reached.max(steps_taken);
        total_depth += steps_taken;
    }

    let secs = start.elapsed().as_secs_f64();
    Ok(SimReport {
        verdict: Verdict::Passed,
        stats: SimStats {
            traces_completed,
            states_generated,
            max_depth_reached,
            mean_depth: mean(total_depth, traces_completed),
            failing_trace: None,
            seconds: secs,
            states_per_s: rate(states_generated, secs),
        },
        trace: None,
        prints: m.prints.take(),
        notes: prog.notes.clone(),
        changed_world: m.changed_world.get(),
        drew_random: m.drew.get(),
    })
}

enum SimBreach {
    False,
    Error(String),
}

fn check_constraints(
    m: &Machine<'_>,
    prog: &Program,
    cur: Option<&[Value]>,
    next: &[Value],
    level: u64,
) -> Result<bool, (Pruner, Fault)> {
    m.level.set(level);
    for c in &prog.constraints {
        match m.eval(c, &None, &Ctx::succ(None, St::Full(next))) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(false),
            Ok(v) => {
                return Err((
                    Pruner::Constraint,
                    Fault::eval(format!("CONSTRAINT evaluated to non-Boolean {v}")),
                ));
            }
            Err(f) => return Err((Pruner::Constraint, f)),
        }
    }
    if let Some(cur) = cur {
        m.level.set(level.saturating_sub(1));
        let cx = Ctx::succ(Some(cur), St::Full(next));
        for c in &prog.action_constraints {
            match m.eval(c, &None, &cx) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(false),
                Ok(v) => {
                    return Err((
                        Pruner::ActionConstraint,
                        Fault::eval(format!("ACTION_CONSTRAINT evaluated to non-Boolean {v}")),
                    ));
                }
                Err(f) => return Err((Pruner::ActionConstraint, f)),
            }
        }
    }
    Ok(true)
}

fn check_invariants(
    m: &Machine<'_>,
    prog: &Program,
    state: &[Value],
    level: u64,
) -> Result<Option<(usize, SimBreach)>, Fault> {
    m.level.set(level);
    for (idx, (_, inv)) in prog.invariants.iter().enumerate() {
        match m.eval(inv, &None, &Ctx::succ(None, St::Full(state))) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some((idx, SimBreach::False))),
            Ok(v) => {
                return Ok(Some((
                    idx,
                    SimBreach::Error(format!("Invariant evaluated to non-Boolean {v}")),
                )));
            }
            Err(Fault::Unsupported(w)) => return Err(Fault::Unsupported(w)),
            Err(Fault::MaybeEval(w)) => return Err(Fault::MaybeEval(w)),
            Err(f) => return Ok(Some((idx, SimBreach::Error(f.message().to_string())))),
        }
    }
    Ok(None)
}

fn check_action_props(
    m: &Machine<'_>,
    prog: &Program,
    cur: &[Value],
    next: &[Value],
    level: u64,
) -> Result<Option<(usize, SimBreach)>, Fault> {
    m.level.set(level);
    let cx = Ctx::succ(Some(cur), St::Full(next));
    for (idx, (_, prop)) in prog.action_props.iter().enumerate() {
        match m.eval(prop, &None, &cx) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some((idx, SimBreach::False))),
            Ok(v) => {
                return Ok(Some((
                    idx,
                    SimBreach::Error(format!("Action property evaluated to non-Boolean {v}")),
                )));
            }
            Err(Fault::Unsupported(w)) => return Err(Fault::Unsupported(w)),
            Err(Fault::MaybeEval(w)) => return Err(Fault::MaybeEval(w)),
            Err(f) => return Ok(Some((idx, SimBreach::Error(f.message().to_string())))),
        }
    }
    Ok(None)
}

fn render_sim_trace(
    prog: &Program,
    path: &[(Vec<Value>, Option<Label>)],
    kind: &str,
    name: Option<&str>,
    heading: &str,
) -> Trace {
    let mut text = String::from(heading);
    text.push('\n');
    if path.len() > 1 || kind == "deadlock" {
        text.push_str("Error: The behavior up to this point is:\n");
    }
    let mut steps = Vec::with_capacity(path.len());
    for (i, (st, label)) in path.iter().enumerate() {
        let action = label.as_ref().map_or("Initial predicate", |l| &*l.name);
        if path.len() > 1 || kind == "deadlock" {
            text.push_str(&format!("State {}: <{action}>\n", i + 1));
        }
        let (shown, vars, tla) = show_state(prog, st.iter().map(Some));
        text.push_str(&shown);
        text.push_str("\n\n");
        let mut step = json!({
            "action": action,
            "state": i + 1,
            "tla": tla,
            "vars": vars,
        });
        if let Some(call) = label.as_ref().and_then(Label::call) {
            step["call"] = json!(call);
        }
        steps.push(step);
    }
    Trace {
        text: text.trim_end().to_string(),
        json: json!({
            "trace": steps,
            "violation": {"kind": kind, "name": name},
        }),
    }
}

fn rate(n: u64, secs: f64) -> f64 {
    if secs > 0.0 { n as f64 / secs } else { 0.0 }
}

fn mean(total: u64, count: u64) -> f64 {
    if count > 0 {
        total as f64 / count as f64
    } else {
        0.0
    }
}
