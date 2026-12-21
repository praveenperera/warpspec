//! Random-walk simulation on tier 0 (`warpspec-interp`), matching `crates/host/src/simulate.rs`
//! and TLC's `-simulate`: computes all initial states first, then checks each in the
//! simulator's order (`CheckMode::Simulate`: its invariants, then its CONSTRAINT), walks
//! `traces` behaviors (or `--replay N`) of up to `depth` steps seeded with SplitMix64 by
//! `(seed, trace_id)`, checks each successor in that order too (invariants and `[][A]_v` action
//! properties before the CONSTRAINT and ACTION_CONSTRAINT), then deadlock, and optionally
//! writes behaviors to `{prefix}_{worker}_{id}`.

use std::path::PathBuf;
use std::time::Instant;
use warpspec_abi::check_order::KeepCallStack;

use serde_json::json;
use warpspec_abi::check_order::{
    CheckMode, Fate, InitChecks, SuccChecks, walk_init, walk_successor,
};

use crate::action::{Label, Sink, Succ, enumerate_init, enumerate_named};
use crate::check::{
    CheckError, InitStep, InitTotals, InvariantErrorAt, Limits, NextCause, PropertyKind, Pruner,
    Replay, Stop, Trace, Verdict,
};
use crate::diag::write_sim_behavior_file;
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Draws, Machine, St, Stage};
use crate::live::{self, Plan, Recorder};
use crate::load::Program;
use crate::memory::BudgetedVec;
use crate::render::show_state;
use crate::startup::{Prepared, StartupFail, check_assumptions, prepare};
use crate::value::Value;

/// Options for tier-0 random-walk simulation.
#[derive(Clone, Debug)]
pub struct SimOptions {
    pub traces: u64,
    pub depth: u64,
    /// Seed for behavior choices, including the walk aril
    pub seed: u64,
    /// Unadvanced seed for startup draws and the simulator configuration
    pub startup_seed: u64,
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
    /// Temporal branches checked on each behavior
    pub temporal_checks: usize,
    /// Generated and retained initial states when simulation reached the walk
    pub initial: Option<(u64, u64)>,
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
    /// How many of `prints`, from the first, startup made before Init
    pub startup_prints: usize,
    pub notes: Vec<String>,
    pub changed_world: bool,
    /// Choices an independent run may make differently
    pub draws: Draws,
    /// Inputs for finalizers or the reason replay is unavailable
    pub replay_inputs: Result<crate::ReplayInputs, String>,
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
pub(crate) fn run<'p>(
    prog: &'p Program,
    authority: crate::capability::Authority<'p>,
    sim: &SimOptions,
    limits: Limits,
    stack: usize,
) -> Result<SimReport, Stop> {
    if prog.possible {
        return Err(Stop::Unsupported("the cfg's _POSSIBLE".into()));
    }
    let start = Instant::now();
    let cutoff = crate::value::Cutoff {
        deadline: std::cell::Cell::new(limits.max_elapsed.map(|d| start + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let r = run_inner(&m, prog, sim, start);
    if let Some(why) = m.memory.stopped() {
        return Err(Stop::Memory(why));
    }
    r.map_err(|e| match e {
        Stop::Unsupported(_) | Stop::MaybeEval(_) if m.expired() => Stop::Limit(limits.passed()),
        other if m.stage.get() != Stage::Startup => crate::check::after_startup(&m, other),
        other => other,
    })
}

fn run_inner<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    sim: &SimOptions,
    start: Instant,
) -> Result<SimReport, Stop> {
    let failed = |verdict| {
        Ok(SimReport {
            verdict,
            stats: SimStats {
                seconds: start.elapsed().as_secs_f64(),
                ..Default::default()
            },
            trace: None,
            startup_prints: m.startup_prints(),
            prints: m.prints.take(),
            notes: prog.notes.clone(),
            changed_world: m.changed_world.get(),
            draws: m.draws.get(),
            replay_inputs: m.take_replay_inputs(),
        })
    };
    let Prepared {
        init: init_expr,
        props,
    } = match prepare(m) {
        Ok(prepared) => prepared,
        Err(e) => return failed(e.into_verdict()?),
    };
    // LiveCheck1 constructs its solutions before Simulator checks assumptions
    let mut temporal = match Plan::build(m, &props.temporal) {
        Ok(plan) => plan,
        Err(e) => return failed(StartupFail::from(e).into_verdict()?),
    };
    // the simulator exists now, but its workers have not started
    m.diameter.set(Some(0));
    if let Some((message, error)) = check_assumptions(m)? {
        return failed(Verdict::Assumption { message, error });
    }
    let temporal_checks = temporal.as_ref().map_or(0, |plan| plan.checks.len());
    if temporal.as_ref().is_some_and(|plan| {
        plan.checks
            .windows(2)
            .any(|w| w[0].property != w[1].property)
    }) {
        return Err(Stop::Unsupported(
            "simulation with multiple temporal properties needs TLC’s joint violation report"
                .into(),
        ));
    }
    if temporal.is_some()
        && (prog.plan.view.is_some() || prog.plan.symmetry.is_some() || prog.uses_trace)
    {
        return Err(Stop::Unsupported(
            "simulated liveness with VIEW, SYMMETRY or Trace".into(),
        ));
    }

    // Phase 1: Compute ALL initial states at level 0 before checking constraints/invariants
    // (matching TLC's simulator, which completes Init before checking any initial state so
    // Init's register writes finish first and `TLCGet("level")` stays 0 throughout Init).
    let mut raw_init: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut buf: Vec<Option<Value>> = vec![None; prog.hir.vars.len()];
    m.enter_stage(Stage::Init);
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
    m.enter_stage(Stage::Search);

    if let Err(e) = init_res {
        return match e.fault {
            f if f.is_refusal() => Err(crate::check::stop(f)),
            f => {
                let secs = start.elapsed().as_secs_f64();
                let at = if e.partial.is_some() {
                    InitStep::Incomplete
                } else {
                    InitStep::State(InitTotals::SoFar)
                };
                Ok(SimReport {
                    verdict: Verdict::InitError {
                        message: if at == InitStep::Incomplete {
                            CheckError::Incomplete(f.to_string())
                        } else {
                            CheckError::raised(f).map_err(crate::check::stop)?
                        },
                        at,
                    },
                    stats: SimStats {
                        temporal_checks,
                        states_generated: raw_init.len() as u64,
                        failing_trace: Some(0),
                        seconds: secs,
                        states_per_s: rate(raw_init.len() as u64, secs),
                        ..Default::default()
                    },
                    trace: None,
                    startup_prints: m.startup_prints(),
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    draws: m.draws.get(),
                    replay_inputs: m.take_replay_inputs(),
                })
            }
        };
    }

    // Phase 2: check each initial state at level 1 in TLC's simulator order
    // (`CheckMode::Simulate`): its invariants, then its CONSTRAINT, so an invariant the state
    // violates stops the run even where the CONSTRAINT would raise an error on that state.
    // TLC counts all generated initial states before checking any of them
    let mut init_states: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut states_generated: u64 = raw_init.len() as u64;
    for st_vals in raw_init.drain(..) {
        let mut checks = SimInit {
            m,
            prog,
            props: &props,
            state: &st_vals,
        };
        let failed = match walk_init(CheckMode::Simulate, &mut checks) {
            Ok(fate) => Ok(fate),
            Err((_, SimFail::Fault(Fault::Internal(w)))) => return Err(Stop::Fault(w)),
            Err((_, SimFail::Fault(Fault::Unsupported(w)))) => return Err(Stop::Unsupported(w)),
            Err((_, SimFail::Fault(Fault::MaybeEval(w)))) => return Err(Stop::MaybeEval(w)),
            Err((_, SimFail::Fault(f))) => return Err(Stop::Unsupported(f.message().to_string())),
            Err((_, fail)) => Err(fail),
        };
        let kept = match failed {
            Ok(Fate::Kept) => true,
            Ok(Fate::Pruned) => false,
            Ok(Fate::Seen) => unreachable!("TLC's simulator puts no state in a fingerprint set"),
            Err(fail) => {
                let (verdict, trace) = match fail {
                    SimFail::Constraint(_, f) => (
                        Verdict::InitError {
                            message: CheckError::raised(f.clone()).map_err(crate::check::stop)?,
                            at: InitStep::State(InitTotals::SoFar),
                        },
                        render_sim_trace(
                            prog,
                            &[(st_vals, None)],
                            "init evaluation",
                            None,
                            &format!("Error: Evaluating constraint failed: {}", f.message()),
                        )
                        .map_err(|f| Stop::Unsupported(f.message().to_string()))?,
                    ),
                    SimFail::Invariant(inv_idx, breach) => {
                        let name = props.invariants[inv_idx].name.clone();
                        match breach {
                            SimBreach::False => (
                                Verdict::Violated {
                                    invariant: name.clone(),
                                },
                                render_sim_trace(
                                    prog,
                                    &[(st_vals, None)],
                                    "invariant",
                                    Some(&name),
                                    &format!(
                                        "Error: Invariant {name} is violated by the initial state:"
                                    ),
                                )
                                .map_err(|f| Stop::Unsupported(f.message().to_string()))?,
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
                                )
                                .map_err(|f| Stop::Unsupported(f.message().to_string()))?,
                            ),
                        }
                    }
                    SimFail::ActionProperty(..) | SimFail::Fault(_) => {
                        unreachable!("an initial state has no step and its faults returned above")
                    }
                };
                let secs = start.elapsed().as_secs_f64();
                return Ok(SimReport {
                    verdict,
                    stats: SimStats {
                        temporal_checks,
                        traces_completed: 0,
                        states_generated,
                        failing_trace: Some(0),
                        seconds: secs,
                        states_per_s: rate(states_generated, secs),
                        ..Default::default()
                    },
                    trace: Some(trace),
                    startup_prints: m.startup_prints(),
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    draws: m.draws.get(),
                    replay_inputs: m.take_replay_inputs(),
                });
            }
        };
        if kept {
            init_states
                .push(st_vals, Some(&m.memory), || {
                    "simulation kept initial states".into()
                })
                .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
        }
    }

    // Once trace workers start, TLCGet("diameter") returns the worker's trace count, which
    // depends on worker scheduling; refuse cleanly during trace walks
    m.diameter.set(None);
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

    let initial = Some((states_generated, init_states.len() as u64));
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

    let multi_action = crate::diag::next_action_names(m).len() > 1;
    let mut traces_completed: u64 = 0;
    let mut max_depth_reached: u64 = 0;
    let mut total_depth: u64 = 0;
    let workers = u64::from(sim.workers.max(1));

    for trace_id in trace_range {
        m.reclaim_closures(init_states.as_slice(), &props)
            .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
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
                        // TLC draws an action before checking its successors in generation order
                        if sim.refuse_draws && multi_action && step_emitted > 1 {
                            return Err(Fault::unsupported(
                                "tier-0 --simulate with -seed refuses a step choice that depends on TLC's RNG",
                            ));
                        }
                        let next_vals: Vec<Value> = t.iter().cloned().collect();
                        let label = act.label();
                        // TLC's simulator checks the successor's invariants and `[][A]_v`
                        // conjuncts before its CONSTRAINT and ACTION_CONSTRAINT
                        // (`CheckMode::Simulate`), and stops at the first that fails
                        let mut checks = SimStep {
                            m,
                            prog,
                            props: &props,
                            cur: &cur,
                            next: &next_vals,
                            level: cur_depth,
                        };
                        let fail = match walk_successor(CheckMode::Simulate, &mut checks) {
                            Ok(Fate::Kept) => None,
                            Ok(Fate::Pruned) => return Ok(true),
                            Ok(Fate::Seen) => {
                                unreachable!("TLC's simulator puts no state in a fingerprint set")
                            }
                            Err((_, SimFail::Fault(f))) => return Err(f),
                            Err((_, fail)) => Some(fail),
                        };
                        if let Some(fail) = fail {
                            if step_fail.is_none() {
                                let mut fail_path = path.as_slice().to_vec();
                                // TLC's simulator traces a constraint's error up to the
                                // successor's source, and any other failure through it
                                if !matches!(fail, SimFail::Constraint(..)) {
                                    fail_path.push((next_vals, Some(label)));
                                }
                                step_fail =
                                    Some(step_failure(prog, &props, act, fail, &fail_path)?);
                            }
                            return Ok(sim.refuse_draws && multi_action);
                        }
                        kept_succs.push((next_vals, label), Some(&m.memory), || {
                            "simulation step successors".into()
                        })?;
                        Ok(true)
                    })();
                    // Always restore parent level before the next sibling action/branch runs.
                    m.level.set(cur_depth);
                    out
                };
                let mut sink = Sink::new(&mut emit);
                enumerate_named(m, &cur, &mut buf, &mut sink)
            };

            if let Err(e) = step_res {
                return match e.fault {
                    f if f.is_refusal() => Err(crate::check::stop(f)),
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
                                Fault::Module(_) | Fault::Arithmetic(_, _) | Fault::EmptySequence(_) if e.in_compose => NextCause::Composed,
                                Fault::Module(_) | Fault::Arithmetic(_, _) | Fault::EmptySequence(_) => NextCause::Module,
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
                        )
                        .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
                        let secs = start.elapsed().as_secs_f64();
                        Ok(SimReport {
                            verdict: Verdict::NextError {
                                action: e.action.map(|a| a.to_string()),
                                message: CheckError::raised(f.clone()).map_err(crate::check::stop)?,
                                cause,
                                // the simulator runs no liveness step
                                keep_call_stack: KeepCallStack::Kept,
                                then_deadlocked: false,
                            },
                            stats: SimStats {
                                temporal_checks,
                                initial,
                                traces_completed,
                                states_generated,
                                max_depth_reached,
                                mean_depth: mean(total_depth, traces_completed),
                                failing_trace: Some(trace_id),
                                seconds: secs,
                                states_per_s: rate(states_generated, secs),
                            },
                            trace: Some(trace),
                            startup_prints: m.startup_prints(),
                            prints: m.prints.take(),
                            notes: prog.notes.clone(),
                            changed_world: m.changed_world.get(),
                            draws: m.draws.get(),
                            replay_inputs: m.take_replay_inputs(),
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
                        temporal_checks,
                        initial,
                        traces_completed,
                        states_generated,
                        max_depth_reached,
                        mean_depth: mean(total_depth, traces_completed),
                        failing_trace: Some(trace_id),
                        seconds: secs,
                        states_per_s: rate(states_generated, secs),
                    },
                    trace: Some(trace),
                    startup_prints: m.startup_prints(),
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    draws: m.draws.get(),
                    replay_inputs: m.take_replay_inputs(),
                });
            }
            if sim.refuse_draws && step_emitted > 1 {
                return Err(Stop::Unsupported(
                    "tier-0 --simulate with -seed refuses a successor choice that depends on TLC's RNG".into(),
                ));
            }

            if kept_succs.is_empty() {
                if prog.check_deadlock {
                    let trace =
                        render_sim_trace(prog, &path, "deadlock", None, "Error: Deadlock reached.")
                            .map_err(|f| Stop::Unsupported(f.message().to_string()))?;
                    let secs = start.elapsed().as_secs_f64();
                    return Ok(SimReport {
                        verdict: Verdict::Deadlock,
                        stats: SimStats {
                            temporal_checks,
                            initial,
                            traces_completed,
                            states_generated,
                            max_depth_reached,
                            mean_depth: mean(total_depth, traces_completed),
                            failing_trace: Some(trace_id),
                            seconds: secs,
                            states_per_s: rate(states_generated, secs),
                        },
                        trace: Some(trace),
                        startup_prints: m.startup_prints(),
                        prints: m.prints.take(),
                        notes: prog.notes.clone(),
                        changed_world: m.changed_world.get(),
                        draws: m.draws.get(),
                        replay_inputs: m.take_replay_inputs(),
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

        if let Some(plan) = temporal.take() {
            let counters = crate::uses::ExecutionPlan::new(prog, &props).counters;
            let mut graph = Recorder::new(plan, false, counters);
            if graph.has_safety_temporal() {
                return Err(Stop::Unsupported(
                    "simulated liveness with effects or safety-temporal checks".into(),
                ));
            }
            if let Some((property, lasso)) = check_behavior(m, &mut graph, &path)
                .map_err(|f| Stop::Unsupported(f.to_string()))?
            {
                let seconds = start.elapsed().as_secs_f64();
                return Ok(SimReport {
                    verdict: Verdict::LivenessViolated { property, lasso },
                    stats: SimStats {
                        temporal_checks,
                        initial,
                        traces_completed,
                        states_generated,
                        max_depth_reached: max_depth_reached.max(steps_taken),
                        mean_depth: mean(total_depth, traces_completed),
                        failing_trace: Some(trace_id),
                        seconds,
                        states_per_s: rate(states_generated, seconds),
                    },
                    trace: None,
                    startup_prints: m.startup_prints(),
                    prints: m.prints.take(),
                    notes: prog.notes.clone(),
                    changed_world: m.changed_world.get(),
                    draws: m.draws.get(),
                    replay_inputs: m.take_replay_inputs(),
                });
            }
            temporal = Some(graph.plan);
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
            write_sim_behavior_file(prefix, worker, local_id, prog, &m.authority, &flat)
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
            temporal_checks,
            initial,
            traces_completed,
            states_generated,
            max_depth_reached,
            mean_depth: mean(total_depth, traces_completed),
            failing_trace: None,
            seconds: secs,
            states_per_s: rate(states_generated, secs),
        },
        trace: None,
        startup_prints: m.startup_prints(),
        prints: m.prints.take(),
        notes: prog.notes.clone(),
        changed_world: m.changed_world.get(),
        draws: m.draws.get(),
        replay_inputs: m.take_replay_inputs(),
    })
}

/// LiveCheck.checkTrace merges repeated states of this walk, not states from other walks
fn check_behavior<'p>(
    m: &Machine<'p>,
    graph: &mut Recorder<'p>,
    path: &[(Vec<Value>, Option<Label>)],
) -> R<Option<(String, crate::check::Lasso)>> {
    // the lazy listing flag does not participate in value equality or hashing
    #[allow(clippy::mutable_key_type)]
    let mut ids = std::collections::HashMap::new();
    let mut edges: Vec<Vec<(u32, Label)>> = Vec::new();
    let mut prev: Option<u32> = None;
    for (state, label) in path {
        let id = match ids.get(state) {
            Some(&id) => id,
            None => {
                let id = u32::try_from(ids.len())
                    .map_err(|_| Fault::unsupported("too many states in a simulation trace"))?;
                ids.insert(state, id);
                graph.admit_state(m, id, &state.as_slice().into(), id == 0)?;
                graph.eval_tableau_state(m, id)?;
                edges.push(Vec::new());
                id
            }
        };
        if let Some(from) = prev {
            edges[from as usize].push((id, label.clone().expect("a simulated step has an action")));
        }
        prev = Some(id);
    }
    for (from, outgoing) in (0u32..).zip(edges) {
        for (to, label) in outgoing {
            graph.edge(m, from, to, label, None)?;
        }
        // expanded adds TLC's stuttering edge even at the last state
        graph.expanded(m, from)?;
        graph.eval_source_state(m, from)?;
    }
    Ok(live::check(m, graph, None, live::Recovery::Own)?.map(|f| (f.property, f.lasso)))
}

enum SimBreach {
    False,
    Error(CheckError),
}

/// How a `[][A]_v` conjunct failed on a simulated step
enum PropBreach {
    False,
    /// Its value is not a Boolean
    NotBoolean(String),
    /// Evaluating it raised this error
    Raised(Fault),
}

/// Why a simulated state's checks stopped the walk
enum SimFail {
    /// The CONSTRAINT or ACTION_CONSTRAINT raised an error
    Constraint(Pruner, Fault),
    /// The invariant at this index is false or raised an error
    Invariant(usize, SimBreach),
    /// The `[][A]_v` conjunct at this index is false or raised an error
    ActionProperty(usize, PropBreach),
    /// The interpreter cannot decide the check, which stops the simulation
    Fault(Fault),
}

impl SimFail {
    /// A constraint's error, or the fault that stops the simulation when the interpreter
    /// cannot evaluate it
    fn constraint(by: Pruner, f: Fault) -> Self {
        match f {
            f if f.is_refusal() => Self::Fault(f),
            f => Self::Constraint(by, f),
        }
    }
}

/// An initial state's checks, which [`walk_init`] runs in the simulator's order
struct SimInit<'a, 'm> {
    m: &'a Machine<'m>,
    prog: &'m Program,
    props: &'a crate::live::ResolvedProps<'m>,
    state: &'a [Value],
}

impl InitChecks for SimInit<'_, '_> {
    type Fail = SimFail;

    fn constraint(&mut self) -> Result<bool, SimFail> {
        check_constraint(self.m, self.prog, self.state, 1)
            .map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn seen(&mut self) -> Result<bool, SimFail> {
        unreachable!("TLC's simulator puts no state in a fingerprint set")
    }

    fn temporal_init_atoms(&mut self) -> Result<(), SimFail> {
        unreachable!("TLC's simulator builds no liveness tableau as it walks")
    }

    fn invariants(&mut self) -> Result<(), SimFail> {
        match check_invariants(self.m, self.props, self.state, 1) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Invariant(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }

    fn initial_properties(&mut self) -> Result<(), SimFail> {
        unreachable!("TLC's simulator checks no PROPERTY's initial predicate")
    }
}

/// A successor's checks, which [`walk_successor`] runs in the simulator's order; `level` is
/// the level of the state `cur` the step leaves
struct SimStep<'a, 'm> {
    m: &'a Machine<'m>,
    prog: &'m Program,
    props: &'a crate::live::ResolvedProps<'m>,
    cur: &'a [Value],
    next: &'a [Value],
    level: u64,
}

impl SuccChecks for SimStep<'_, '_> {
    type Fail = SimFail;

    fn constraint(&mut self) -> Result<bool, SimFail> {
        check_constraint(self.m, self.prog, self.next, self.level + 1)
            .map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn action_constraint(&mut self) -> Result<bool, SimFail> {
        check_action_constraint(self.m, self.prog, self.cur, self.next, self.level)
            .map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn seen(&mut self) -> Result<bool, SimFail> {
        unreachable!("TLC's simulator puts no state in a fingerprint set")
    }

    fn invariants(&mut self) -> Result<(), SimFail> {
        match check_invariants(self.m, self.props, self.next, self.level + 1) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Invariant(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }

    fn action_properties(&mut self) -> Result<(), SimFail> {
        match check_action_props(self.m, self.props, self.cur, self.next, self.level) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::ActionProperty(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }
}

/// The verdict and trace of a step whose check `fail` stopped the behavior `path`, the
/// failing successor of action `act` last
fn step_failure(
    prog: &Program,
    props: &crate::live::ResolvedProps<'_>,
    act: &crate::action::Act,
    fail: SimFail,
    path: &[(Vec<Value>, Option<Label>)],
) -> R<(Verdict, Trace)> {
    Ok(match fail {
        SimFail::Constraint(by, f) => {
            let cause = match f {
                Fault::Assert(_) => NextCause::ConstraintAssert(by),
                Fault::Module(_) | Fault::Arithmetic(_, _) | Fault::EmptySequence(_) => {
                    NextCause::ConstraintModule(by)
                }
                Fault::Overflow(_) => NextCause::ConstraintOverflow(by),
                _ => NextCause::ConstraintEval(by),
            };
            (
                Verdict::NextError {
                    action: Some(act.name.to_string()),
                    message: CheckError::raised(f.clone())?,
                    cause,
                    keep_call_stack: KeepCallStack::Kept,
                    then_deadlocked: false,
                },
                render_sim_trace(
                    prog,
                    path,
                    "next evaluation",
                    Some(&act.name),
                    &format!("Error: Evaluating constraint failed: {}", f.message()),
                )?,
            )
        }
        SimFail::Invariant(k, breach) => {
            let name = props.invariants[k].name.clone();
            match breach {
                SimBreach::False => (
                    Verdict::Violated {
                        invariant: name.clone(),
                    },
                    render_sim_trace(
                        prog,
                        path,
                        "invariant",
                        Some(&name),
                        &format!("Error: Invariant {name} is violated."),
                    )?,
                ),
                SimBreach::Error(message) => (
                    Verdict::InvariantError {
                        invariant: name.clone(),
                        message,
                        at: InvariantErrorAt::Successor(Replay::Quiet),
                    },
                    render_sim_trace(
                        prog,
                        path,
                        "invariant evaluation error",
                        Some(&name),
                        &format!("Error: Evaluating invariant {name} failed."),
                    )?,
                ),
            }
        }
        SimFail::ActionProperty(k, breach) => {
            let name = props.action_props[k].name.clone();
            match breach {
                PropBreach::False => (
                    Verdict::PropertyViolated {
                        kind: PropertyKind::Action,
                        property: name.clone(),
                    },
                    render_sim_trace(
                        prog,
                        path,
                        "action",
                        Some(&name),
                        &format!("Error: Action property {name} is violated."),
                    )?,
                ),
                PropBreach::NotBoolean(message) => {
                    action_property_error(prog, path, name, CheckError::NonBoolean(message), false)?
                }
                PropBreach::Raised(f) => {
                    let assert = matches!(f, Fault::Assert(_));
                    action_property_error(prog, path, name, CheckError::raised(f)?, assert)?
                }
            }
        }
        SimFail::Fault(_) => unreachable!("a fault stops the simulation before it is reported"),
    })
}

/// The verdict and trace of a `[][A]_v` conjunct `name` whose evaluation raised `message`
/// on the last step of `path`
fn action_property_error(
    prog: &Program,
    path: &[(Vec<Value>, Option<Label>)],
    name: String,
    message: CheckError,
    assert: bool,
) -> R<(Verdict, Trace)> {
    let trace = render_sim_trace(
        prog,
        path,
        "action property evaluation",
        Some(&name),
        &format!("Error: Evaluating action property {name} failed."),
    )?;
    Ok((
        Verdict::ActionPropertyError {
            property: name,
            message,
            cause: if assert {
                crate::check::NextCause::Assert
            } else {
                crate::check::NextCause::Eval
            },
            keep_call_stack: warpspec_abi::check_order::KeepCallStack::Kept,
        },
        trace,
    ))
}

/// Whether the CONSTRAINT keeps `next`, read at TLC level `level`
fn check_constraint<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    next: &[Value],
    level: u64,
) -> Result<bool, (Pruner, Fault)> {
    m.level.set(level);
    for c in &prog.plan.constraints {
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
    Ok(true)
}

/// Whether the ACTION_CONSTRAINT keeps the step `cur -> next`, read at the level `level` of
/// the state the step leaves
fn check_action_constraint<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    cur: &[Value],
    next: &[Value],
    level: u64,
) -> Result<bool, (Pruner, Fault)> {
    m.level.set(level);
    let cx = Ctx::succ(Some(cur), St::Full(next));
    for c in &prog.plan.action_constraints {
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
    Ok(true)
}

fn check_invariants<'a>(
    m: &Machine<'a>,
    props: &crate::live::ResolvedProps<'a>,
    state: &[Value],
    level: u64,
) -> Result<Option<(usize, SimBreach)>, Fault> {
    m.level.set(level);
    for (idx, inv) in props.invariants.iter().enumerate() {
        match m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(state))) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some((idx, SimBreach::False))),
            Ok(v) => {
                return Ok(Some((
                    idx,
                    SimBreach::Error(CheckError::NonBoolean(format!(
                        "Invariant evaluated to non-Boolean {v}"
                    ))),
                )));
            }
            Err(f) if f.is_refusal() => return Err(f),
            Err(f) => return Ok(Some((idx, SimBreach::Error(CheckError::raised(f)?)))),
        }
    }
    Ok(None)
}

fn check_action_props<'a>(
    m: &Machine<'a>,
    props: &crate::live::ResolvedProps<'a>,
    cur: &[Value],
    next: &[Value],
    level: u64,
) -> Result<Option<(usize, PropBreach)>, Fault> {
    m.level.set(level);
    let cx = Ctx::succ(Some(cur), St::Full(next));
    for (idx, prop) in props.action_props.iter().enumerate() {
        match m.eval(prop.expr, &prop.env, &cx) {
            Ok(Value::Bool(true)) => {}
            Ok(Value::Bool(false)) => return Ok(Some((idx, PropBreach::False))),
            Ok(v) => {
                return Ok(Some((
                    idx,
                    PropBreach::NotBoolean(format!("Action property evaluated to non-Boolean {v}")),
                )));
            }
            Err(f) if f.is_refusal() => return Err(f),
            Err(f) => return Ok(Some((idx, PropBreach::Raised(f)))),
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
) -> R<Trace> {
    let mut text = String::from(heading);
    text.push('\n');
    // TLC prints a lone initial state that fails a check as that state alone, but traces a
    // deadlock or an error computing a successor as a behavior, even of one state
    let behavior = path.len() > 1 || matches!(kind, "deadlock" | "next evaluation");
    if behavior {
        text.push_str("Error: The behavior up to this point is:\n");
    }
    let mut steps = Vec::with_capacity(path.len());
    for (i, (st, label)) in path.iter().enumerate() {
        let action = label.as_ref().map_or("Initial predicate", |l| &*l.name);
        if behavior {
            text.push_str(&format!("State {}: <{action}>\n", i + 1));
        }
        let (shown, vars, tla) = show_state(prog, st.iter().map(Some))?;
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
    Ok(Trace {
        recovery: None,
        text: text.trim_end().to_string(),
        json: json!({
            "trace": steps,
            "violation": {"kind": kind, "name": name},
        }),
    })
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::{LoadMode, Options, load};
    use std::path::Path;

    #[test]
    fn simulation_reuses_dead_closures_and_keeps_constant_ones() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Simulate { seed: None },
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let sim = SimOptions {
            startup_seed: 1,
            traces: 512,
            depth: 4,
            seed: 1,
            replay: None,
            refuse_draws: false,
            file: None,
            workers: 1,
            per_worker: None,
        };
        let report = run_inner(&m, &prog, &sim, Instant::now()).unwrap();
        assert_eq!(report.verdict, Verdict::Passed);
        assert_eq!(report.stats.traces_completed, 512);
        assert_eq!(report.stats.states_generated, 2049);
        for size in [m.lazy_funs.borrow().len(), m.lazy_filters.borrow().len()] {
            assert!(
                (3..=12).contains(&size),
                "{size} slots for a constant, a property and at most two closures per state"
            );
        }
    }
}
