//! The walk of a simulation: Init once, then each behavior's steps, checks and finished trace
//!
//! A collection after each behavior roots what the checks and the temporal plan captured
//! ([`ClosureRoots`]), as every later behavior reads both

use std::time::Instant;

use super::checks::{
    SimBreach, SimFail, SimInit, SimStep, render_sim_trace, step_failure, unlisted_state,
    untraceable_failure, untraceable_step,
};
use super::choice::{Draw, generate_one, generation_effects};
use super::evidence::{Claimed, Position, Witness, invalid};
use super::{Replacement, SimOptions, SimStats, WalkKind, WalkResult, Walked, mean, rate};
use crate::action::{Act, Label, Sink, Succ, action_states, enumerate_init, enumerate_named};
use crate::check::{
    CheckError, Cursor, InitStep, InitTotals, InvariantErrorAt, NextCause, PrintPhase,
    PropertyKind, StateCheck, Stop, Verdict, mismatch, replay_matches, stop_without_verdict,
};
use crate::constraints::Asked;
use crate::diag::sim_behavior_file;
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{ClosureRoots, Machine, Stage, TemporalRoots};
use crate::fingerprint::normalize;
use crate::live::{self, Nodes, Recorder};
use crate::memory::BudgetedVec;
use crate::startup::Started;
use crate::value::Value;
use warpspec_abi::check_order::{
    CheckMode, Fate, InitChecks, KeepCallStack, SuccChecks, walk_init, walk_successor,
};
use warpspec_abi::walk::Rng;
use warpspec_value::TlcError;

pub(super) fn walk<'a>(
    m: &Machine<'a>,
    started: Started<'a>,
    sim: &SimOptions,
    kind: WalkKind,
    files: &mut Vec<crate::HeldWrite>,
    witness: Option<&Witness>,
) -> Result<WalkResult, Stop> {
    let searching = Instant::now();
    let prog = m.prog;
    let Started {
        init: init_expr,
        props,
        plan: mut temporal,
        exec,
        ..
    } = started;
    let generate = kind == WalkKind::Generate;
    let mode = match kind {
        WalkKind::Generate => CheckMode::Generate,
        WalkKind::Simulate => CheckMode::Simulate,
    };
    let temporal_checks = temporal.as_ref().map_or(0, |plan| plan.checks.len());
    // Init must finish all writes at level zero before the first invariant
    let mut raw_init: BudgetedVec<Option<Vec<Value>>> = BudgetedVec::new();
    let mut buf: Vec<Option<Value>> = vec![None; prog.hir.vars.len()];
    m.enter_stage(Stage::Init);
    let init_res = {
        let mut ordinal = 0;
        let mut emit = |vars: &[Option<Value>], _: &Act| {
            let state = Succ::complete(vars);
            m.budget().tick()?;
            if let Some(w) = witness {
                let t = state.ok_or_else(mismatch)?;
                if ordinal != w.ordinal {
                    ordinal += 1;
                    return Ok(true);
                }
                if !replay_matches(m.budget(), t.iter(), &w.initial)? {
                    return Err(mismatch());
                }
            }
            raw_init.push(
                state.map(|t| t.iter().cloned().collect()),
                Some(&m.limits.memory),
                || "simulation initial states".into(),
            )?;
            Ok(witness.is_none())
        };
        let mut sink = Sink::Batch(&mut emit);
        enumerate_init(m, init_expr, &mut buf, &mut sink, None)
    };
    m.enter_stage(Stage::Search);
    if witness.is_some() && init_res.is_ok() && raw_init.is_empty() {
        return Err(invalid());
    }

    let initial_stats = |states_generated| {
        let seconds = searching.elapsed().as_secs_f64();
        SimStats {
            temporal_checks,
            states_generated,
            failing_trace: Some(0),
            seconds,
            states_per_s: rate(states_generated, seconds),
            ..Default::default()
        }
    };
    if let Err(e) = init_res {
        return Ok(WalkResult {
            verdict: Verdict::InitError {
                message: CheckError::raised(e.fault).map_err(crate::check::stop)?,
                at: InitStep::Predicate,
            },
            stats: initial_stats(0),
            trace: None,
            walked: Walked::Nothing,
        });
    }

    let mut init_states: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut states_generated: u64 = raw_init.len() as u64;
    for state in raw_init.drain(..) {
        let Some(st_vals) = state else {
            return Ok(WalkResult {
                verdict: Verdict::InitError {
                    message: CheckError::Incomplete("current state is not a legal state".into()),
                    at: InitStep::Incomplete,
                },
                stats: initial_stats(states_generated),
                trace: None,
                walked: Walked::Nothing,
            });
        };
        let mut checks = SimInit {
            m,
            props: &props,
            state: &st_vals,
        };
        let failed = match walk_init(mode, &mut checks) {
            Ok(fate) => Ok(fate),
            Err((_, SimFail::Fault(f))) => return Err(stop_without_verdict(f)),
            Err((_, fail)) => Err(fail),
        };
        let kept = match failed {
            Ok(Fate::Kept) => true,
            Ok(Fate::Pruned) => false,
            Ok(Fate::Seen) => unreachable!("TLC's simulator puts no state in a fingerprint set"),
            Err(fail) => {
                let failed = Walked::Initial(st_vals.as_slice().into());
                // as on a successor, only an effect-free constraint may annotate a violation
                let pruned = matches!(fail, SimFail::Invariant(_, SimBreach::False))
                    && m.state_constraints().all(|c| prog.uses.expr(c).is_pure())
                    && matches!(checks.constraint(), Ok(false));
                let (verdict, mut trace) = match fail {
                    SimFail::Constraint(_, f) => (
                        Verdict::InitError {
                            message: CheckError::raised(f.clone()).map_err(crate::check::stop)?,
                            at: InitStep::State(StateCheck::Constraint, InitTotals::SoFar),
                        },
                        render_sim_trace(
                            m,
                            &[(st_vals, None)],
                            "init evaluation",
                            None,
                            &format!("Error: Evaluating constraint failed: {}", f.message()),
                        )
                        .map_err(stop_without_verdict)?,
                    ),
                    SimFail::Invariant(inv_idx, breach) => {
                        let name = props.invariants[inv_idx].name.clone();
                        match breach {
                            SimBreach::False => (
                                Verdict::Violated {
                                    invariant: name.clone(),
                                },
                                render_sim_trace(
                                    m,
                                    &[(st_vals, None)],
                                    "invariant",
                                    Some(&name),
                                    &format!(
                                        "Error: Invariant {name} is violated by the initial state:"
                                    ),
                                )
                                .map_err(stop_without_verdict)?,
                            ),
                            SimBreach::Error(message) => (
                                Verdict::InvariantError {
                                    invariant: name.clone(),
                                    message,
                                    at: InvariantErrorAt::Initial(InitTotals::SoFar),
                                },
                                render_sim_trace(
                                    m,
                                    &[(st_vals, None)],
                                    "invariant evaluation error",
                                    Some(&name),
                                    &format!("Error: Evaluating invariant {name} failed."),
                                )
                                .map_err(stop_without_verdict)?,
                            ),
                        }
                    }
                    SimFail::Property(..) | SimFail::Fault(_) => {
                        unreachable!(
                            "properties run on the retained batch and faults returned above"
                        )
                    }
                };
                if pruned {
                    trace.prune(0);
                }
                return Ok(WalkResult {
                    verdict,
                    stats: initial_stats(states_generated),
                    trace: Some(trace),
                    walked: failed,
                });
            }
        };
        if kept {
            init_states
                .push(st_vals, Some(&m.limits.memory), || {
                    "simulation kept initial states".into()
                })
                .map_err(stop_without_verdict)?;
        }
    }

    if mode.retained_init_properties() && !props.init_props.is_empty() {
        let failure = m.rehearse_init(|| {
            init_states.iter().find_map(|state| {
                SimInit {
                    m,
                    props: &props,
                    state,
                }
                .initial_properties()
                .err()
                .map(|failure| (state, failure))
            })
        });
        if let Some((state, failure)) = failure {
            let (k, breach) = match failure {
                SimFail::Property(k, breach) => (k, breach),
                SimFail::Fault(f) => return Err(stop_without_verdict(f)),
                SimFail::Constraint(..) | SimFail::Invariant(..) => {
                    unreachable!("initial properties cannot fail a constraint or invariant")
                }
            };
            let (verdict, trace) = match breach {
                crate::check::Breach::False => {
                    let name = props.init_props[k].name.clone();
                    (
                        Verdict::PropertyViolated {
                            kind: PropertyKind::Initial,
                            property: name.clone(),
                        },
                        render_sim_trace(
                            m,
                            &[(state.clone(), None)],
                            "property",
                            Some(&name),
                            &format!("Error: Property {name} is violated by the initial state:"),
                        )
                        .map_err(stop_without_verdict)?,
                    )
                }
                crate::check::Breach::Error { message, .. } => {
                    let atom = props.init_props[k].atom();
                    (
                        Verdict::InitPropertyError {
                            atom: atom.clone(),
                            message,
                            totals: InitTotals::SoFar,
                        },
                        render_sim_trace(
                            m,
                            &[(state.clone(), None)],
                            "initial property evaluation error",
                            Some(&atom),
                            &format!("Error: Evaluating property {atom} failed."),
                        )
                        .map_err(stop_without_verdict)?,
                    )
                }
            };
            return Ok(WalkResult {
                verdict,
                stats: initial_stats(states_generated),
                trace: Some(trace),
                walked: Walked::Initial(state.as_slice().into()),
            });
        }
    }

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

    // Once trace workers start, TLCGet("diameter") returns the worker's trace count, which
    // depends on worker scheduling; refuse cleanly during trace walks
    if let Some(w) = witness
        && (matches!(w.end, Claimed::Init(_)) || init_states.is_empty())
    {
        return Err(invalid());
    }
    start_behaviors(m);
    if init_states.is_empty() {
        return Err(Stop::Unsupported(
            "no initial state satisfies Init and the CONSTRAINT, so --simulate has no behavior to walk".into(),
        ));
    }

    // the simulator normalizes the initial states once, so every behavior starts from sorted
    // values, and a set whose members do not compare ends the run here
    let sorted = normalize(init_states.as_slice().iter().flatten(), m.budget());
    match sorted.map_err(|f| (TlcError::of(&f), f)) {
        Ok(()) => {}
        Err((Some(error), _)) => {
            return Ok(WalkResult {
                verdict: Verdict::SpecError {
                    message: error.to_string(),
                },
                stats: initial_stats(states_generated),
                trace: None,
                walked: Walked::Nothing,
            });
        }
        Err((None, f)) => return Err(stop_without_verdict(f)),
    }

    if sim.refuse_draws && init_states.len() > 1 {
        return Err(Stop::Unsupported(
            "warpspec does not reproduce the draws of TLC's simulator for -seed: multiple initial states".into(),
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

    let action_count = m.actions.get().expect("startup split").len();
    let multi_action = action_count > 1;
    let pure_constraints = m
        .state_constraints()
        .chain(m.action_constraints(Asked::All))
        .all(|c| prog.uses.expr(c).is_pure());
    let next_uses = prog
        .plan
        .next
        .as_ref()
        .map_or(crate::uses::Uses::NONE, |e| prog.uses.expr(e));
    if generate && (!pure_constraints || (multi_action && next_uses.observable())) {
        return Err(generation_effects());
    }
    if sim.replay.is_some()
        && exec
            .successors
            .any_of(crate::uses::Uses::DRAWS.with(crate::uses::Uses::WRITES_REGISTERS))
    {
        return Err(Stop::Unsupported(
            "replay with random draws or register writes shared between behaviors".into(),
        ));
    }
    let mut traces_completed: u64 = 0;
    let mut max_depth_reached: u64 = 0;
    let mut total_depth: u128 = 0;
    let workers = u64::from(sim.workers.max(1));

    for trace_id in trace_range {
        let roots = ClosureRoots {
            states: init_states.as_slice(),
            checks: &props,
            temporal: temporal
                .as_ref()
                .map_or(TemporalRoots::Unread, TemporalRoots::Plan),
        };
        m.reclaim_closures(roots).map_err(stop_without_verdict)?;
        if m.expired() {
            return Err(Stop::Limit("simulation time limit reached".into()));
        }
        let mut rng = Rng::for_trace(sim.seed, trace_id);
        let mut retries = Rng::retries(sim.seed, trace_id);
        let init_idx = if let Some(w) = witness {
            // only the selected initial occurrence was retained for replay
            if !w.draws(rng.below(w.kept)) {
                return Err(invalid());
            }
            0
        } else {
            rng.below(init_states.len() as u64) as usize
        };

        let mut path: BudgetedVec<(Vec<Value>, Option<Label>)> = BudgetedVec::new();
        path.push(
            (init_states[init_idx].clone(), None),
            Some(&m.limits.memory),
            || "simulation trace path".into(),
        )
        .map_err(stop_without_verdict)?;
        let mut steps_taken: u64 = 0;

        for step in 0..sim.depth {
            let cur_depth = step + 1;
            let cur = path.as_slice().last().expect("path non-empty").0.clone();
            let _level = m.at_level(cur_depth);
            buf.iter_mut().for_each(|x| *x = None);

            let prints_before = m.output.prints.len();
            let changed_before = m.output.changed_world.get();
            let regs_before = if sim.refuse_draws && multi_action {
                Some(m.registers.values.borrow().clone())
            } else {
                None
            };

            let mut kept_succs = BudgetedVec::new();
            let endpoint = witness.filter(|w| step == w.steps.len() as u64);
            let mut step_fail = None;
            let mut step_emitted: u64 = 0;

            let step_res = {
                #[derive(Clone, Copy, PartialEq, Eq)]
                enum VisitStep {
                    Pruned,
                    Kept,
                    Failed,
                }
                let mut visit = |next_vals: Vec<Value>,
                                 act: &Act,
                                 emission: u64|
                 -> Result<VisitStep, Fault> {
                    m.budget().tick()?;
                    let position = Position {
                        action: act.split(),
                        emission,
                    };
                    if let Some(w) = endpoint {
                        w.successor(m, step_emitted, position, &next_vals)?;
                    }
                    step_emitted += 1;
                    states_generated = states_generated.checked_add(1).ok_or_else(|| {
                        Fault::unsupported("simulation state count exceeds 64 bits")
                    })?;
                    // TLC draws an action before checking its successors in generation order
                    if sim.refuse_draws && multi_action && step_emitted > 1 {
                        return Err(Fault::unsupported(
                            "warpspec does not reproduce the draws of TLC's simulator for -seed: a step choice that depends on TLC's RNG",
                        ));
                    }
                    let label = act.label();
                    // TLC's simulator checks the successor's invariants and `[][A]_v`
                    // conjuncts before its CONSTRAINT and ACTION_CONSTRAINT
                    // (`CheckMode::Simulate`), and stops at the first that fails
                    let mut checks = SimStep {
                        m,
                        props: &props,
                        cur: &cur,
                        next: &next_vals,
                        level: cur_depth,
                    };
                    let fail = match walk_successor(mode, &mut checks) {
                        Ok(Fate::Kept) => {
                            kept_succs.push(
                                (next_vals, label, position),
                                Some(&m.limits.memory),
                                || "simulation step successors".into(),
                            )?;
                            return Ok(VisitStep::Kept);
                        }
                        Ok(Fate::Pruned) => return Ok(VisitStep::Pruned),
                        Ok(Fate::Seen) => {
                            unreachable!("TLC's simulator puts no state in a fingerprint set")
                        }
                        Err((_, SimFail::Fault(f))) => return Err(f),
                        Err((_, fail)) => fail,
                    };
                    if step_fail.is_none() {
                        let mut fail_path = path.as_slice().to_vec();
                        // TLC's simulator traces a constraint's error up to the
                        // successor's source, and any other failure through it
                        let successor = !matches!(fail, SimFail::Constraint(..));
                        // a pure constraint can annotate the witness but cannot replace the first failure
                        let pruned = successor
                            && pure_constraints
                            && matches!(
                                checks.constraint().and_then(|kept| if kept {
                                    checks.action_constraint()
                                } else {
                                    Ok(false)
                                }),
                                Ok(false)
                            );
                        let untraceable = match successor {
                            true => untraceable_step(m, &fail_path, &next_vals)?,
                            false => None,
                        };
                        let replaced = match untraceable {
                            Some(f) => {
                                let (verdict, trace) =
                                    untraceable_failure(m, Some(&act.name), f, &fail_path)?;
                                let walked = Walked::finite(&fail_path);
                                Some(Replacement {
                                    verdict,
                                    trace,
                                    walked,
                                })
                            }
                            None => None,
                        };
                        if successor {
                            fail_path.push((next_vals, Some(label)));
                        }
                        let walked = Walked::replaced(&fail_path, replaced);
                        let (verdict, mut trace) = step_failure(m, &props, act, fail, &fail_path)?;
                        if pruned {
                            trace.prune(fail_path.len() - 1);
                        }
                        step_fail = Some((verdict, trace, walked));
                    }
                    Ok(VisitStep::Failed)
                };
                if generate {
                    let mut visit_bool = |vals: Vec<Value>, act: &Act, emission: u64| {
                        visit(vals, act, emission)
                            .map(|s| s != VisitStep::Failed || (sim.refuse_draws && multi_action))
                    };
                    generate_one(
                        m,
                        &cur,
                        &mut buf,
                        cur_depth,
                        Draw {
                            rng: &mut rng,
                            retries: &mut retries,
                            refuse: sim.refuse_draws,
                        },
                        &mut visit_bool,
                    )?
                } else if sim.refuse_draws && multi_action {
                    let mut cursor = Cursor::default();
                    let mut emit = |t: Succ<'_>, act: &Act, _: &Known| {
                        visit(
                            t.iter().cloned().collect(),
                            act,
                            cursor.advance(act.split())?,
                        )
                        .map(|_| true)
                    };
                    enumerate_named(m, &cur, &mut buf, &mut Sink::new(&mut emit))
                        .map_err(|fault| (fault, cursor))
                } else {
                    let order = rng.action_order(action_count);
                    let mut out = Ok(0);
                    for action_idx in order {
                        buf.fill(None);
                        let mut cursor = Cursor::default();
                        let mut action_done = false;
                        let mut emit = |t: Succ<'_>, act: &Act, _: &Known| {
                            let step = visit(
                                t.iter().cloned().collect(),
                                act,
                                cursor.advance(act.split())?,
                            )?;
                            if step != VisitStep::Pruned {
                                action_done = true;
                            }
                            Ok(step != VisitStep::Failed)
                        };
                        match action_states(
                            m,
                            &cur,
                            &mut buf,
                            action_idx,
                            &mut Sink::new(&mut emit),
                        ) {
                            Ok(n) => {
                                out = Ok(n);
                                // TLC stops trying remaining actions once one supplies a kept successor
                                if action_done {
                                    break;
                                }
                            }
                            Err(fault) => {
                                out = Err((fault, cursor));
                                break;
                            }
                        }
                    }
                    out
                }
            };

            if let Some(w) = endpoint
                && step_emitted != w.generated()
            {
                return Err(invalid());
            }
            if let Err((e, mut cursor)) = step_res {
                if let Some(w) = endpoint
                    && let Claimed::Next(position, _) = w.end
                    && (e.split != Some(position.action)
                        || cursor
                            .advance(position.action)
                            .map_err(crate::check::stop)?
                            != position.emission)
                {
                    return Err(invalid());
                }
                return match e.fault {
                    f if f.is_refusal() => Err(crate::check::stop(f)),
                    _ if sim.refuse_draws && (multi_action || step_emitted > 0) => {
                        Err(Stop::Unsupported(
                            "warpspec does not reproduce the draws of TLC's simulator for -seed: a step where action order determines whether a fault or successor is observed".into(),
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
                            m,
                            &path,
                            "next evaluation",
                            e.action.as_deref(),
                            &format!("Error: Evaluating Next failed: {}", f.message()),
                        )
                        .map_err(stop_without_verdict)?;
                        let secs = searching.elapsed().as_secs_f64();
                        Ok(WalkResult {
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
                            walked: Walked::finite(&path),
                        })
                    }
                };
            }

            if let Some(before_regs) = regs_before
                && (m.output.prints.len() != prints_before
                    || m.output.changed_world.get() != changed_before
                    || *m.registers.values.borrow() != before_regs)
            {
                return Err(Stop::Unsupported(
                    "warpspec does not reproduce the draws of TLC's simulator for -seed: a multi-action step with runtime effects whose order depends on TLC's RNG".into(),
                ));
            }

            if let Some((verdict, trace, walked)) = step_fail {
                let secs = searching.elapsed().as_secs_f64();
                return Ok(WalkResult {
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
                    walked,
                });
            }
            if sim.refuse_draws && step_emitted > 1 {
                return Err(Stop::Unsupported(
                    "warpspec does not reproduce the draws of TLC's simulator for -seed: a successor choice that depends on TLC's RNG".into(),
                ));
            }

            if kept_succs.is_empty() {
                if prog.check_deadlock {
                    let trace =
                        render_sim_trace(m, &path, "deadlock", None, "Error: Deadlock reached.")
                            .map_err(stop_without_verdict)?;
                    let secs = searching.elapsed().as_secs_f64();
                    return Ok(WalkResult {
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
                        walked: Walked::finite(&path),
                    });
                }
                break;
            }

            let pick_idx = rng.pick(kept_succs.len());
            let last = kept_succs.len() - 1;
            kept_succs.as_mut_slice().swap(pick_idx, last);
            let (next_st, next_label, position) = kept_succs.pop().expect("non-empty kept_succs");
            if let Some(w) = witness {
                w.steps
                    .get(step as usize)
                    .ok_or_else(invalid)?
                    .verify(m, position, &next_st)
                    .map_err(crate::check::stop)?;
            }
            path.push((next_st, Some(next_label)), Some(&m.limits.memory), || {
                "simulation trace path".into()
            })
            .map_err(stop_without_verdict)?;
            steps_taken += 1;
        }

        if let Some(plan) = temporal.take() {
            if exec.temporal.observable() {
                return Err(Stop::Unsupported("simulated liveness with effects".into()));
            }
            if let Some(f) = unlisted_state(m, &path).map_err(stop_without_verdict)? {
                let (verdict, trace) =
                    untraceable_failure(m, None, f, &path).map_err(stop_without_verdict)?;
                let seconds = searching.elapsed().as_secs_f64();
                return Ok(WalkResult {
                    verdict,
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
                    trace: Some(trace),
                    walked: Walked::finite(&path),
                });
            }
            let mut graph = Recorder::new(plan, Nodes::States, &exec);
            if let Some(live::Violation {
                property,
                lasso,
                states: lasso_states,
                ..
            }) = check_behavior(m, &mut graph, &path).map_err(stop_without_verdict)?
            {
                let seconds = searching.elapsed().as_secs_f64();
                return Ok(WalkResult {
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
                    walked: Walked::Lasso(lasso_states),
                });
            }
            temporal = Some(graph.plan);
        }

        if let Some(prefix) = &sim.file {
            // TLC numbers the files independently for each worker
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
            files.push(
                sim_behavior_file(prefix, worker, local_id, m, &flat)
                    .map_err(stop_without_verdict)?,
            );
        }

        traces_completed += 1;
        max_depth_reached = max_depth_reached.max(steps_taken);
        total_depth += u128::from(steps_taken);
    }

    let secs = searching.elapsed().as_secs_f64();
    Ok(WalkResult {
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
        walked: Walked::Nothing,
    })
}

pub(super) fn start_behaviors(m: &Machine<'_>) {
    m.search.diameter.set(None);
    m.output.prints.enter(PrintPhase::Search);
}

/// LiveCheck.checkTrace merges repeated states of this walk, not states from other walks
fn check_behavior<'p>(
    m: &Machine<'p>,
    graph: &mut Recorder<'p>,
    path: &[(Vec<Value>, Option<Label>)],
) -> R<Option<live::Violation>> {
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
            graph.edge(m, from, to, label, None, live::StepRow::default())?;
        }
        // expanded adds TLC's stuttering edge even at the last state
        graph.expanded(m, from)?;
        graph.eval_source_state(m, from)?;
    }
    live::check(m, graph, None, live::Recovery::Own)
}
