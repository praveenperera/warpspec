//! Random-walk simulation on tier 0 (`warpspec-interp`), matching `crates/host/src/simulate.rs`
//! and TLC's `-simulate`. Init counts only when it finishes. Each initial state must
//! pass its invariants before its CONSTRAINT runs. WarpSpec then checks the initial
//! PROPERTY predicates on every retained state, which TLC omits. The simulator walks
//! `traces` behaviors (or `--replay N`) of up to `depth` steps seeded with SplitMix64 by
//! `(seed, trace_id)`, checks each successor in that order too (invariants and `[][A]_v` action
//! properties before the CONSTRAINT and ACTION_CONSTRAINT), then deadlock, and optionally
//! writes behaviors to `{prefix}_{worker}_{id}`.

use std::path::PathBuf;
use std::time::Instant;
use warpspec_abi::check_order::KeepCallStack;
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::wire::claim;

use serde_json::json;
use warpspec_abi::check_order::{
    CheckMode, Fate, InitChecks, SuccChecks, walk_init, walk_successor,
};

use crate::action::{
    Act, Label, NextFault, Sink, Succ, action_states, enumerate_init, enumerate_named,
};
use crate::check::{
    CheckError, Cursor, InitStep, InitTotals, InitialAction, InvariantErrorAt, Limits, NextCause,
    PropertyKind, Pruner, Replay, Stop, Trace, Verdict, mismatch, replay_matches,
    stop_without_verdict,
};
use crate::check::{PrintLog, PrintPhase};
use crate::constraints::Asked;
use crate::diag::sim_behavior_file;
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
    pub prints: PrintLog,
    pub notes: Vec<String>,
    pub changed_world: bool,
    /// Choices an independent run may make differently
    pub draws: Draws,
    /// Inputs for finalizers or the reason replay is unavailable
    pub replay_inputs: Result<crate::ReplayInputs, String>,
}

use crate::list::List;
use crate::startup::{Begun, Started};
use warpspec_abi::walk::Rng;

/// How a behavior chooses its next state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkKind {
    /// Check every emission before choosing a kept successor
    Simulate,
    /// Check only the chosen candidate, retrying pruned successors
    Generate,
}

/// Options for a single startup, search and finalization
#[derive(Debug)]
pub struct WalkPlan {
    /// Choices and bounds for this run
    pub options: SimOptions,
    /// Which successors to check
    pub kind: WalkKind,
    /// Signed total TLC reports even for a nonpositive per-worker limit
    pub configured_traces: i64,
    /// Original aril for replay
    pub aril: i64,
}

/// Settings and the result visible to TLCGet, on the run's machine
#[derive(Clone, Copy, Debug)]
pub(crate) struct WalkContext {
    pub kind: WalkKind,
    pub traces: i64,
    pub depth: u64,
    pub completed: Option<u64>,
}

/// The walk counts and replay settings of a finalized simulation
#[derive(Debug)]
pub struct Simulation {
    /// Seed before applying the aril
    pub seed: u64,
    /// Offset used only by the behavior streams
    pub aril: i64,
    /// Requested behaviors across all workers
    pub traces: u64,
    /// Maximum number of steps after Init
    pub depth: u64,
    /// Counts for the completed prefix and first failure
    pub stats: SimStats,
    /// Completed behavior files awaiting publication
    pub files: Vec<crate::HeldWrite>,
}

pub(crate) struct WalkResult {
    pub verdict: Verdict,
    pub stats: SimStats,
    pub trace: Option<Trace>,
    pub walked: Walked,
}

/// The states a simulation ended with, which TLC prints and gives its POSTCONDITIONs
pub(crate) enum Walked {
    /// No behavior failed, or Init failed before it gave a state
    Nothing,
    /// An initial state that fails a check before any behavior starts
    Initial(List<Value>),
    /// The behavior to a failure
    Finite {
        states: Vec<List<Value>>,
        /// The action into each state after the first
        actions: Vec<Option<Label>>,
    },
    /// A behavior that violates a temporal property
    Lasso(crate::finalize::LassoStates),
}

impl Walked {
    fn finite(path: &[(Vec<Value>, Option<Label>)]) -> Self {
        Self::Finite {
            states: (path.iter().map(|(state, _)| state.as_slice().into())).collect(),
            actions: path.iter().skip(1).map(|(_, by)| by.clone()).collect(),
        }
    }

    pub(crate) fn states(&self) -> &[List<Value>] {
        match self {
            Self::Nothing => &[],
            Self::Initial(state) => std::slice::from_ref(state),
            Self::Finite { states, .. } => states,
            Self::Lasso(lasso) => &lasso.states,
        }
    }
}

pub(crate) fn begin<'p>(m: &Machine<'p>, notes: &mut Vec<String>) -> Result<Begun<'p>, Stop> {
    let prog = m.prog;
    m.output
        .messages
        .borrow_mut()
        .modules
        .clone_from(&prog.modules);
    let settled = |e: StartupFail| {
        Ok(Begun::Settled {
            verdict: e.into_verdict()?,
            under_symmetry: None,
        })
    };
    let Prepared { init, props, perms } = match prepare(m) {
        Ok(p) => p,
        Err(e) => return settled(e),
    };
    if prog.possible {
        return Err(Stop::Unsupported("the cfg's _POSSIBLE".into()));
    }
    notes.extend(props.notes.iter().cloned());
    let plan = match Plan::build(m, &props.temporal) {
        Ok(plan) => plan,
        Err(e) => return settled(e.into()),
    };
    m.output.messages.borrow_mut().temporal = plan.as_ref().map(|p| p.schedule.solutions.len());
    m.search.diameter.set(Some(0));
    m.output.prints.enter(PrintPhase::Assumptions);
    if let Some((message, error)) = check_assumptions(m)? {
        return Ok(Begun::Settled {
            verdict: Verdict::Assumption { message, error },
            under_symmetry: None,
        });
    }
    let Some(init) = init.filter(|_| !prog.hir.vars.is_empty()) else {
        // the exhaustive search passes with zero states, but TLC's simulator stops here (exit 255)
        return Err(Stop::Unsupported(
            "a spec with no variables has no initial state, so a random walk has no behavior"
                .into(),
        ));
    };
    // TLC's simulator keeps each state's action, so its traces name where the spec writes it
    m.output.messages.borrow_mut().initial_action =
        prog.last_init.as_ref().map(|init| InitialAction {
            name: init.name.clone(),
            at: init.loc.location(),
        });
    if let Some(actions) = m.actions.get() {
        m.name_actions(actions);
    }
    crate::finalize::admit_view(m)?;
    let exec = crate::uses::ExecutionPlan::new(m, &props);
    Ok(Begun::Searching(Box::new(Started {
        init,
        props,
        plan,
        exec,
        under_symmetry: None,
        perms,
    })))
}

/// Runs random-walk simulation on `prog`.
pub(crate) fn run<'p>(
    prog: &'p Program,
    authority: crate::capability::Authority<'p>,
    sim: &SimOptions,
    limits: Limits,
    stack: usize,
) -> Result<SimReport, Stop> {
    let start = Instant::now();
    let cutoff = crate::value::Cutoff {
        deadline: std::cell::Cell::new(limits.max_elapsed.map(|d| start + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let r = run_inner(&m, prog, sim, start);
    let found = crate::check::settle_result(&m, &limits, r)?;
    Ok(SimReport {
        verdict: found.verdict,
        stats: found.stats,
        trace: found.trace,
        prints: m.output.prints.take(),
        notes: found.notes,
        changed_world: m.output.changed_world.get(),
        draws: m.random.draws.get(),
        replay_inputs: m.take_replay_inputs(),
    })
}

// leave output with the machine until the resource checks can no longer stop the run
struct SimResult {
    verdict: Verdict,
    stats: SimStats,
    trace: Option<Trace>,
    notes: Vec<String>,
}

fn run_inner<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    sim: &SimOptions,
    start: Instant,
) -> Result<SimResult, Stop> {
    let mut notes = prog.notes.clone();
    let (verdict, stats, trace) = match begin(m, &mut notes)? {
        Begun::Settled { verdict, .. } => (verdict, SimStats::default(), None),
        Begun::Searching(started) => {
            let mut files = Vec::new();
            let found = search(m, *started, sim, WalkKind::Simulate, start, &mut files)?;
            for file in files {
                m.authority
                    .output_file(&file.path)
                    .map_err(Stop::Unsupported)?
                    .write_creating_parents(&file.data)
                    .map_err(|e| {
                        Stop::Fault(format!(
                            "write simulated trace {}: {e}",
                            file.path.display()
                        ))
                    })?;
            }
            (found.verdict, found.stats, found.trace)
        }
    };
    Ok(SimResult {
        verdict,
        stats,
        trace,
        notes,
    })
}

pub(crate) fn search<'a>(
    m: &Machine<'a>,
    started: Started<'a>,
    sim: &SimOptions,
    kind: WalkKind,
    start: Instant,
    files: &mut Vec<crate::HeldWrite>,
) -> Result<WalkResult, Stop> {
    walk(m, started, sim, kind, start, files, None)
}

fn walk<'a>(
    m: &Machine<'a>,
    started: Started<'a>,
    sim: &SimOptions,
    kind: WalkKind,
    start: Instant,
    files: &mut Vec<crate::HeldWrite>,
    witness: Option<&Witness>,
) -> Result<WalkResult, Stop> {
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
        let seconds = start.elapsed().as_secs_f64();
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
                            at: InitStep::State(InitTotals::SoFar),
                        },
                        render_sim_trace(
                            prog,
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
                                    prog,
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
                                    prog,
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
                    trace.json["trace"][0]["pruned"] = json!(true);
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
        let failure = rehearse_initial_properties(m, || {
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
                            prog,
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
                            prog,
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
        m.reclaim_closures(init_states.as_slice(), &props)
            .map_err(stop_without_verdict)?;
        if m.expired() {
            return Err(Stop::Limit("simulation time limit reached".into()));
        }
        let mut rng = Rng::for_trace(sim.seed, trace_id);
        let mut retries = Rng::retries(sim.seed, trace_id);
        let init_idx = if let Some(w) = witness {
            // only the selected initial occurrence was retained for replay
            if rng.below(w.initial_count) != w.ordinal {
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
            let mut step_fail: Option<(Verdict, Trace)> = None;
            let mut step_emitted: u64 = 0;
            let mut failed_walk = Walked::Nothing;

            let step_res = {
                #[derive(Clone, Copy, PartialEq, Eq)]
                enum VisitStep {
                    Pruned,
                    Kept,
                    Failed,
                }
                let mut visit = |next_vals: Vec<Value>, act: &Act, emission: u64| {
                    (|| -> Result<VisitStep, Fault> {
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
                            Ok(Fate::Kept) => None,
                            Ok(Fate::Pruned) => return Ok(VisitStep::Pruned),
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
                                if successor {
                                    fail_path.push((next_vals, Some(label)));
                                }
                                failed_walk = Walked::finite(&fail_path);
                                let (verdict, mut trace) =
                                    step_failure(prog, &props, act, fail, &fail_path)?;
                                if pruned {
                                    trace.json["trace"][fail_path.len() - 1]["pruned"] =
                                        json!(true);
                                }
                                step_fail = Some((verdict, trace));
                            }
                            return Ok(VisitStep::Failed);
                        }
                        kept_succs.push(
                            (next_vals, label, position),
                            Some(&m.limits.memory),
                            || "simulation step successors".into(),
                        )?;
                        Ok(VisitStep::Kept)
                    })()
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
                            prog,
                            &path,
                            "next evaluation",
                            e.action.as_deref(),
                            &format!("Error: Evaluating Next failed: {}", f.message()),
                        )
                        .map_err(stop_without_verdict)?;
                        let secs = start.elapsed().as_secs_f64();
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

            if let Some((verdict, trace)) = step_fail {
                let secs = start.elapsed().as_secs_f64();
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
                    walked: failed_walk,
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
                        render_sim_trace(prog, &path, "deadlock", None, "Error: Deadlock reached.")
                            .map_err(stop_without_verdict)?;
                    let secs = start.elapsed().as_secs_f64();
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
            let counters = crate::uses::ExecutionPlan::new(m, &props).counters;
            let mut graph = Recorder::new(plan, false, counters);
            if exec.temporal.observable() {
                return Err(Stop::Unsupported("simulated liveness with effects".into()));
            }
            if let Some(live::Violation {
                property,
                lasso,
                states: lasso_states,
                ..
            }) = check_behavior(m, &mut graph, &path).map_err(stop_without_verdict)?
            {
                let seconds = start.elapsed().as_secs_f64();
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
                sim_behavior_file(prefix, worker, local_id, prog, &flat)
                    .map_err(stop_without_verdict)?,
            );
        }

        traces_completed += 1;
        max_depth_reached = max_depth_reached.max(steps_taken);
        total_depth += u128::from(steps_taken);
    }

    let secs = start.elapsed().as_secs_f64();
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

fn rehearse_initial_properties<T>(m: &Machine<'_>, check: impl FnOnce() -> T) -> T {
    let prints = m.output.prints.len();
    let registers = m.registers.values.clone();
    let writes = m.registers.writes.get();
    let cache = m.tlc_cache.values.clone();
    let rng = m.rng_state();
    let draws = m.random.draws.get();
    let enumerable = m.random.enumerable.get();

    let result = check();

    m.output.prints.truncate(prints);
    m.registers.values.swap(&registers);
    m.registers.writes.set(writes);
    m.tlc_cache.values.swap(&cache);
    m.set_rng_state(rng);
    m.random.draws.set(draws);
    m.random.enumerable.set(enumerable);
    result
}

fn start_behaviors(m: &Machine<'_>) {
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
            graph.edge(m, from, to, label, None)?;
        }
        // expanded adds TLC's stuttering edge even at the last state
        graph.expanded(m, from)?;
        graph.eval_source_state(m, from)?;
    }
    live::check(m, graph, None, live::Recovery::Own)
}

fn generation_effects() -> Stop {
    Stop::Unsupported(
        "warpspec -generate cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"
            .into(),
    )
}

struct Draw<'a> {
    rng: &'a mut Rng,
    retries: &'a mut Rng,
    refuse: bool,
}

/// Keep choice and retry draws separate so pruning cannot shift a later kept-state draw
fn generate_one(
    m: &Machine<'_>,
    cur: &[Value],
    buf: &mut Vec<Option<Value>>,
    level: u64,
    draw: Draw<'_>,
    visit: &mut impl FnMut(Vec<Value>, &Act, u64) -> R<bool>,
) -> Result<Result<u64, (NextFault, Cursor)>, Stop> {
    let mut kept = Vec::new();
    let mut other = Vec::new();
    let mut emitted = 0usize;
    for index in 0..m.actions.get().expect("startup split").len() {
        buf.fill(None);
        let mut cursor = Cursor::default();
        let mut collect = |t: Succ<'_>, act: &Act, _: &Known| {
            m.budget().tick()?;
            emitted += 1;
            let state: Vec<_> = t.iter().cloned().collect();
            // only effect-free constraints classify draws; the selected check owns any error
            let eligible = check_constraint(m, &state, level + 1).and_then(|ok| {
                if ok {
                    check_action_constraint(m, cur, &state, level)
                } else {
                    Ok(false)
                }
            });
            let _level = m.at_level(level);
            let item = (state, act.clone(), cursor.advance(act.split())?);
            if matches!(eligible, Ok(true)) {
                kept.push(item);
            } else {
                other.push(Ok(item));
            }
            Ok(true)
        };
        if let Err(e) = action_states(m, cur, buf, index, &mut Sink::new(&mut collect)) {
            if e.fault.is_refusal() {
                return Err(crate::check::stop(e.fault));
            }
            other.push(Err((e, cursor)));
        }
    }
    if emitted > 1
        && m.prog
            .plan
            .next
            .as_ref()
            .is_some_and(|e| m.prog.uses.expr(e).observable())
    {
        return Err(generation_effects());
    }
    if draw.refuse && kept.len() + other.len() > 1 {
        return Err(Stop::Unsupported("warpspec does not reproduce the draws of TLC's simulator for -seed: multiple generation candidates".into()));
    }
    let chosen = draw.rng.pick(kept.len());
    while let Some(i) = draw.retries.retry(kept.len(), other.len()) {
        let (state, act, emission) = match other.swap_remove(i) {
            Ok(pair) => pair,
            Err(fault) => return Ok(Err(fault)),
        };
        if !visit(state, &act, emission).map_err(stop_without_verdict)? {
            return Ok(Ok(0));
        }
    }
    if !kept.is_empty() {
        let (state, act, emission) = kept.swap_remove(chosen);
        visit(state, &act, emission).map_err(stop_without_verdict)?;
    }
    Ok(Ok(0))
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
enum SimFail<P = PropBreach> {
    /// The CONSTRAINT or ACTION_CONSTRAINT raised an error
    Constraint(Pruner, Fault),
    /// The invariant at this index is false or raised an error
    Invariant(usize, SimBreach),
    /// An initial or action property is false or raised an error
    Property(usize, P),
    /// The interpreter cannot decide the check, which stops the simulation
    Fault(Fault),
}

impl<P> SimFail<P> {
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
    props: &'a crate::live::ResolvedProps<'m>,
    state: &'a [Value],
}

impl InitChecks for SimInit<'_, '_> {
    type Fail = SimFail<crate::check::Breach>;

    fn constraint(&mut self) -> Result<bool, Self::Fail> {
        check_constraint(self.m, self.state, 1).map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn seen(&mut self) -> Result<bool, Self::Fail> {
        unreachable!("TLC's simulator puts no state in a fingerprint set")
    }

    fn temporal_init_atoms(&mut self) -> Result<(), Self::Fail> {
        unreachable!("TLC's simulator builds no liveness tableau as it walks")
    }

    fn invariants(&mut self) -> Result<(), Self::Fail> {
        match check_invariants(self.m, self.props, self.state, 1) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Invariant(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }

    fn initial_properties(&mut self) -> Result<(), Self::Fail> {
        match self.m.init_properties(self.props, St::Full(self.state)) {
            Ok(None) => Ok(()),
            Ok(Some((k, breach))) => Err(SimFail::Property(k, breach)),
            Err(f) => Err(SimFail::Fault(f)),
        }
    }
}

/// A successor's checks, which [`walk_successor`] runs in the simulator's order; `level` is
/// the level of the state `cur` the step leaves
struct SimStep<'a, 'm> {
    m: &'a Machine<'m>,
    props: &'a crate::live::ResolvedProps<'m>,
    cur: &'a [Value],
    next: &'a [Value],
    level: u64,
}

impl SuccChecks for SimStep<'_, '_> {
    type Fail = SimFail;

    fn constraint(&mut self) -> Result<bool, SimFail> {
        check_constraint(self.m, self.next, self.level + 1)
            .map_err(|(by, f)| SimFail::constraint(by, f))
    }

    fn action_constraint(&mut self) -> Result<bool, SimFail> {
        check_action_constraint(self.m, self.cur, self.next, self.level)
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
            Ok(Some((k, breach))) => Err(SimFail::Property(k, breach)),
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
        SimFail::Property(k, breach) => {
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
        SimFail::Fault(_) => {
            unreachable!("refusal faults stop before step reporting")
        }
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
fn check_constraint(m: &Machine<'_>, next: &[Value], level: u64) -> Result<bool, (Pruner, Fault)> {
    let _level = m.at_level(level);
    for c in m.state_constraints() {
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
fn check_action_constraint(
    m: &Machine<'_>,
    cur: &[Value],
    next: &[Value],
    level: u64,
) -> Result<bool, (Pruner, Fault)> {
    let _level = m.at_level(level);
    let cx = Ctx::succ(Some(cur), St::Full(next));
    for c in m.action_constraints(Asked::All) {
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
    let _level = m.at_level(level);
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
    let _level = m.at_level(level);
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

fn mean(total: u128, count: u64) -> f64 {
    if count > 0 {
        total as f64 / count as f64
    } else {
        0.0
    }
}

fn invalid() -> Stop {
    crate::check::stop(mismatch())
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Position {
    action: u64,
    emission: u64,
}

impl From<&claim::Occurrence> for Position {
    fn from(o: &claim::Occurrence) -> Self {
        Self {
            action: u64::from(o.action),
            emission: o.emission,
        }
    }
}

struct Transition {
    position: Position,
    state: Vec<Value>,
}

impl Transition {
    fn verify(&self, m: &Machine<'_>, position: Position, state: &[Value]) -> R<()> {
        if self.position != position || !replay_matches(m.budget(), state.iter(), &self.state)? {
            return Err(mismatch());
        }
        Ok(())
    }
}

enum Claimed {
    Init(claim::Check),
    Invariant(claim::Check),
    Deadlock,
    Next(Position, warpspec_abi::RaisedKind),
    /// A constraint raised on the successor there, whose state the claim does not carry
    Constraint(Position, claim::ConstraintKind, warpspec_abi::RaisedKind),
}

struct Witness {
    initial_count: u64,
    ordinal: u64,
    initial: Vec<Value>,
    steps: Vec<Transition>,
    successors: Vec<Transition>,
    end: Claimed,
}

impl Witness {
    /// Successors the failing step generated, counting one a constraint raised on
    fn generated(&self) -> u64 {
        self.successors.len() as u64 + u64::from(matches!(self.end, Claimed::Constraint(..)))
    }

    /// Checks successor `at` of the failing step
    fn successor(&self, m: &Machine<'_>, at: u64, position: Position, state: &[Value]) -> R<()> {
        match (self.successors.get(at as usize), &self.end) {
            (Some(claimed), _) => claimed.verify(m, position, state),
            (None, Claimed::Constraint(claimed, ..))
                if at == self.successors.len() as u64 && *claimed == position =>
            {
                Ok(())
            }
            (None, _) => Err(mismatch()),
        }
    }
}

/// Admitted counts and, only on failure, the behavior to replay
pub(crate) struct Evidence {
    stats: WalkStats,
    witness: Option<Witness>,
}

impl Evidence {
    pub(crate) fn decode(
        exit: &claim::SimulationExit,
        mut decode: impl FnMut(&[u64]) -> Result<Vec<Value>, Stop>,
    ) -> Result<Self, Stop> {
        use claim::{ExpansionFault, InitialCheck, Predicate, SuccessorCheck, WalkEnd, WalkInit};
        let stats = exit.stats;
        let (initial, steps, successors, end) = match &exit.end {
            WalkEnd::Completed => {
                return Ok(Self {
                    stats,
                    witness: None,
                });
            }
            WalkEnd::Init(WalkInit::Check {
                initial,
                failure:
                    InitialCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    },
            }) => (initial, &[][..], &[][..], Claimed::Init(which.clone())),
            WalkEnd::Failure {
                path,
                successors,
                failure,
            } => {
                let end = match failure {
                    ExpansionFault::Deadlock => Claimed::Deadlock,
                    ExpansionFault::Next { occurrence, fault } => {
                        Claimed::Next(occurrence.into(), fault.raised)
                    }
                    ExpansionFault::Constraint {
                        occurrence,
                        constraint,
                        fault,
                    } => Claimed::Constraint(occurrence.into(), *constraint, fault.raised),
                    ExpansionFault::Check(SuccessorCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    }) if !successors.is_empty() => Claimed::Invariant(which.clone()),
                    _ => return Err(invalid()),
                };
                (
                    &path.initial,
                    path.steps.as_slice(),
                    successors.as_slice(),
                    end,
                )
            }
            _ => return Err(invalid()),
        };
        let state = decode(&initial.state)?;
        let mut transition = |step: &claim::Step| {
            Ok(Transition {
                position: (&step.occurrence).into(),
                state: decode(&step.state)?,
            })
        };
        Ok(Self {
            stats,
            witness: Some(Witness {
                initial_count: stats.initial,
                ordinal: initial.ordinal,
                initial: state,
                steps: steps
                    .iter()
                    .map(&mut transition)
                    .collect::<Result<_, Stop>>()?,
                successors: successors
                    .iter()
                    .map(transition)
                    .collect::<Result<_, Stop>>()?,
                end,
            }),
        })
    }

    pub(crate) fn verify<'p>(
        self,
        m: &Machine<'p>,
        started: Started<'p>,
        plan: &WalkPlan,
        start: Instant,
    ) -> Result<WalkResult, Stop> {
        let stats = self.stats;
        let sim = &plan.options;
        // wire admission binds the completed count and depth bounds to this request
        // with deadlock checks enabled, only a full-depth behavior can complete
        if m.prog.check_deadlock
            && stats.completed_walks.checked_mul(sim.depth) != Some(stats.total_depth)
        {
            return Err(invalid());
        }
        let mut found = if let Some(w) = self.witness {
            let id = sim.replay.unwrap_or(stats.completed_walks);
            let depth = w.steps.len() as u64 + 1;
            if depth > sim.depth {
                return Err(invalid());
            }
            if let Claimed::Init(which) | Claimed::Invariant(which) = &w.end
                && !started
                    .props
                    .invariants
                    .get(which.index as usize)
                    .is_some_and(|inv| inv.name == which.name.as_str())
            {
                return Err(invalid());
            }
            let replay = SimOptions {
                replay: Some(id),
                depth,
                ..sim.clone()
            };
            let found = walk(
                m,
                started,
                &replay,
                plan.kind,
                start,
                &mut Vec::new(),
                Some(&w),
            )?;
            // the model asks its constraints as it builds a successor, while TLC's simulator
            // asks its invariants and `[][A]_v` conjuncts first, so on that same successor the
            // replay may find one of those failing instead
            let checked_first = matches!(w.end, Claimed::Constraint(..))
                && matches!(
                    found.verdict,
                    Verdict::Violated { .. }
                        | Verdict::InvariantError { .. }
                        | Verdict::PropertyViolated { .. }
                        | Verdict::ActionPropertyError { .. }
                );
            let matches = match (&found.verdict, &w.end) {
                (Verdict::Violated { invariant }, Claimed::Init(which)) => {
                    found.stats.initial.is_none() && invariant == which.name.as_str()
                }
                (Verdict::Violated { invariant }, Claimed::Invariant(which)) => {
                    found.stats.initial.is_some() && invariant == which.name.as_str()
                }
                (Verdict::Deadlock, Claimed::Deadlock) => true,
                (Verdict::NextError { cause, .. }, Claimed::Next(_, raised)) => {
                    cause.raised_before_deadlock() && cause.raised() == *raised
                }
                (Verdict::NextError { cause, .. }, Claimed::Constraint(_, constraint, raised)) => {
                    cause.pruner().map(Pruner::kind) == Some(*constraint)
                        && cause.raised() == *raised
                }
                (_, Claimed::Constraint(..)) => checked_first,
                _ => false,
            };
            // replay retained one initial state, not the complete compiled vector
            let emissions = found
                .stats
                .states_generated
                .checked_sub(1)
                .ok_or_else(invalid)?;
            let available = stats.successors().ok_or_else(invalid)?;
            if !matches
                || found.walked.states().len()
                    != w.steps.len()
                        + 1
                        + usize::from(checked_first || matches!(w.end, Claimed::Invariant(_)))
                || available
                    .checked_sub(emissions)
                    .is_none_or(|n| n < stats.total_depth || (stats.completed_walks == 0 && n != 0))
            {
                return Err(invalid());
            }
            found
        } else {
            m.enter_stage(Stage::Search);
            start_behaviors(m);
            WalkResult {
                verdict: Verdict::Passed,
                stats: SimStats {
                    initial: Some((stats.initial, stats.initial)),
                    ..Default::default()
                },
                trace: None,
                walked: Walked::Nothing,
            }
        };
        let seconds = start.elapsed().as_secs_f64();
        found.stats = SimStats {
            initial: found.stats.initial.map(|_| (stats.initial, stats.initial)),
            traces_completed: stats.completed_walks,
            states_generated: stats.generated,
            max_depth_reached: stats.max_depth_reached,
            mean_depth: mean(u128::from(stats.total_depth), stats.completed_walks),
            failing_trace: found.stats.failing_trace,
            seconds,
            states_per_s: rate(stats.generated, seconds),
            temporal_checks: 0,
        };
        Ok(found)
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
        for size in [m.lazy.funs.borrow().len(), m.lazy.filters.borrow().len()] {
            assert!(
                (3..=12).contains(&size),
                "{size} slots for a constant, a property and at most two closures per state"
            );
        }
    }
}
