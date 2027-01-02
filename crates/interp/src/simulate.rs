//! Random-walk simulation on tier 0 (`warpspec-interp`), matching `crates/host/src/simulate.rs`
//! and TLC's `-simulate`. Init counts only when it finishes. Each initial state must
//! pass its invariants before its CONSTRAINT runs. WarpSpec then checks the initial
//! PROPERTY predicates on every retained state, which TLC omits. The simulator walks
//! `traces` behaviors (or `--replay N`) of up to `depth` steps seeded with SplitMix64 by
//! `(seed, trace_id)`, checks each successor in that order too (invariants and `[][A]_v` action
//! properties before the CONSTRAINT and ACTION_CONSTRAINT), then deadlock, and optionally
//! writes behaviors to `{prefix}_{worker}_{id}`.

mod checks;
mod choice;
mod evidence;
mod walk;

use std::path::{Path, PathBuf};
use std::time::Instant;

use warpspec_sema::plan::Uncounted;

use crate::action::Label;
use crate::check::{Limits, PrintLog, Stop, Trace, Verdict};
use crate::diag::sim_behavior_file;
use crate::error::R;
use crate::eval::{Draws, Machine};
use crate::list::List;
use crate::load::Program;
use crate::startup::{Begun, Started, StartupMode, run_startup};
use crate::value::Value;
use warpspec_abi::search_counts::WalkStats;

pub(crate) use evidence::Evidence;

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

impl SimOptions {
    /// The trace file of finished behavior `id`
    pub(crate) fn behavior_file(
        &self,
        m: &Machine<'_>,
        prefix: &Path,
        id: u64,
        states: &[(Vec<Value>, Option<String>)],
    ) -> R<crate::HeldWrite> {
        // TLC numbers the files independently for each worker
        let workers = u64::from(self.workers.max(1));
        let each = self
            .per_worker
            .unwrap_or_else(|| (self.traces / workers).max(1))
            .max(1);
        let worker = (id / each).min(workers - 1);
        sim_behavior_file(prefix, worker, id - worker * each, m, states)
    }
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

/// Where the interpreter takes up walks whose earlier behaviors another search settled
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resume {
    /// The first behavior still to walk
    pub behavior: u64,
    /// The totals of the settled behaviors before it
    pub before: WalkStats,
}

/// How a behavior chooses its next state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkKind {
    /// Check every emission before choosing a kept successor
    Simulate,
    /// Check only the chosen candidate, retrying pruned successors
    Generate,
}

impl WalkKind {
    /// The walk as what leaves the cfg's `_POSSIBLE` predicates uncounted
    pub(crate) fn uncounted(self) -> Uncounted {
        match self {
            Self::Simulate => Uncounted::Simulate,
            Self::Generate => Uncounted::Generate,
        }
    }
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
    /// Behaviors walked, where every one of them was
    pub completed: Option<u64>,
    /// Whole seconds the walks took, once they ended
    pub seconds: Option<u64>,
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

/// Runs random-walk simulation on `prog`.
pub(crate) fn run<'p>(
    prog: &'p Program,
    authority: crate::capability::Authority<'p>,
    sim: &SimOptions,
    limits: Limits,
    stack: usize,
) -> Result<SimReport, Stop> {
    let cutoff = crate::value::Cutoff {
        deadline: std::cell::Cell::new(limits.max_elapsed.map(|d| Instant::now() + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let r = run_inner(&m, prog, sim);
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

fn run_inner<'a>(m: &Machine<'a>, prog: &'a Program, sim: &SimOptions) -> Result<SimResult, Stop> {
    let mut notes = prog.notes.clone();
    let (verdict, stats, trace) = match run_startup(m, StartupMode::RandomWalk, &mut notes)? {
        Begun::Settled { verdict, .. } => (verdict, SimStats::default(), None),
        Begun::Searching(started) => {
            let mut files = Vec::new();
            let found = search(
                m,
                *started,
                sim,
                WalkKind::Simulate,
                &mut files,
                None,
            )?;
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
    files: &mut Vec<crate::HeldWrite>,
    resume: Option<Resume>,
) -> Result<WalkResult, Stop> {
    let begin = resume.map_or(walk::Begin::Fresh, walk::Begin::After);
    walk::walk(m, started, sim, kind, files, begin)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::{LoadMode, Options, load};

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
        let report = run_inner(&m, &prog, &sim).unwrap();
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

    /// A temporal atom's quantifier binds a function no check's own scope holds, and every
    /// behavior evaluates it
    #[test]
    fn simulated_behaviors_share_what_a_temporal_atom_captured() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/AtomClosures");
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
            traces: 64,
            depth: 6,
            seed: 1,
            replay: None,
            refuse_draws: false,
            file: None,
            workers: 1,
            per_worker: None,
        };
        let report = run_inner(&m, &prog, &sim).unwrap();
        assert_eq!(report.verdict, Verdict::Passed);
        assert_eq!(report.stats.traces_completed, 64);
        // one initial state, then three steps in each behavior
        assert_eq!(report.stats.states_generated, 193);
        assert_eq!(report.stats.temporal_checks, 1);
    }
}
