//! What a check counted, printed and recorded, as its caller reads it

use std::collections::{BTreeMap, HashMap};

use serde_json::Value as Json;
use warpspec_abi::trace_recovery::{self as tr, TraceFailure};
use warpspec_sema::startup::UnderSymmetry;

use crate::EvaluationDiagnostic;
use crate::error::TlcError;
use crate::eval::{Draws, Machine};
use crate::finalize::Finalized;
use crate::value::Value;

use crate::check::verdict::{InitDiagnostic, Verdict};

/// What a search counted where it stopped, as TLC's closing totals count it: for a failure,
/// up to and with the state that failed
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Stats {
    /// Initial counts, absent before Init finishes
    pub init: Option<InitCount>,
    pub distinct: u64,
    pub generated: u64,
    /// The depth TLC reports: the level of the deepest state kept, at least 1 once any state
    /// was generated, and 0 when none was
    pub depth: u64,
    /// States kept and not yet expanded, the one that failed never among them
    pub queue: u64,
    /// Widest expanded level, zero when no level width was recorded
    pub widest_level: u64,
    pub seconds: f64,
}

/// What computing the initial states counted, as TLC's message on finishing them reports
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InitCount {
    /// Every state Init gave, a repeat and one the CONSTRAINT prunes too
    pub generated: u64,
    /// The distinct ones kept, told apart by their VIEW or under SYMMETRY
    pub distinct: u64,
}

/// A completed trace recovery, with TLC's error where it fails rebuilding the trace's last
/// step
#[derive(Clone, Debug, PartialEq)]
pub struct RecoveredTrace {
    pub decided: tr::DecidedRecovery,
    /// The error TLC raises evaluating the last step's action again, exactly where the
    /// recovery fails like TLC with an evaluation fault
    pub rebuild_error: Option<TlcError>,
}

/// A counterexample: TLC's text, and the runner's JSON (`violation` and `trace`)
#[derive(Clone, Debug, PartialEq)]
pub struct Trace {
    /// The completed recovery for a BFS failure, absent for a directly held behavior
    pub recovery: Option<RecoveredTrace>,
    pub text: String,
    pub json: Json,
}

impl Trace {
    /// The failure that led to this BFS trace, before any alias changed its rows
    pub fn failure(&self) -> Option<TraceFailure> {
        self.recovery
            .as_ref()
            .map(|r| r.decided.plan().context().failure)
    }
}

/// TLC's histogram of new successors per expanded parent
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outdegree([u64; 32]);

impl Outdegree {
    pub(super) fn record(&mut self, new: usize) {
        let bucket = &mut self.0[new.min(31)];
        *bucket = bucket.saturating_add(1);
    }

    /// Rounded mean, minimum, maximum and the bucket at zero-based rank floor(0.95 n)
    pub fn summary(&self) -> Option<(u128, usize, usize, usize)> {
        let min = self.0.iter().position(|&n| n != 0)?;
        let max = self.0.iter().rposition(|&n| n != 0)?;
        let count: u128 = self.0.iter().copied().map(u128::from).sum();
        let sum: u128 = self
            .0
            .iter()
            .enumerate()
            .map(|(i, &n)| i as u128 * u128::from(n))
            .sum();
        let mut cumulative = 0;
        let p95 = self.0.iter().position(|&n| {
            cumulative += u128::from(n);
            cumulative > count * 95 / 100
        })?;
        Some(((sum + count / 2) / count, min, max, p95))
    }
}

/// Facts recorded by the checker for the message stream, including on a passing run
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CheckMessages {
    /// On-disk modules checked by SANY
    pub modules: Vec<std::path::PathBuf>,
    /// Constant-level invariants that evaluated to TRUE and were dropped, each once in the
    /// cfg's order, as far as startup got: TLC warns of each as it finds it
    pub constant_invariants: Vec<String>,
    /// How many of startup's prints came before TLC checked the ASSUMEs, which it warns of
    /// the cfg's checks and counts the tableau's branches before; none where startup ended
    /// before the ASSUMEs, after all of them
    pub before_assumptions: Option<usize>,
    /// State predicates supplied as properties
    pub state_properties: Vec<String>,
    /// Number of temporal solutions, absent without temporal checking
    pub temporal: Option<usize>,
    /// Source ranges for trace captions, absent where a name covers different actions
    pub diagnostic_actions: BTreeMap<String, Option<String>>,
    /// The exception caught while replaying the failing action or successor check
    pub evaluation: Option<Box<EvaluationDiagnostic>>,
    /// The selected liveness solution requires a warning on a stuttering loop
    pub warn_stuttering: bool,
    /// TLC's samples from expanded parents, absent for runners without this measurement
    pub outdegree: Option<Box<Outdegree>>,
}

/// A finished check
#[derive(Debug, PartialEq)]
pub struct Report {
    /// Facts for TLC's startup and initial-state messages
    pub messages: CheckMessages,
    /// State writes awaiting publication of this run
    pub pending_writes: crate::PendingWrites,
    pub verdict: Verdict,
    /// What the search counted; for a failure, up to where it stopped
    pub stats: Stats,
    pub trace: Option<Trace>,
    /// What Print and PrintT printed, in order: each print's values as TLC writes them on one
    /// line, `Print(out, val)`'s two and `PrintT(out)`'s one, which TLC prints joined by two
    /// spaces after it pretty-prints each
    pub prints: Vec<Vec<String>>,
    /// How many of `prints`, from the first, startup made before Init
    pub startup_prints: usize,
    pub(super) init_end: Option<usize>,
    /// How the cfg's checks were read, as the generator notes them
    pub notes: Vec<String>,
    /// Whether the check wrote a file or started a process, as the startup definitions and
    /// ASSUMEs requested from the enclosing check
    pub changed_world: bool,
    /// The temporal PROPERTIES under the cfg's SYMMETRY, which were checked over every state;
    /// none without a SYMMETRY or a temporal PROPERTY
    pub under_symmetry: Option<UnderSymmetry>,
    /// Choices an independent run may make differently
    pub draws: Draws,
    /// Additional messages from TLC's replay of an initial-state error
    pub init_diagnostic: Option<InitDiagnostic>,
    /// What TLC's liveness step on the state the search stopped expanding printed, which
    /// TLC prints after the trace and its finalizers
    pub liveness_prints: Vec<Vec<String>>,
    /// Inputs for finalizers or the reason replay is unavailable
    pub replay_inputs: Result<crate::ReplayInputs, String>,
    /// Per-action coverage counts when `Options::coverage` was set
    pub coverage: Option<crate::diag::CoverageReport>,
    /// Dump summary when `Options::dump` was set
    pub dump: Option<crate::diag::DumpReport>,
    /// `_POSSIBLE`'s register on TLC's workers once the search is done; None when the cfg
    /// names no `_POSSIBLE`
    pub possible: Option<PossibleRegisters>,
    /// Final values of numeric TLC registers (`TLCSet`/`TLCGet`) as TLA+ text, for
    /// `POSTCONDITION` evaluation after the search finishes
    pub regs: BTreeMap<i64, String>,
    /// What TLC's ALIAS and POSTCONDITIONs did, where the check ran them itself
    /// ([`crate::FinalizerOwner`])
    pub finalized: Option<Finalized>,
}

/// `_POSSIBLE`'s register `"s:_possible"` on TLC's workers once the search is done, in
/// the schedule where TLC's first worker took every step, one TLC with several workers may run
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PossibleRegisters {
    /// The counts `_Possible!_Track` recorded in `"s:_possible"`, each a map from predicate name
    /// to count (`None` when the register was unset on that worker):
    /// - `explorer`: on the first worker (Init's states and every step)
    /// - `idle`: on each other worker (Init's states alone, written on TLC's main thread)
    Counts {
        explorer: Option<BTreeMap<String, u64>>,
        idle: Option<BTreeMap<String, u64>>,
    },
    /// The register held a value `_Possible!_Track` did not build
    Foreign,
}

/// The register TLC's `_Possible` module counts its predicates in
pub const POSSIBLE_REGISTER: &str = "s:_possible";

/// Values the check printed, by the part of the check that printed them
pub struct PrintGroups<'a> {
    /// Startup definitions and assumptions
    pub startup: &'a [Vec<String>],
    /// Initial state generation and checks
    pub initial: &'a [Vec<String>],
    /// Exploration before trace recovery
    pub search: &'a [Vec<String>],
}

impl Report {
    /// Output by stage, absent if the recorded boundaries disagree with the print log
    pub fn print_groups(&self) -> Option<PrintGroups<'_>> {
        let end = self.init_end.unwrap_or(self.prints.len());
        Some(PrintGroups {
            startup: self.prints.get(..self.startup_prints)?,
            initial: self.prints.get(self.startup_prints..end)?,
            search: self.prints.get(end..)?,
        })
    }
}

/// `_POSSIBLE`'s register as `m`'s search left it, and as Init's states did, which a search
/// that stopped before it was done with them left as it is
pub(super) fn possible_registers(m: &Machine<'_>) -> PossibleRegisters {
    let key = crate::eval::Register::Named(m.prog.interner.atom(POSSIBLE_REGISTER));
    let budget = m.budget();
    let extract = |regs: &HashMap<crate::eval::Register, Value>| -> Result<Option<BTreeMap<String, u64>>, ()> {
        let Some(v) = regs.get(&key) else {
            return Ok(None);
        };
        let Some(entries) = v.graph(budget).ok().flatten() else {
            return Err(());
        };
        let mut counts = BTreeMap::new();
        for (k, val) in entries {
            let (Value::Str(name), Value::Int(n)) = (k, val) else {
                return Err(());
            };
            let Ok(n) = u64::try_from(n) else {
                return Err(());
            };
            counts.insert(name.as_str().to_string(), n);
        }
        Ok(Some(counts))
    };
    let Ok(explorer) = extract(&m.registers.values.borrow()) else {
        return PossibleRegisters::Foreign;
    };
    let idle = match &*m.registers.after_init.borrow() {
        Some(regs) => match extract(regs) {
            Ok(m) => m,
            Err(()) => return PossibleRegisters::Foreign,
        },
        None => explorer.clone(),
    };
    PossibleRegisters::Counts { explorer, idle }
}
