//! What a check counted, printed and recorded, as its caller reads it

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::num::NonZeroU32;
use std::ops::Range;

use serde_json::{Value as Json, json};
use warpspec_abi::RaisedKind;
use warpspec_abi::trace_recovery::{self as tr, TraceFailure};
use warpspec_sema::startup::UnderSymmetry;

use crate::EvaluationDiagnostic;
use crate::error::{Fault, R, TlcError};
use crate::eval::{Draws, Machine};
use crate::finalize::Finalized;
use crate::value::Value;

use crate::check::verdict::{CheckRaised, InitDiagnostic, NamedState, Verdict};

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
    /// How many workers the interpreter's own search could expand states on, one where the
    /// spec or the check keeps it in TLC's order; none where a compiled search counted these
    pub workers: Option<NonZeroU32>,
    /// Measured worker participation, absent when the producer has no measurements
    pub dispatch: Option<warpspec_abi::wire::claim::Dispatch>,
    /// How long the search took, its check of the temporal PROPERTIES included, by the clock of
    /// the search that counted these: no startup, compilation or replay of its witness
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
    /// The error that kept TLC from printing the state after the trace's last one
    pub unshown: Option<Unshown>,
}

/// The error TLC raises fingerprinting a state, or writing its text, before it prints the
/// state's row, which ends its trace at the row before
#[derive(Clone, Debug, PartialEq)]
pub struct Unshown {
    pub raised: RaisedKind,
    pub error: TlcError,
    /// Whether TLC prints the error. Its depth-first worker drops it
    pub printed: bool,
}

impl Unshown {
    pub(crate) fn of(f: &Fault) -> R<Self> {
        let raised = CheckRaised::of(f).map(CheckRaised::kind);
        raised
            .zip(TlcError::of(f))
            .map(|(raised, error)| Self {
                raised,
                error,
                printed: true,
            })
            .ok_or_else(|| Fault::Internal("a fingerprint error of no class".into()))
    }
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
    /// The initial state `state` TLC names with `error`, raised asking whether it is in the model
    pub(super) fn at_initial_state(error: &str, state: &NamedState) -> Self {
        Self {
            recovery: None,
            text: format!(
                "Error: {error}\nWhile working on the initial state:\n{}",
                state.text
            ),
            json: json!({
                "trace": [{
                    "action": "Initial predicate",
                    "state": 1,
                    "tla": state.tla,
                    "vars": state.vars,
                }],
                "violation": {"kind": "init evaluation", "name": null},
            }),
        }
    }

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

/// The conjunct of Init that TLC's simulator names on an initial state
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitialAction {
    /// The definition it names, or TLC's caption for a predicate written in place
    pub name: String,
    /// Its source range
    pub at: String,
}

/// Facts recorded by the checker for the message stream, including on a passing run
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CheckMessages {
    /// On-disk modules checked by SANY
    pub modules: Vec<std::path::PathBuf>,
    /// Constant-level invariants that evaluated to TRUE and were dropped, each once in the
    /// cfg's order, as far as startup got: TLC warns of each as it finds it
    pub constant_invariants: Vec<String>,
    /// State predicates supplied as properties
    pub state_properties: Vec<String>,
    /// Number of temporal solutions, absent without temporal checking
    pub temporal: Option<usize>,
    /// Whether the finished search looked for cycles that violate them
    pub cycle_search: crate::CycleSearch,
    /// Source ranges for trace captions, absent where a name covers different actions
    pub diagnostic_actions: BTreeMap<String, Option<String>>,
    /// The action of Init a simulated trace's first state shows, where the spec's source is
    /// known. A search keeps no action on an initial state, so its traces have none
    pub initial_action: Option<InitialAction>,
    /// The exception caught while replaying the failing action or successor check
    pub evaluation: Option<Box<EvaluationDiagnostic>>,
    /// The temporal property TLC reports as violated after the failure that stopped the
    /// search, a second error its liveness step on the same state met
    pub also_violated: Option<String>,
    /// The temporal PROPERTIES the counterexample violates, absent where the check does not
    /// evaluate them again on it
    pub violated: Option<Box<Violated>>,
    /// The selected liveness solution requires a warning on a stuttering loop
    pub warn_stuttering: bool,
    /// TLC's samples from expanded parents, absent for runners without this measurement
    pub outdegree: Option<Box<Outdegree>>,
}

/// What evaluating each temporal PROPERTY again on a counterexample gives
/// (`Liveness.findViolatedProperties`)
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Violated {
    /// Each PROPERTY that is false on it, once, in the cfg's order
    pub names: Vec<String>,
    /// The errors raised by the others, which TLC prints before it names any
    pub errors: Vec<NamingError>,
}

/// An error raised while naming the violated temporal PROPERTIES
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamingError {
    /// Evaluating a predicate raised
    Raised(TlcError),
    /// A state predicate's value is no Boolean
    NonBooleanState,
    /// An action predicate's value is no Boolean
    NonBooleanAction,
}

impl NamingError {
    /// What the error says
    pub fn message(&self) -> &str {
        match self {
            Self::Raised(e) => e.message(),
            Self::NonBooleanState => "A state predicate was evaluated to a non-boolean value.",
            Self::NonBooleanAction => "Encountered an action predicate that's not a boolean.",
        }
    }
}

impl Violated {
    /// The one name a report gives the violation found by the check of `property`: that one
    /// where TLC names it or names none, else the first TLC names
    pub fn primary(&self, property: &str) -> String {
        match self.names.first() {
            Some(first) if !self.names.iter().any(|n| n == property) => first.clone(),
            Some(_) | None => property.to_owned(),
        }
    }

    /// TLC's message for the violation of the PROPERTIES `names`
    pub fn message<S: AsRef<str>>(names: &[S]) -> String {
        match names {
            [] => "Temporal properties were violated.".into(),
            [one] => format!("Temporal property {} was violated.", one.as_ref()),
            [a, b] => format!(
                "Temporal properties {} and {} were violated.",
                a.as_ref(),
                b.as_ref()
            ),
            [most @ .., last] => {
                let most: Vec<&str> = most.iter().map(AsRef::as_ref).collect();
                format!(
                    "Temporal properties {}, and {} were violated.",
                    most.join(", "),
                    last.as_ref()
                )
            }
        }
    }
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
    /// What Print and PrintT printed, the finalizers' prints included
    pub prints: PrintLog,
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

/// The part of a check that printed a value, in the order the parts begin
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum PrintPhase {
    /// Computing the constants and reading the cfg, before TLC warns of the cfg's checks
    #[default]
    Constants,
    /// Checking the ASSUMEs
    Assumptions,
    /// Generating and checking the initial states
    Initial,
    /// Exploring the states after them
    Search,
    /// Recovering a failure's trace, its ALIAS included
    Recovery,
    /// Checking the `_POSSIBLE` predicates and the POSTCONDITIONs
    Checks,
    /// The liveness step on the state the search stopped expanding, which the check takes
    /// before the trace's recovery and TLC prints after the trace and its finalizers
    Liveness,
    /// Expanding the state the search stopped at again to place an error, which TLC prints
    /// before the call stack it reports
    Replay,
}

impl PrintPhase {
    /// Whether TLC prints it whatever the check after startup gives
    fn startup(self) -> bool {
        self < Self::Initial
    }
}

/// One `Print` or `PrintT`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrintEntry {
    pub phase: PrintPhase,
    /// The values as TLC writes them on one line, `Print(out, val)`'s two and `PrintT(out)`'s
    /// one, which TLC prints joined by two spaces after it pretty-prints each
    pub values: Vec<String>,
}

/// Where a print stands in its check's [`PrintLog`], or where the next one would
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PrintAt(usize);

impl PrintAt {
    /// How many prints come before it
    pub fn index(self) -> usize {
        self.0
    }
}

/// Everything a check printed, in the order it ran. Nothing moves an entry, so a trace's
/// events name the prints made among its rows by their [`PrintAt`]
#[derive(Clone, Debug, Default)]
pub struct PrintLog {
    entries: Vec<PrintEntry>,
    /// Where Init finished and Search began, including any initial-phase recovery prints
    initial_end: Option<PrintAt>,
    /// Where each level a depth-first search started begins, in order, by the length in states
    /// of the behaviors it explores
    levels: Vec<(u64, PrintAt)>,
}

impl PartialEq for PrintLog {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
            && self.initial_end() == other.initial_end()
            && self.levels == other.levels
    }
}

impl Eq for PrintLog {}

impl PrintLog {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn entries(&self) -> &[PrintEntry] {
        &self.entries
    }

    /// The print that stands at `at`
    pub fn get(&self, at: PrintAt) -> Option<&PrintEntry> {
        self.entries.get(at.0)
    }

    /// The prints that stand in `range`, each with its place, none where the log is shorter
    pub fn within(&self, range: Range<usize>) -> impl Iterator<Item = (PrintAt, &PrintEntry)> {
        let start = range.start;
        let entries = self.entries.get(range).unwrap_or_default().iter();
        let placed = entries.enumerate();
        placed.map(move |(i, entry)| (PrintAt(start + i), entry))
    }

    /// Every print's values, in the order the check ran
    pub fn values(&self) -> Vec<&[String]> {
        self.entries.iter().map(|e| e.values.as_slice()).collect()
    }

    /// The values `phase` printed
    pub fn in_phase(&self, phase: PrintPhase) -> Vec<&[String]> {
        let entries = self.entries.iter().filter(|e| e.phase == phase);
        entries.map(|e| e.values.as_slice()).collect()
    }

    /// Every print's values, without the phases
    pub fn into_values(self) -> Vec<Vec<String>> {
        self.entries.into_iter().map(|e| e.values).collect()
    }

    /// Where the prints of startup and Init end, whose failures TLC reports before its count of
    /// the initial states
    pub fn initial_end(&self) -> PrintAt {
        if let Some(end) = self.initial_end {
            return end;
        }
        let first_after = self.entries.iter().position(|e| {
            matches!(
                e.phase,
                PrintPhase::Search | PrintPhase::Liveness | PrintPhase::Replay | PrintPhase::Checks
            )
        });
        PrintAt(first_after.unwrap_or(self.entries.len()))
    }

    /// Where the prints of the depth-first level that explores behaviors of `depth` states
    /// begin, none where the interpreter searched no such level. A compiled search logs no
    /// levels, and prints nothing in one
    pub fn level_start(&self, depth: u64) -> Option<PrintAt> {
        let level = self.levels.iter().find(|(d, _)| *d == depth);
        level.map(|(_, at)| *at)
    }

    /// Every place the log marks, which moves with the prints before it
    fn marks(&mut self) -> impl Iterator<Item = &mut PrintAt> {
        let levels = self.levels.iter_mut().map(|(_, at)| at);
        self.initial_end.iter_mut().chain(levels)
    }

    /// Keeps every mark within the first `n` prints, the only ones left
    fn cut_marks(&mut self, n: usize) {
        self.marks().for_each(|at| at.0 = at.0.min(n));
    }

    /// The values startup printed
    pub(crate) fn startup(&self) -> impl Iterator<Item = &Vec<String>> {
        let startup = self.entries.iter().take_while(|e| e.phase.startup());
        startup.map(|e| &e.values)
    }
}

impl FromIterator<PrintEntry> for PrintLog {
    fn from_iter<I: IntoIterator<Item = PrintEntry>>(entries: I) -> Self {
        Self {
            entries: entries.into_iter().collect(),
            initial_end: None,
            levels: Vec::new(),
        }
    }
}

/// The log as the check writes it, with the phase it is in
#[derive(Default)]
pub(crate) struct Printing {
    log: RefCell<PrintLog>,
    phase: Cell<PrintPhase>,
}

impl Printing {
    /// Adds a print of the current phase
    pub(crate) fn record(&self, values: Vec<String>) {
        let phase = self.phase.get();
        (self.log.borrow_mut().entries).push(PrintEntry { phase, values });
    }

    pub(crate) fn len(&self) -> usize {
        self.log.borrow().len()
    }

    /// Where the next print will stand
    pub(crate) fn next(&self) -> PrintAt {
        PrintAt(self.len())
    }

    /// The places of the prints made since `from`
    pub(crate) fn since(&self, from: PrintAt) -> impl Iterator<Item = PrintAt> + use<> {
        (from.0..self.len()).map(PrintAt)
    }

    pub(crate) fn log(&self) -> std::cell::Ref<'_, PrintLog> {
        self.log.borrow()
    }

    pub(crate) fn take(&self) -> PrintLog {
        self.log.take()
    }

    pub(crate) fn phase(&self) -> PrintPhase {
        self.phase.get()
    }

    /// Moves the check to `phase`, and gives the one it leaves
    pub(crate) fn enter(&self, phase: PrintPhase) -> PrintPhase {
        if phase == PrintPhase::Search {
            let mut log = self.log.borrow_mut();
            let end = PrintAt(log.entries.len());
            log.initial_end.get_or_insert(end);
        }
        self.phase.replace(phase)
    }

    /// Marks where a depth-first search starts exploring behaviors of `depth` states
    pub(crate) fn start_level(&self, depth: u64) {
        let mut log = self.log.borrow_mut();
        let at = PrintAt(log.entries.len());
        log.levels.push((depth, at));
    }

    /// Runs `f` in `phase`, then puts back the phase it replaced
    pub(crate) fn within<T>(&self, phase: PrintPhase, f: impl FnOnce() -> T) -> T {
        let was = self.enter(phase);
        let out = f();
        self.enter(was);
        out
    }

    /// Drops the prints from `n` on, which an evaluation TLC never makes printed
    pub(crate) fn truncate(&self, n: usize) {
        let mut log = self.log.borrow_mut();
        log.entries.truncate(n);
        log.cut_marks(n);
    }

    /// Takes the prints from `n` on out of the log
    pub(crate) fn split_off(&self, n: usize) -> Vec<Vec<String>> {
        let mut log = self.log.borrow_mut();
        let entries = log.entries.split_off(n);
        log.cut_marks(n);
        entries.into_iter().map(|e| e.values).collect()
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn print_log_tracks_phases_boundaries_and_restores_phase_on_error() {
        let printing = Printing::default();
        assert_eq!(printing.phase(), PrintPhase::Constants);
        printing.record(vec!["c".into()]);
        printing.enter(PrintPhase::Assumptions);
        printing.record(vec!["a".into()]);
        printing.enter(PrintPhase::Initial);
        printing.record(vec!["i".into()]);
        let after_init = printing.next();
        let failed: Result<(), &str> = printing.within(PrintPhase::Recovery, || {
            printing.record(vec!["ir".into()]);
            Err("stop")
        });
        assert_eq!(failed, Err("stop"));
        assert_eq!(printing.phase(), PrintPhase::Initial);
        printing.enter(PrintPhase::Search);
        printing.record(vec!["s".into()]);
        printing.within(PrintPhase::Liveness, || printing.record(vec!["l".into()]));
        printing.within(PrintPhase::Replay, || printing.record(vec!["rp".into()]));
        printing.enter(PrintPhase::Checks);
        printing.record(vec!["p".into()]);

        let log = printing.take();
        assert_eq!(after_init.index(), 3);
        assert_eq!(log.initial_end().index(), 4);
        assert_eq!(
            log.startup().collect::<Vec<_>>(),
            vec![&vec!["c".to_owned()], &vec!["a".to_owned()]]
        );
        assert_eq!(log.in_phase(PrintPhase::Initial), vec![vec!["i"]]);
        assert_eq!(log.in_phase(PrintPhase::Recovery), vec![vec!["ir"]]);
        assert_eq!(log.in_phase(PrintPhase::Search), vec![vec!["s"]]);
        assert_eq!(log.in_phase(PrintPhase::Liveness), vec![vec!["l"]]);
        assert_eq!(log.in_phase(PrintPhase::Replay), vec![vec!["rp"]]);
        assert_eq!(log.in_phase(PrintPhase::Checks), vec![vec!["p"]]);
        assert_eq!(
            log.values(),
            vec![
                vec!["c"],
                vec!["a"],
                vec!["i"],
                vec!["ir"],
                vec!["s"],
                vec!["l"],
                vec!["rp"],
                vec!["p"],
            ]
        );
        let slice: Vec<_> = log
            .within(2..5)
            .map(|(at, e)| (at.index(), e.phase, e.values[0].as_str()))
            .collect();
        assert_eq!(
            slice,
            vec![
                (2, PrintPhase::Initial, "i"),
                (3, PrintPhase::Recovery, "ir"),
                (4, PrintPhase::Search, "s"),
            ]
        );
    }

    #[test]
    fn print_log_keeps_explicit_initial_end_across_recovery_and_mutations() {
        // recovery prints before Search stay inside Init; recovery prints after entering Search
        // stay outside Init even when Search prints nothing first
        let printing = Printing::default();
        printing.enter(PrintPhase::Initial);
        printing.record(vec!["i".into()]);
        printing.within(PrintPhase::Recovery, || printing.record(vec!["ir".into()]));
        printing.enter(PrintPhase::Search);
        printing.within(PrintPhase::Recovery, || printing.record(vec!["sr".into()]));
        let log = printing.take();
        assert_eq!(log.initial_end().index(), 2);

        // truncate and split_off keep the recorded boundary valid
        let printing = Printing::default();
        printing.enter(PrintPhase::Initial);
        printing.record(vec!["i0".into()]);
        printing.record(vec!["i1".into()]);
        printing.within(PrintPhase::Recovery, || printing.record(vec!["ir".into()]));
        printing.enter(PrintPhase::Search);
        printing.record(vec!["s0".into()]);
        let tail = printing.split_off(3);
        assert_eq!(tail, vec![vec!["s0"]]);
        assert_eq!(printing.log().initial_end().index(), 3);
        printing.truncate(1);
        assert_eq!(printing.log().initial_end().index(), 1);
    }

    #[test]
    fn a_level_starts_before_the_prints_it_makes() {
        let printing = Printing::default();
        printing.enter(PrintPhase::Initial);
        printing.record(vec!["i0".into()]);
        printing.record(vec!["i1".into()]);
        printing.enter(PrintPhase::Search);
        for (depth, value) in [(2, "s2"), (3, "s3")] {
            printing.start_level(depth);
            printing.record(vec![value.into()]);
        }
        let starts = |p: &Printing| [2, 3, 4].map(|d| p.log().level_start(d).map(PrintAt::index));
        assert_eq!(starts(&printing), [Some(2), Some(3), None]);

        // dropping prints keeps no start past the log's end
        printing.truncate(1);
        assert_eq!(starts(&printing), [Some(1), Some(1), None]);
    }

    #[test]
    fn print_log_equality_compares_effective_initial_end() {
        // an empty log that entered Search compares equal to PrintLog::default()
        let empty = Printing::default();
        empty.enter(PrintPhase::Initial);
        empty.enter(PrintPhase::Search);
        assert_eq!(empty.take(), PrintLog::default());

        // a non-empty log whose explicit boundary matches the fallback compares equal to a
        // log built without an explicit boundary
        let with_search = Printing::default();
        with_search.enter(PrintPhase::Initial);
        with_search.record(vec!["i".into()]);
        with_search.within(PrintPhase::Recovery, || {
            with_search.record(vec!["ir".into()])
        });
        with_search.enter(PrintPhase::Search);
        with_search.record(vec!["s".into()]);
        let with_search = with_search.take();
        let from_iter: PrintLog = with_search.entries().iter().cloned().collect();
        assert_eq!(with_search, from_iter);

        // logs with the same entries but different effective initial_end stay distinct
        let init_recovery = Printing::default();
        init_recovery.enter(PrintPhase::Initial);
        init_recovery.record(vec!["i".into()]);
        init_recovery.within(PrintPhase::Recovery, || {
            init_recovery.record(vec!["r".into()])
        });
        init_recovery.enter(PrintPhase::Search);
        let init_recovery = init_recovery.take();

        let search_recovery = Printing::default();
        search_recovery.enter(PrintPhase::Initial);
        search_recovery.record(vec!["i".into()]);
        search_recovery.enter(PrintPhase::Search);
        search_recovery.within(PrintPhase::Recovery, || {
            search_recovery.record(vec!["r".into()])
        });
        let search_recovery = search_recovery.take();

        assert_eq!(init_recovery.entries(), search_recovery.entries());
        assert_ne!(init_recovery, search_recovery);
        let fallback_only: PrintLog = init_recovery.entries().iter().cloned().collect();
        assert_eq!(init_recovery, fallback_only);
        assert_ne!(search_recovery, fallback_only);
    }
}
