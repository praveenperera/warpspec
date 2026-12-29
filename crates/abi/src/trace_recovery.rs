//! When TLC recovers a counterexample trace, what that recovery does, and when a run must stop
//! unresolved, shared by every engine that prints a trace
//!
//! The recovery passes and process exits below describe TLC's printer, not transitions
//! in a compiled exit claim. A claim carries concrete search evidence, not another run
//! of Next to reconstruct it. A printer can consume random draws or change registers;
//! neither its errors nor its effects may replace the original failure. If the evidence
//! cannot establish a trace, verification must stop without a verdict.
//!
//! TLC does not print the states its search held. Under a breadth-first search, `-continue`
//! included, it keeps only fingerprints and a parent pointer for each state, and prints a trace
//! by recovering its states one by one: the first among Init's states and each later one among
//! the successors of the state before it, generated action by action with no CONSTRAINT or
//! ACTION_CONSTRAINT, each fingerprinted until one matches. The failing successor at the end of
//! the trace it finds again by state equality among the successors of its parent. That
//! regeneration evaluates Next again, with its prints, `TLCSet` writes and random draws, and
//! can fail, find a different state, or name a different action than the search did.
//! warpspec's engines hold their states or rebuild them their own way, so each must show it
//! meets what TLC meets, or stop with no verdict.
//!
//! This module decides that once for every engine: the interpreter, the compiled breadth-first
//! search and `--continue` under exact, `--compact` and `--spill` storage, the Cranelift JIT,
//! the LIR interpreter and the GPU trace adapters. [`plan_trace_recovery`] gives what TLC's
//! recovery takes for a failure ([`RecoveryPlan`]), [`decide_recovery`] gives the outcome from
//! what an engine observed ([`DecidedRecovery`], [`TraceRecoveryOutcome`]), and
//! [`trace_emission`] and [`gate_continue_emission`] give what may be printed, only from a
//! decided recovery, so what is shown cannot rest on other evidence than what was decided.
//!
//! What TLC's recovery takes never depends on how the trace is shown: [`recovery_requirements`]
//! takes no [`TraceDisplayPolicy`], so `--no-trace` and `--trace-limit` cannot skip or weaken
//! a check, nor on warpspec's storage or how its engine holds states. How a value prints is a
//! separate, side-effect-free concern ([`DiagnosticFormatOutcome`]) that never stands for a
//! recovery failure or hides one.
//!
//! The rules follow the TLC 2026.11.28 bytecode (`tools/tla2tools.jar`, `javap -c -p`):
//! - `TLCTrace.printTrace(TLCState, TLCState, TLCStateInfo[])` prints an initial last state as
//!   it holds it; any other it recovers by fingerprint (`TraceApp.getState(long, TLCState)`),
//!   after `ConcurrentTLCTrace.getTrace` recovered the states before it. Then it rebuilds the
//!   failing successor with `TraceApp.getState(TLCState, TLCState)` from the last state the
//!   search held, not from the one it recovered
//! - `ConcurrentTLCTrace.getTrace` resets `RandomEnumerableValues` first. It reads the initial
//!   state it recovers with no null check, so one Init does not give again raises a
//!   `NullPointerException`; on a later state no action gives again it prints EC 2123 and EC
//!   2128 and calls `System.exit(1)` before printing any state. `printTrace` exits the same way
//!   for the last state, after the states before it, and for a successor rebuilt from a reached
//!   state, but never checks the successor it rebuilds from an initial state. The phases after
//!   `getTrace` draw from the worker's own random stream, which they advance
//! - `Tool.getState(long, TLCState)` matches by `TLCState.fingerPrint` and
//!   `Tool.getState(TLCState, TLCState)` by `Object.equals`, both over `Tool.actions` in order
//!   with `getNextStates(Action, TLCState)`, which applies no constraint
//! - `ModelChecker.printTraceAndStop` reports anything `printTrace` throws as EC 1000, so the
//!   verdict of an ending search stands. Under `-continue` a false invariant or `[][A]_v`
//!   conjunct calls `printTrace` directly, and since `AbstractChecker.setErrState` never latches
//!   under `continuation`, three failures are traced twice: an invariant or `[][A]_v` conjunct
//!   that raises (`doNextEvalFailed`, which rethrows, then `doNextFailed`), a successor that
//!   leaves a variable unassigned (EC 2109, then `doNextFailed` on the exception that follows),
//!   and an expansion that raises before any successor reaches `Worker.addElement` while
//!   deadlock is checked (`doNextFailed`, then `Worker.run`'s deadlock check, EC 2114)
//! - `Worker.addElement` counts a successor, then checks whether it assigns every variable, its
//!   CONSTRAINT and ACTION_CONSTRAINT and, fingerprinting it, its VIEW, all inside the try block
//!   whose handler hands the successor to `doNextFailed`, so an error there is traced to that
//!   successor
//! - `printTrace` and `DoInitFunctor` evaluate ALIAS on each state they print, which is TLC's
//!   evaluation, not a formatting matter, and is owned by whatever prints TLC's trace
//! - Recovery runs before TLC replays `doNext` on the failing state (`ModelChecker.modelCheckImpl`),
//!   so the registers it writes are the ones that replay reads: an engine composes this
//!   contract with [`crate::check_order`]
//! - `DFIDWorker.printErrorTrace` prints its `stateStack`, `SimulationWorker` the behavior it
//!   holds (`getTrace(TLCState)`), and `LiveWorker.printTrace` recovers a liveness
//!   counterexample by fingerprint (`ITool.getState(long, TLCStateInfo)`, EC 2117) in every
//!   mode, a simulation's too (`LiveCheck.checkTrace`)

use crate::check_order::{CheckMode, Fate, KeepCallStack, ReplayCheck};

/// Action boundary after every numbered print and write, including all loop iterations
pub const ALL_NUMBERED_EFFECTS: u32 = u32::MAX;

/// The slot interface available to a trace walker. A missing callback cannot
/// prove that no pruned successor failed a check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceSlots {
    /// Only kept successors and failed builds
    Kept,
    /// Also report failures on pruned successors
    WithPruned,
}

/// What the ordered walk found one build to be, parsed from a `trace_build` event's
/// `outcome`, `code` and `site` operands
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildOutcome {
    /// Counted by the worker without a successor.
    Intermediate,
    /// Kept by the CONSTRAINT and ACTION_CONSTRAINT
    Kept,
    /// Pruned, its checks failing with `code`, 0 when they pass
    Pruned { code: u32 },
    /// A failed check with its `FAULT_*` code, at the overflow site it left
    Failed { fault: u32, site: u64 },
    /// A count past `MULT_MAX`, at `FORK_SITE`
    Fork,
}

impl BuildOutcome {
    /// The outcome of a `trace_build` event's operands, None for an outcome no walk writes
    /// or operands its outcome contradicts
    pub fn of_event(outcome: u32, code: u32, site: u64) -> Option<Self> {
        Some(match TracedBuild::from_wire(outcome)? {
            TracedBuild::Intermediate if code == 0 && site == crate::NO_SITE => Self::Intermediate,
            TracedBuild::Kept if code == 0 && site == crate::NO_SITE => Self::Kept,
            TracedBuild::Pruned if site == crate::NO_SITE => Self::Pruned { code },
            TracedBuild::Failed => Self::Failed { fault: code, site },
            TracedBuild::Fork if code == 0 && site == TraceSlots::FORK_SITE => Self::Fork,
            TracedBuild::Intermediate
            | TracedBuild::Kept
            | TracedBuild::Pruned
            | TracedBuild::Fork => return None,
        })
    }

    /// The `outcome`, `code` and `site` operands of the event this outcome reads from, the
    /// inverse of [`Self::of_event`]
    pub fn operands(self) -> (u32, u32, u64) {
        let none = crate::NO_SITE;
        match self {
            Self::Intermediate => (TracedBuild::Intermediate.as_wire(), 0, none),
            Self::Kept => (TracedBuild::Kept.as_wire(), 0, none),
            Self::Pruned { code } => (TracedBuild::Pruned.as_wire(), code, none),
            Self::Failed { fault, site } => (TracedBuild::Failed.as_wire(), fault, site),
            Self::Fork => (TracedBuild::Fork.as_wire(), 0, TraceSlots::FORK_SITE),
        }
    }
}

impl TraceSlots {
    /// Parse the lowered interface before a trace adapter emits or executes a walk
    pub const fn from_model(
        checks: bool,
        lowered: bool,
        callback: bool,
    ) -> Result<Self, &'static str> {
        match (checks && lowered, callback) {
            (true, false) => Err("trace recovery needs the missing pruned successor callback"),
            (_, true) if lowered => Ok(Self::WithPruned),
            _ => Ok(Self::Kept),
        }
    }

    /// A zero count on an enabled, non-faulting build names this site, not a state word
    pub const FORK_SITE: u64 = crate::FORK_SITE;

    /// The mask and shift used by each slot walker, including the zero-count sentinel
    pub const PACKING: (u32, u32) = (crate::OUTCOME_MASK, crate::COUNT_SHIFT);
}

/// What the ordered trace walk reports one enabled build as, the `outcome` operand of its
/// `trace_build` event and of every device record made from it. The walk decides it from the
/// packed `build` result once, so no device decodes that result itself
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TracedBuild {
    /// A successor the CONSTRAINT and ACTION_CONSTRAINT keep
    Kept = 0,
    /// A successor they prune, with the code of the check TLC still makes on it, 0 when it
    /// passes
    Pruned = 1,
    /// A failed check, with its `FAULT_*` code and the overflow site it left
    Failed = 2,
    /// A count past `MULT_MAX`, one copy at [`TraceSlots::FORK_SITE`]
    Fork = 3,
    /// Count only, with no candidate state.
    Intermediate = 4,
}

impl TracedBuild {
    /// Every outcome, by wire value
    pub const ALL: [Self; 5] = [
        Self::Kept,
        Self::Pruned,
        Self::Failed,
        Self::Fork,
        Self::Intermediate,
    ];

    /// The value the walk passes and devices store
    pub const fn as_wire(self) -> u32 {
        self as u32
    }

    /// The outcome a stored value names, None for a value no walk writes
    pub const fn from_wire(v: u32) -> Option<Self> {
        match v {
            0 => Some(Self::Kept),
            1 => Some(Self::Pruned),
            2 => Some(Self::Failed),
            3 => Some(Self::Fork),
            4 => Some(Self::Intermediate),
            _ => None,
        }
    }
}

/// How the fingerprint set of a warpspec search stores the states it has seen. It is part of
/// the context so every storage meets the same plan: nothing TLC's recovery takes depends on
/// it, and how the engine comes by the trace's states is [`StateSource`]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StorageMode {
    /// The exact set, holding each state
    #[default]
    Exact,
    /// `--compact`, holding fingerprints only
    Compact,
    /// `--spill`, moving the set to disk as it grows
    Spill,
}

impl StorageMode {
    /// Every storage mode, for callers that cover each one
    pub const ALL: [StorageMode; 3] = [Self::Exact, Self::Compact, Self::Spill];
}

/// Where a trace's states come from: held as the search found them, or regenerated by
/// evaluating actions again along a path of parent fingerprints
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StateSource {
    /// The states are held as the search found them, and nothing is evaluated again to
    /// print them
    HeldState,
    /// The states are regenerated from the fingerprints of the path to the failure, by
    /// evaluating Init and Next again
    RecoveredFromFingerprint,
}

impl StateSource {
    /// Both sources, for callers that cover each one
    pub const ALL: [StateSource; 2] = [Self::HeldState, Self::RecoveredFromFingerprint];
}

/// Whether TLC rebuilds the trace's final step, to the failing successor, from its parent
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FinalActionRebuild {
    /// The trace ends in the state the failure was met on, with no step after it to rebuild
    NotNeeded,
    /// The trace ends in a successor of its last expanded state, which TLC finds again by
    /// equality among that state's successors, action by action with no constraint, naming
    /// the action that gave it and running that action's effects again
    RebuildFromParent,
}

/// Whether TLC's search ends at the failure or goes on past it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SearchContinuation {
    /// The failure ends the search, and TLC prints its trace as the search stops
    Ending,
    /// Under `-continue`, TLC prints the failure's trace as it meets it and searches on, so the
    /// recovery and its effects happen in the middle of the search
    Continuing,
}

/// How many times TLC recovers and prints the trace to one failure
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryPasses {
    /// Once
    Once,
    /// Twice, as `-continue` does for some failures. The second pass runs after the first
    /// one's `TLCSet` writes and random draws, so it can meet something else, and the error
    /// code it records is the one TLC's run ends with
    Twice(SecondTrace),
}

/// Why `-continue` traces a failure a second time, which decides the error it reports then
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SecondTrace {
    /// `ModelChecker.doNextFailed` traces an invariant's or `[][A]_v` conjunct's error again,
    /// under the code the exception carries
    RaisedAgain,
    /// `doNextFailed` traces the `InvariantViolatedException` that follows EC 2109, under EC
    /// 1000 with no message
    UnassignedAgain,
    /// `Worker.run`'s deadlock check reports EC 2114 on the state whose expansion raised
    Deadlock,
}

/// Whether `Worker.run`'s deadlock check runs on a state after its expansion raised
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeadlockAfterError {
    /// Deadlock is not checked, or a successor reached `Worker.addElement` before the error
    NotReported,
    /// Deadlock is checked and no successor reached `Worker.addElement` before the error, so
    /// the check sees nothing generated and reports a deadlock, which only `-continue` prints
    Reported,
}

impl DeadlockAfterError {
    /// Both values, for callers that cover each one
    pub const ALL: [DeadlockAfterError; 2] = [Self::NotReported, Self::Reported];
}

/// Whether evaluation done to recover or show a trace has effects TLC's run shows
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryVisibility {
    /// TLC evaluates this too as it recovers the trace, so its prints, `TLCSet` writes and
    /// random draws are TLC's and must happen exactly as TLC's do
    TlcVisibleEffects,
    /// TLC evaluates nothing here: the evaluation must print nothing, write no register and
    /// draw nothing that TLC's run would see
    DiagnosticOnly,
}

/// How a warpspec run shows a counterexample trace. It never changes what TLC's recovery
/// requires or whether a run must stop unresolved, only what is printed once that is decided
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceDisplayPolicy {
    /// The whole trace is shown
    Full,
    /// `--trace-limit`: the engine keeps at most that many states rebuilding the trace for
    /// display, and shows a notice instead of a trace that needs more
    Truncated,
    /// `--no-trace`: no trace is shown
    Omitted,
}

impl TraceDisplayPolicy {
    /// Every display policy, for callers that cover each one
    pub const ALL: [TraceDisplayPolicy; 3] = [Self::Full, Self::Truncated, Self::Omitted];
}

/// The spec features that bear on TLC's recovery of a trace
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SpecFeatures {
    /// The cfg names a SYMMETRY, so a fingerprint stands for a whole symmetry class
    pub symmetry: bool,
    /// The cfg names a VIEW, so a fingerprint stands for every state with that view
    pub view: bool,
    /// The cfg names a CONSTRAINT
    pub constraint: bool,
    /// The cfg names an ACTION_CONSTRAINT
    pub action_constraint: bool,
}

impl SpecFeatures {
    /// Whether a fingerprint can stand for more than one state, under VIEW or SYMMETRY
    pub const fn fingerprints_alias(self) -> bool {
        self.symmetry || self.view
    }

    /// Whether a constraint can prune a successor the search generated
    pub const fn prunes(self) -> bool {
        self.constraint || self.action_constraint
    }

    /// Every combination of the four features, for callers that cover each one
    pub const ALL: [SpecFeatures; 16] = {
        let mut all = [SpecFeatures {
            symmetry: false,
            view: false,
            constraint: false,
            action_constraint: false,
        }; 16];
        let mut i = 0;
        while i < 16 {
            all[i] = SpecFeatures {
                symmetry: i & 1 != 0,
                view: i & 2 != 0,
                constraint: i & 4 != 0,
                action_constraint: i & 8 != 0,
            };
            i += 1;
        }
        all
    };
}

/// Whether the last state TLC expanded on the trace, the one whose expansion met the failure
/// or the parent of the failing successor, is an initial state
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExpandedState {
    /// An initial state, which TLC prints as it holds it (`TLCState.isInitial`)
    Initial,
    /// A state past the initial ones, which TLC recovers by its fingerprint along with every
    /// state before it
    Reached,
}

impl ExpandedState {
    /// Both kinds, for callers that cover each one
    pub const ALL: [ExpandedState; 2] = [Self::Initial, Self::Reached];
}

/// Where an evaluation error that stopped the run was raised
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EvalErrorSite {
    /// Checking an initial state as Init gave it: an invariant, a CONSTRAINT or a `PROPERTY`'s
    /// initial predicate raised on it, and TLC prints that state as it holds it
    InitialState,
    /// Generating the successors of a state with Next (`Tool.getNextStates` in `Worker.run`):
    /// the trace ends in the state being expanded, and `-continue` traces it again as a
    /// deadlock where the deadlock check runs after the error
    Expansion(ExpandedState, DeadlockAfterError),
    /// The CONSTRAINT or ACTION_CONSTRAINT on a successor raised, or fingerprinting it under
    /// VIEW did (`Worker.addElement`): the trace ends in that successor
    SuccessorConstraint(ExpandedState),
    /// A successor leaves a variable unassigned (EC 2109, `Worker.addElement`): the trace ends
    /// in that successor, and `-continue` traces it twice
    SuccessorUnassigned(ExpandedState),
    /// An invariant or `[][A]_v` conjunct raised on a successor, kept, seen or pruned alike:
    /// the trace ends in that successor, and `-continue` traces it twice
    SuccessorCheck(ExpandedState),
}

/// Where a false invariant was found
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InvariantSite {
    /// An initial state as Init gave it, which TLC prints as it holds it
    InitialState,
    /// A successor of the expanded state that both constraints keep or one prunes: TLC never
    /// checks an invariant on a successor it has seen
    Successor(ExpandedState),
}

/// The failure a counterexample trace leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceFailure {
    /// A state whose expansion generated no successor, while the cfg checks deadlock. TLC
    /// counts a successor before it applies the constraints, so a state whose successors are
    /// all pruned is no deadlock
    Deadlock(ExpandedState),
    /// An invariant that is false
    Invariant(InvariantSite),
    /// A `PROPERTY`'s initial predicate false on an initial state as Init gave it
    InitialProperty,
    /// A `[][A]_v` conjunct of the `PROPERTY` false on a step from the expanded state to a
    /// successor, kept, seen or pruned alike
    ActionProperty(ExpandedState),
    /// An evaluation error that stopped the run
    EvalError(EvalErrorSite),
    /// A temporal property violated by a behavior, whose states TLC's liveness checker
    /// recovers by fingerprint from its behavior graph in every mode
    Liveness,
}

/// The shape of the trace TLC prints for a failure
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceShape {
    /// One initial state, failing as Init gave it, which TLC prints as it holds it
    InitialCheck,
    /// A path ending in the state whose expansion met the failure
    Expanded(ExpandedState),
    /// A path ending in a failing successor of its last expanded state
    Successor(ExpandedState),
    /// A behavior the liveness checker found, every state of it recovered by fingerprint
    Behavior,
}

impl TraceFailure {
    /// Every failure, each once, for callers that cover each one
    pub const ALL: [TraceFailure; 20] = {
        use DeadlockAfterError::{NotReported, Reported};
        use ExpandedState::{Initial, Reached};
        [
            Self::Deadlock(Initial),
            Self::Deadlock(Reached),
            Self::Invariant(InvariantSite::InitialState),
            Self::Invariant(InvariantSite::Successor(Initial)),
            Self::Invariant(InvariantSite::Successor(Reached)),
            Self::InitialProperty,
            Self::ActionProperty(Initial),
            Self::ActionProperty(Reached),
            Self::EvalError(EvalErrorSite::InitialState),
            Self::EvalError(EvalErrorSite::Expansion(Initial, NotReported)),
            Self::EvalError(EvalErrorSite::Expansion(Initial, Reported)),
            Self::EvalError(EvalErrorSite::Expansion(Reached, NotReported)),
            Self::EvalError(EvalErrorSite::Expansion(Reached, Reported)),
            Self::EvalError(EvalErrorSite::SuccessorConstraint(Initial)),
            Self::EvalError(EvalErrorSite::SuccessorConstraint(Reached)),
            Self::EvalError(EvalErrorSite::SuccessorUnassigned(Initial)),
            Self::EvalError(EvalErrorSite::SuccessorUnassigned(Reached)),
            Self::EvalError(EvalErrorSite::SuccessorCheck(Initial)),
            Self::EvalError(EvalErrorSite::SuccessorCheck(Reached)),
            Self::Liveness,
        ]
    };

    /// The shape of the trace TLC prints for this failure
    pub const fn shape(self) -> TraceShape {
        match self {
            Self::Invariant(InvariantSite::InitialState)
            | Self::InitialProperty
            | Self::EvalError(EvalErrorSite::InitialState) => TraceShape::InitialCheck,
            Self::Deadlock(at) | Self::EvalError(EvalErrorSite::Expansion(at, _)) => {
                TraceShape::Expanded(at)
            }
            Self::Invariant(InvariantSite::Successor(from))
            | Self::ActionProperty(from)
            | Self::EvalError(
                EvalErrorSite::SuccessorConstraint(from)
                | EvalErrorSite::SuccessorUnassigned(from)
                | EvalErrorSite::SuccessorCheck(from),
            ) => TraceShape::Successor(from),
            Self::Liveness => TraceShape::Behavior,
        }
    }

    /// Whether TLC's `-continue` searches on past this failure: only a false invariant or a
    /// false `[][A]_v` conjunct, which `ModelChecker$DoInitFunctor.addElement` and
    /// `Worker.doNextCheckInvariants` and `doNextCheckImplied` print and pass over under
    /// `TLCGlobals.continuation`. A false initial predicate (EC 2108, thrown without reading
    /// it), a deadlock, an evaluation error or a liveness violation ends the run
    pub const fn continues_under_continue(self) -> bool {
        match self {
            Self::Invariant(_) | Self::ActionProperty(_) => true,
            Self::Deadlock(_) | Self::InitialProperty | Self::EvalError(_) | Self::Liveness => {
                false
            }
        }
    }
}

/// Everything that decides how a trace is recovered and shown
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecoveryContext {
    /// TLC's search mode
    pub mode: CheckMode,
    /// How warpspec's search stores the states it has seen
    pub storage: StorageMode,
    /// How warpspec's engine comes by the trace's states
    pub engine_states: StateSource,
    /// The spec features that bear on recovery
    pub features: SpecFeatures,
    /// The failure the trace leads to
    pub failure: TraceFailure,
    /// How the trace is shown, read only once the recovery is decided ([`trace_emission`])
    pub display: TraceDisplayPolicy,
}

impl RecoveryContext {
    /// Whether TLC's search ends at this failure or goes on past it, which follows from the
    /// mode and the failure rather than being chosen
    pub const fn continuation(self) -> SearchContinuation {
        continuation_of(self.mode, self.failure)
    }
}

/// Whether TLC's search in `mode` ends at `failure` or goes on past it
pub const fn continuation_of(mode: CheckMode, failure: TraceFailure) -> SearchContinuation {
    match (mode, failure.continues_under_continue()) {
        (CheckMode::Continue, true) => SearchContinuation::Continuing,
        (CheckMode::Continue, false)
        | (
            CheckMode::Bfs
            | CheckMode::Dfid
            | CheckMode::Simulate
            | CheckMode::Generate
            | CheckMode::Conform,
            _,
        ) => SearchContinuation::Ending,
    }
}

/// Whether a successor the constraints pruned can match a trace state's fingerprint before
/// the state the search found, which TLC's recovery generates since it applies no constraint
/// while the search never fingerprinted it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrunedTwinRisk {
    /// No: fingerprints stand for single states, no constraint prunes, or TLC recovers
    /// nothing by fingerprint
    Absent,
    /// Yes: under VIEW or SYMMETRY with a CONSTRAINT or ACTION_CONSTRAINT, TLC's recovery may
    /// meet a pruned successor that fingerprints alike first, or fail evaluating the VIEW on
    /// one, so an engine must check the pruned successors before each match
    Present,
}

/// What TLC's recovery of a trace takes, which depends only on TLC's mode, the failure and the
/// spec's features: never on the display, warpspec's storage, or how its engine holds states.
/// Only [`recovery_requirements`] makes one, so its parts always agree
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecoveryRequirements {
    shape: TraceShape,
    tlc_states: StateSource,
    last_state: bool,
    final_action: FinalActionRebuild,
    pruned_twins: PrunedTwinRisk,
    continuation: SearchContinuation,
    passes: RecoveryPasses,
}

impl RecoveryRequirements {
    /// The shape of the trace TLC prints
    pub const fn shape(self) -> TraceShape {
        self.shape
    }

    /// How TLC comes by the trace's states up to its last expanded state
    pub const fn tlc_states(self) -> StateSource {
        self.tlc_states
    }

    /// Whether TLC rebuilds the final step to the failing successor
    pub const fn final_action(self) -> FinalActionRebuild {
        self.final_action
    }

    /// Whether a pruned successor can match a fingerprint first
    pub const fn pruned_twins(self) -> PrunedTwinRisk {
        self.pruned_twins
    }

    /// Whether the search ends at the failure or goes on past it
    pub const fn continuation(self) -> SearchContinuation {
        self.continuation
    }

    /// How many times TLC recovers and prints the trace
    pub const fn passes(self) -> RecoveryPasses {
        self.passes
    }

    /// Whether TLC takes `phase` in each pass
    pub const fn takes(self, phase: RecoveryPhase) -> bool {
        match phase {
            RecoveryPhase::PrefixRecovery => {
                matches!(self.tlc_states, StateSource::RecoveredFromFingerprint)
            }
            RecoveryPhase::LastStateRecovery => self.last_state,
            RecoveryPhase::FinalActionRebuild => {
                matches!(self.final_action, FinalActionRebuild::RebuildFromParent)
            }
            RecoveryPhase::EnginePathRebuild | RecoveryPhase::Formatting => false,
        }
    }
}

/// What TLC's recovery of a trace to `failure` takes in `mode` with `features`. The display
/// policy is no argument, so `--no-trace` and `--trace-limit` cannot change it
pub const fn recovery_requirements(
    mode: CheckMode,
    failure: TraceFailure,
    features: SpecFeatures,
) -> RecoveryRequirements {
    let shape = failure.shape();
    let fingerprint_mode = matches!(mode, CheckMode::Bfs | CheckMode::Continue);
    // (states before the last expanded one, the last expanded one, the final successor)
    let (prefix, last_state, final_step) = match shape {
        // `DoInitFunctor.addElement` prints the state Init gave
        TraceShape::InitialCheck => (false, false, false),
        // the liveness checker's graph holds fingerprints only, whatever the search mode, and
        // `LiveWorker.printTrace` recovers the whole behavior in one walk
        TraceShape::Behavior => (true, false, false),
        // `DFIDWorker.printErrorTrace` prints its `stateStack`, `SimulationWorker` the
        // behavior it holds, and conformance the log it matched, none regenerating a step;
        // `TLCTrace.printTrace` prints an initial last state as it holds it
        TraceShape::Expanded(at) => {
            let reached = fingerprint_mode && matches!(at, ExpandedState::Reached);
            (reached, reached, false)
        }
        TraceShape::Successor(from) => {
            let reached = fingerprint_mode && matches!(from, ExpandedState::Reached);
            (reached, reached, fingerprint_mode)
        }
    };
    let tlc_states = if prefix {
        StateSource::RecoveredFromFingerprint
    } else {
        StateSource::HeldState
    };
    let final_action = if final_step {
        FinalActionRebuild::RebuildFromParent
    } else {
        FinalActionRebuild::NotNeeded
    };
    // the final step matches by equality, so only fingerprint recovery can meet a twin
    let pruned_twins = if prefix && features.fingerprints_alias() && features.prunes() {
        PrunedTwinRisk::Present
    } else {
        PrunedTwinRisk::Absent
    };
    // `setErrState` latches the first error unless the search continues
    let passes = match (mode, failure) {
        (CheckMode::Continue, TraceFailure::EvalError(EvalErrorSite::SuccessorCheck(_))) => {
            RecoveryPasses::Twice(SecondTrace::RaisedAgain)
        }
        (CheckMode::Continue, TraceFailure::EvalError(EvalErrorSite::SuccessorUnassigned(_))) => {
            RecoveryPasses::Twice(SecondTrace::UnassignedAgain)
        }
        (
            CheckMode::Continue,
            TraceFailure::EvalError(EvalErrorSite::Expansion(_, DeadlockAfterError::Reported)),
        ) => RecoveryPasses::Twice(SecondTrace::Deadlock),
        _ => RecoveryPasses::Once,
    };
    RecoveryRequirements {
        shape,
        tlc_states,
        last_state,
        final_action,
        pruned_twins,
        continuation: continuation_of(mode, failure),
        passes,
    }
}

/// One phase of recovering and showing a trace. Where TLC's recovery fails decides what it
/// printed before failing: nothing in the states before the last expanded one, those states
/// in the last expanded one, and the whole path in the final step
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryPhase {
    /// TLC recovers the states before the trace's last expanded state by fingerprint
    /// (`ConcurrentTLCTrace.getTrace`), or a liveness behavior's states
    /// (`LiveWorker.printTrace`)
    PrefixRecovery,
    /// TLC recovers the last expanded state by fingerprint from the state before it
    /// (`TLCTrace.printTrace`)
    LastStateRecovery,
    /// TLC rebuilds the final step to the failing successor from its parent by equality
    FinalActionRebuild,
    /// warpspec's engine regenerates its own path from parent fingerprints
    EnginePathRebuild,
    /// warpspec formats the trace's values for display. Evaluating ALIAS on a printed state is
    /// TLC's evaluation, not part of this phase
    Formatting,
}

impl RecoveryPhase {
    /// Every phase, in the order a run takes them
    pub const ALL: [RecoveryPhase; 5] = [
        Self::EnginePathRebuild,
        Self::PrefixRecovery,
        Self::LastStateRecovery,
        Self::FinalActionRebuild,
        Self::Formatting,
    ];

    /// TLC's own phases, in the order TLC takes them in each pass
    pub const TLC: [RecoveryPhase; 3] = [
        Self::PrefixRecovery,
        Self::LastStateRecovery,
        Self::FinalActionRebuild,
    ];

    /// Whether TLC matches this phase's states by fingerprint, where a pruned twin can match
    pub const fn matches_by_fingerprint(self) -> bool {
        match self {
            Self::PrefixRecovery | Self::LastStateRecovery => true,
            Self::FinalActionRebuild | Self::EnginePathRebuild | Self::Formatting => false,
        }
    }
}

/// What TLC's recovery of a trace takes and what each phase may do, for one failure
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecoveryPlan {
    context: RecoveryContext,
    requirements: RecoveryRequirements,
}

/// Plans the recovery of the trace that `context` describes
pub const fn plan_trace_recovery(context: &RecoveryContext) -> RecoveryPlan {
    RecoveryPlan {
        context: *context,
        requirements: recovery_requirements(context.mode, context.failure, context.features),
    }
}

/// How Worker.doPostCondition reconstructs the counterexample after printing it,
/// even when the configuration names no postcondition
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CounterexampleRecovery {
    /// The worker recovers the prefix by fingerprint and rebuilds the final successor
    KeptSuccessor,
    /// A pruned successor or deadlock has no further trace record. The worker
    /// matches the last expanded state by equality, or regenerates it from Init
    HeldParent,
}

impl RecoveryPlan {
    /// The separate walk made by Worker.doNextSetErr. Continued violations go
    /// directly to printTrace, while deadlocks still go through doNextSetErr
    const fn worker_walk(&self, pruned: bool) -> Option<CounterexampleRecovery> {
        use CounterexampleRecovery::{HeldParent, KeptSuccessor};
        match (self.context.mode, self.context.failure) {
            (
                CheckMode::Bfs,
                TraceFailure::Invariant(InvariantSite::Successor(_))
                | TraceFailure::ActionProperty(_),
            ) => Some(if pruned { HeldParent } else { KeptSuccessor }),
            (
                CheckMode::Bfs | CheckMode::Continue,
                TraceFailure::Deadlock(_)
                | TraceFailure::EvalError(EvalErrorSite::Expansion(_, DeadlockAfterError::Reported)),
            ) => Some(HeldParent),
            _ => None,
        }
    }

    /// The context the plan was made for
    pub const fn context(&self) -> RecoveryContext {
        self.context
    }

    /// What TLC's recovery takes, the same for every display, storage and engine
    pub const fn requirements(&self) -> RecoveryRequirements {
        self.requirements
    }

    /// Whether the search ends at the failure or goes on past it
    pub const fn continuation(&self) -> SearchContinuation {
        self.requirements.continuation
    }

    /// How many times TLC recovers and prints the trace
    pub const fn passes(&self) -> RecoveryPasses {
        self.requirements.passes
    }

    /// Whether the run takes `phase`, and if so whether its effects are TLC's. TLC's own
    /// phases run Next again with TLC-visible effects where TLC runs them, once per pass, and
    /// under `-continue` in the middle of the search; warpspec's never have any. An engine
    /// that names its path's steps as it replays TLC's recovery takes the effects as TLC's
    /// phase, never as its own rebuild's
    pub const fn effects(&self, phase: RecoveryPhase) -> Option<RecoveryVisibility> {
        if self.performs(phase) {
            Some(match phase {
                RecoveryPhase::PrefixRecovery
                | RecoveryPhase::LastStateRecovery
                | RecoveryPhase::FinalActionRebuild => RecoveryVisibility::TlcVisibleEffects,
                RecoveryPhase::EnginePathRebuild | RecoveryPhase::Formatting => {
                    RecoveryVisibility::DiagnosticOnly
                }
            })
        } else {
            None
        }
    }

    /// Whether the run takes `phase` at all
    pub const fn performs(&self, phase: RecoveryPhase) -> bool {
        match phase {
            RecoveryPhase::PrefixRecovery
            | RecoveryPhase::LastStateRecovery
            | RecoveryPhase::FinalActionRebuild => self.requirements.takes(phase),
            RecoveryPhase::EnginePathRebuild => matches!(
                self.context.engine_states,
                StateSource::RecoveredFromFingerprint
            ),
            RecoveryPhase::Formatting => true,
        }
    }

    /// Whether TLC takes any phase that evaluates Next again
    pub const fn tlc_evaluates(&self) -> bool {
        self.requirements.takes(RecoveryPhase::PrefixRecovery)
            || self.requirements.takes(RecoveryPhase::LastStateRecovery)
            || self.requirements.takes(RecoveryPhase::FinalActionRebuild)
    }

    /// Whether printing or building the worker counterexample can run visible effects
    pub const fn evaluates_effects(&self) -> bool {
        self.tlc_evaluates() || self.worker_walk(false).is_some()
    }

    /// Whether an engine must give evidence of what TLC meets in `phase`, in each pass, before
    /// the run may report its verdict: each of TLC's phases the plan takes, whatever the
    /// display
    pub const fn evidence_required(&self, phase: RecoveryPhase) -> bool {
        self.requirements.takes(phase)
    }

    /// The failure after exhausting every action without finding the held successor
    ///
    /// TLCTrace passes a missing successor of an initial state to the printer, which
    /// raises a NullPointerException (EC 1000) instead of taking the exit-1 path
    pub const fn exhausted_actions(&self, phase: RecoveryPhase) -> RecoveryFailureKind {
        if matches!(
            (self.requirements.shape, phase),
            (
                TraceShape::Successor(ExpandedState::Initial),
                RecoveryPhase::FinalActionRebuild
            )
        ) {
            RecoveryFailureKind::NullSuccessor
        } else {
            RecoveryFailureKind::NoMatchingTransition
        }
    }

    /// The failure TLC's printer meets on a pass with `evidence`: the first step that fails
    /// like TLC, where a successor no action gives again is the null successor TLC's printer
    /// raises on for an initial parent rather than the exit it takes otherwise
    pub const fn printer_failure(&self, evidence: PassEvidence) -> Option<RecoveryFailureKind> {
        let steps = [
            (RecoveryPhase::PrefixRecovery, evidence.prefix),
            (RecoveryPhase::LastStateRecovery, evidence.last_state),
            (RecoveryPhase::FinalActionRebuild, evidence.final_step),
        ];
        let mut i = 0;
        while i < steps.len() {
            if let (phase, StepEvidence::FailsLikeTlc(kind)) = steps[i] {
                return Some(match kind {
                    RecoveryFailureKind::NoMatchingTransition => self.exhausted_actions(phase),
                    other => other,
                });
            }
            i += 1;
        }
        None
    }

    /// Whether `kind` can happen in `phase` under this plan: a pruned twin only where TLC
    /// matches by fingerprint, under the feature that aliases fingerprints, with a constraint
    /// that prunes, and a miss on the initial state only where TLC recovers it
    pub const fn admits(&self, phase: RecoveryPhase, kind: RecoveryFailureKind) -> bool {
        if !self.evidence_required(phase) {
            return false;
        }
        let f = self.context.features;
        let twin_phase = phase.matches_by_fingerprint();
        match kind {
            RecoveryFailureKind::NoMatchingInitialState => {
                matches!(phase, RecoveryPhase::PrefixRecovery)
            }
            RecoveryFailureKind::RecoveredNull => false,
            RecoveryFailureKind::NullSuccessor => {
                matches!(phase, RecoveryPhase::FinalActionRebuild)
                    && matches!(
                        self.exhausted_actions(phase),
                        RecoveryFailureKind::NullSuccessor
                    )
            }
            RecoveryFailureKind::NoMatchingTransition
            | RecoveryFailureKind::EvalFault(_)
            | RecoveryFailureKind::TooManyNextStates
            | RecoveryFailureKind::ActionSplitAmbiguous => true,
            RecoveryFailureKind::PrunedByConstraint => twin_phase && f.view && f.prunes(),
            RecoveryFailureKind::PrunedSymmetryTwin => twin_phase && f.symmetry && f.prunes(),
        }
    }

    /// Whether `uncertainty` can arise in `phase` under this plan
    pub const fn admits_uncertainty(&self, phase: RecoveryPhase, uncertainty: Uncertainty) -> bool {
        if !self.evidence_required(phase) {
            return false;
        }
        match uncertainty {
            Uncertainty::PrunedTwin => {
                phase.matches_by_fingerprint()
                    && matches!(self.requirements.pruned_twins, PrunedTwinRisk::Present)
            }
            Uncertainty::MaxSetSize | Uncertainty::EncodingLimit | Uncertainty::RaisedClass => true,
        }
    }

    /// Whether warpspec models what TLC prints and does when its recovery fails this way: not
    /// for a liveness behavior, whose recovery `LiveWorker` reports its own way, not for a
    /// failure in a two-pass recovery. A printer exception during a successor check
    /// error interrupts Worker before doNextFailed. The replay's exit and counts
    /// cannot stand in for the printer exception's own exit and counts
    pub const fn models_failure(&self, kind: RecoveryFailureKind) -> bool {
        !matches!(self.requirements.shape, TraceShape::Behavior)
            && !matches!(self.requirements.passes, RecoveryPasses::Twice(_))
            && !matches!(
                (self.context.failure, kind.tlc_effect()),
                (
                    TraceFailure::EvalError(EvalErrorSite::SuccessorCheck(_)),
                    TlcRecoveryEffect::EndsTrace
                )
            )
    }
}

/// A way TLC's recovery of a trace differs from the search's path, which an engine has shown
/// TLC meets exactly
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryFailureKind {
    /// Init does not give the trace's initial state again: `ConcurrentTLCTrace.getTrace` reads
    /// the missing state, and `ModelChecker.printTraceAndStop` reports the
    /// `NullPointerException` as EC 1000 before any state is printed
    NoMatchingInitialState,
    /// No action gives a later state again: TLC prints EC 2123 and EC 2128 and exits 1
    NoMatchingTransition,
    /// Under VIEW, a successor a CONSTRAINT or ACTION_CONSTRAINT pruned fingerprints alike
    /// before the state the search found, and TLC's recovery, which applies no constraint,
    /// prints it instead and goes on from it
    PrunedByConstraint,
    /// Under SYMMETRY, a pruned successor in the same symmetry class comes before the state
    /// the search found, and TLC prints that twin instead and goes on from it
    PrunedSymmetryTwin,
    /// The initial parent's missing successor reaches the printer, not System.exit
    NullSuccessor,
    /// The printer failed but the worker independently verified the entire path
    RecoveredNull,
    /// Generating, fingerprinting or printing a successor raises an error TLC raises
    /// too, which `ModelChecker.printTraceAndStop` reports as EC 1000, ending the trace
    EvalFault(crate::RaisedKind),
    /// An action reached generates more successors than TLC's `StateVec` cap (`-maxSetSize`),
    /// and TLC throws `Too many possible next states`, ending the trace
    TooManyNextStates,
    /// An earlier action in TLC's split of Next (`Tool.getActions`) gives the same state, so
    /// TLC names that action for the step and goes on
    ActionSplitAmbiguous,
}

/// What a recovery failure does to TLC's printing of the trace
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TlcRecoveryEffect {
    /// TLC prints EC 2123 and EC 2128 and calls `System.exit(1)`, so the run exits 1 whatever
    /// its verdict, with no postconditions and no `-dumpTrace`
    ExitsRun,
    /// TLC stops printing with EC 1000. The verdict of an ending search stands
    EndsTrace,
    /// TLC prints another state or action and goes on recovering from what it found, with
    /// no error
    PrintsOther,
}

impl RecoveryFailureKind {
    /// Every kind, for callers that cover each one
    pub const ALL: [RecoveryFailureKind; 13] = [
        Self::NoMatchingInitialState,
        Self::NoMatchingTransition,
        Self::NullSuccessor,
        Self::RecoveredNull,
        Self::PrunedByConstraint,
        Self::PrunedSymmetryTwin,
        Self::EvalFault(crate::RaisedKind::Core),
        Self::EvalFault(crate::RaisedKind::Module),
        Self::EvalFault(crate::RaisedKind::Assert),
        Self::EvalFault(crate::RaisedKind::Undefined),
        Self::EvalFault(crate::RaisedKind::Unknown),
        Self::TooManyNextStates,
        Self::ActionSplitAmbiguous,
    ];

    /// A printer-only failure does not prevent Worker.doPostCondition from
    /// constructing a fresh counterexample
    pub const fn blocks_finalizers(self) -> bool {
        !matches!(self, Self::RecoveredNull)
            && matches!(
                self.tlc_effect(),
                TlcRecoveryEffect::ExitsRun | TlcRecoveryEffect::EndsTrace
            )
    }

    /// What this failure does to TLC's printing of the trace
    pub const fn tlc_effect(self) -> TlcRecoveryEffect {
        match self {
            Self::NoMatchingTransition => TlcRecoveryEffect::ExitsRun,
            Self::NullSuccessor
            | Self::RecoveredNull
            | Self::NoMatchingInitialState
            | Self::EvalFault(_)
            | Self::TooManyNextStates => TlcRecoveryEffect::EndsTrace,
            Self::PrunedByConstraint | Self::PrunedSymmetryTwin | Self::ActionSplitAmbiguous => {
                TlcRecoveryEffect::PrintsOther
            }
        }
    }
}

/// A recovery failure and the phase TLC met it in, which decides what TLC printed before it.
/// Only [`decide_recovery`] makes one, in a phase the plan takes
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecoveryFailure {
    phase: RecoveryPhase,
    kind: RecoveryFailureKind,
}

impl RecoveryFailure {
    /// The phase TLC met the failure in, one of [`RecoveryPhase::TLC`]
    pub const fn phase(self) -> RecoveryPhase {
        self.phase
    }

    /// How TLC's recovery failed
    pub const fn kind(self) -> RecoveryFailureKind {
        self.kind
    }
}

/// What an engine could not tell about TLC's recovery
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Uncertainty {
    /// Whether a pruned successor that fingerprints alike comes before the match, or raises
    /// fingerprinting under VIEW
    PrunedTwin,
    /// Whether an action reached passes TLC's `StateVec` cap
    MaxSetSize,
    /// A successor TLC regenerates leaves warpspec's state encoding, so what TLC meets there
    /// is not known
    EncodingLimit,
    /// The regeneration raises an error whose Java class decides what TLC does, and the
    /// engine cannot tell the class
    RaisedClass,
}

impl Uncertainty {
    /// Every uncertainty, for callers that cover each one
    pub const ALL: [Uncertainty; 4] = [
        Self::PrunedTwin,
        Self::MaxSetSize,
        Self::EncodingLimit,
        Self::RaisedClass,
    ];
}

/// Why warpspec cannot show its trace or verdict matches TLC's, so the run must stop with no
/// verdict
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnresolvedRecoveryReason {
    /// The plan needs evidence of what TLC meets in this phase and the engine gathered none,
    /// as an engine that skips its trace search under `--no-trace` does
    EvidenceNotGathered(RecoveryPhase),
    /// The engine's rebuild of the trace passed `--trace-limit` before it gathered the
    /// evidence the plan needs
    OverTraceLimit,
    /// The engine could not regenerate its own path from the parent fingerprints
    EnginePathDiverged,
    /// The engine could not tell what TLC meets in this phase
    Uncertain(RecoveryPhase, Uncertainty),
    /// TLC's recovery fails this way in the middle of a `-continue` search, where warpspec
    /// cannot show what TLC's search and output do after it
    FailsWhileContinuing(RecoveryFailureKind),
    /// TLC's recovery fails this way where warpspec does not model what TLC prints and does
    /// ([`RecoveryPlan::models_failure`])
    UnmodeledFailure(RecoveryFailure),
    /// TLC prints other states or actions than the search found, and the engine does not hold
    /// the ones TLC prints
    NotTlcStates,
    /// TLC's recovery runs Next again, and the engine did not run its prints, `TLCSet` writes
    /// and random draws where TLC does
    EffectsNotReplayed,
    /// TLC's liveness checker recovers a behavior's states on another thread as it walks the
    /// cycle (`LiveWorker.printTrace`), so the order of that recovery's effects is not fixed
    /// and no engine can replay them as TLC's
    EffectsUnordered,
    /// The engine's evidence for this phase contradicts the plan: evidence for a phase TLC
    /// does not take, a failure the plan's features rule out, evidence with no path behind it,
    /// or none for a phase it needs
    PlanDisagreement(RecoveryPhase),
}

/// What TLC's recovery of a trace comes to. A formatting fallback is no part of it
/// ([`DiagnosticFormatOutcome`])
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceRecoveryOutcome {
    /// TLC recovers the trace as the search found it
    Succeeded,
    /// TLC's recovery fails this way, which the engine reproduces exactly: the failure that
    /// ends TLC's printing of the trace where there is one, else the first in TLC's order
    FailedLikeTlc(RecoveryFailure),
    /// warpspec cannot show what TLC's recovery meets, and the run stops with no verdict
    Unresolved(UnresolvedRecoveryReason),
}

impl TraceRecoveryOutcome {
    /// Whether the outcome is known to match TLC's, so the run may report what TLC reports:
    /// its verdict, or exit 1 where the recovery [`exits_run`](Self::exits_run)
    pub const fn settled(self) -> bool {
        match self {
            Self::Succeeded | Self::FailedLikeTlc(_) => true,
            Self::Unresolved(_) => false,
        }
    }

    /// Whether the failure prevents the worker from reaching postconditions or a trace dump
    pub const fn skips_postconditions(self) -> bool {
        match self {
            Self::FailedLikeTlc(f) => f.kind.blocks_finalizers(),
            Self::Succeeded | Self::Unresolved(_) => false,
        }
    }

    /// Whether TLC exits 1 in the recovery, which replaces the run's verdict
    pub const fn exits_run(self) -> bool {
        match self {
            Self::FailedLikeTlc(f) => matches!(f.kind.tlc_effect(), TlcRecoveryEffect::ExitsRun),
            Self::Succeeded | Self::Unresolved(_) => false,
        }
    }
}

/// What warpspec's engine has of its own path to the failure
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PathEvidence {
    /// The states the search found
    SearchStates,
    /// The states and actions TLC's recovery prints, where it prints others than the search
    /// found, and the search's own where it does not
    TlcRecoveredStates,
    /// Rebuilding the path for display passed `--trace-limit`. Evidence the engine gathered
    /// apart from the display still counts, and none gathered leaves the run unresolved
    OverTraceLimit,
    /// The engine did not rebuild the path
    NotGathered,
    /// Regenerating the path from parent fingerprints did not give the search's states
    Diverged,
}

impl PathEvidence {
    /// Every kind of path evidence, for callers that cover each one
    pub const ALL: [PathEvidence; 5] = [
        Self::SearchStates,
        Self::TlcRecoveredStates,
        Self::OverTraceLimit,
        Self::NotGathered,
        Self::Diverged,
    ];

    /// Whether the engine has a path its evidence can rest on
    const fn at_hand(self) -> bool {
        match self {
            Self::SearchStates | Self::TlcRecoveredStates | Self::OverTraceLimit => true,
            Self::NotGathered | Self::Diverged => false,
        }
    }
}

/// What an engine found TLC meets in one of TLC's recovery phases
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StepEvidence {
    /// The engine holds the plan takes no such phase, and looked at nothing
    NotRequired,
    /// The engine did not look
    NotGathered,
    /// TLC recovers every step of the phase as the search found it
    Clean,
    /// TLC's recovery fails this way in the phase
    FailsLikeTlc(RecoveryFailureKind),
    /// The engine could not tell what TLC meets in the phase
    Undetermined(Uncertainty),
}

/// What an engine found TLC meets in one pass of its recovery
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PassEvidence {
    /// Recovering the states before the last expanded one, or a liveness behavior
    pub prefix: StepEvidence,
    /// Recovering the last expanded state
    pub last_state: StepEvidence,
    /// Rebuilding the final step, which TLC does from the last state the search held, even
    /// where it printed another state for it
    pub final_step: StepEvidence,
}

impl PassEvidence {
    /// A pass the engine holds TLC never takes
    pub const NOT_REQUIRED: PassEvidence = PassEvidence {
        prefix: StepEvidence::NotRequired,
        last_state: StepEvidence::NotRequired,
        final_step: StepEvidence::NotRequired,
    };

    /// The evidence for one of TLC's phases
    const fn get(self, phase: RecoveryPhase) -> StepEvidence {
        match phase {
            RecoveryPhase::PrefixRecovery => self.prefix,
            RecoveryPhase::LastStateRecovery => self.last_state,
            RecoveryPhase::FinalActionRebuild => self.final_step,
            RecoveryPhase::EnginePathRebuild | RecoveryPhase::Formatting => {
                StepEvidence::NotRequired
            }
        }
    }
}

/// Whether the effects of TLC's recovery happened as TLC's do
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectEvidence {
    /// The actions TLC regenerates print nothing, write no register and draw nothing
    NoEffects,
    /// The engine ran them once per pass where TLC does: as the search stops, or under
    /// `-continue` at the failure in the middle of the search, before anything later reads
    /// them. Random draws follow TLC's streams: the states before the last expanded one from
    /// the stream `getTrace` resets, and the later phases from the stream the worker holds,
    /// which they advance for the rest of a `-continue` search
    ReplayedAsTlc,
    /// The engine did not run them where TLC does
    NotReplayed,
}

/// What an engine observed about a trace's recovery. Evidence after a failure that ends TLC's
/// printing of the trace is never read, since TLC never gets there. After one where TLC goes
/// on, the evidence for the last expanded state follows the states TLC recovered before it,
/// and the final step's starts from the state the search held, as TLC's does
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecoveryObservation {
    /// What the engine has of its own path
    pub path: PathEvidence,
    /// Whether the recovery's effects happened as TLC's
    pub effects: EffectEvidence,
    /// What TLC meets in its first pass
    pub first: PassEvidence,
    /// What TLC meets in its second pass, [`PassEvidence::NOT_REQUIRED`] where it takes one
    pub second: PassEvidence,
}

/// A recovery outcome together with the plan and path it was decided from, which only
/// [`decide_recovery`] makes, so what is printed follows the evidence that was decided
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DecidedRecovery {
    plan: RecoveryPlan,
    path: PathEvidence,
    outcome: TraceRecoveryOutcome,
}

/// Whether the worker walk can affect observable output
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkerObservers {
    /// The terminal walk has no visible effects
    None,
    /// A postcondition, dump or external effect observes the walk
    Present,
}

impl WorkerObservers {
    /// Combine the requested finalizers and the model's effect capabilities
    pub const fn from_sources(finalizer: bool, visible_effects: bool) -> Self {
        if finalizer || visible_effects {
            Self::Present
        } else {
            Self::None
        }
    }
}

/// Work TLC repeats with the call-stack tool after the worker reports an error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackReplay {
    /// No diagnostic expansion
    None,
    /// Build a complete action, then visit its successors in order
    Actions(ReplayOrigin),
}

/// Where the worker stopped, not a prediction of where the diagnostic pass stops
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayOrigin {
    /// Building an action or checking its constraints raised before admission
    BeforeAdmission {
        /// With -continue the diagnostic error prints its own trace again
        recover_again: bool,
    },
    /// The worker checked a pruned successor or one it had already inserted
    Check,
}

/// Work left after doNext applied constraints and consulted the worker's
/// fingerprint set. Every visit checks action properties before queueing
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayVisit(Fate);

impl ReplayVisit {
    /// The constraints determine pruning before the fingerprint lookup
    pub const fn pruned() -> Self {
        Self(Fate::Pruned)
    }

    /// The fingerprint set includes the worker's failing state if it was kept
    pub const fn admitted(seen: bool) -> Self {
        Self(if seen { Fate::Seen } else { Fate::Kept })
    }

    /// Which invariant check precedes the action properties, if any
    pub const fn invariant(self) -> Option<ReplayCheck> {
        match self.0 {
            Fate::Seen => None,
            Fate::Pruned => Some(ReplayCheck::PrunedInvariant),
            Fate::Kept => Some(ReplayCheck::Invariant),
        }
    }

    /// Whether a successor that passed all checks enters the queue
    pub const fn enqueue(self) -> bool {
        matches!(self.0, Fate::Kept)
    }
}

impl DecidedRecovery {
    /// Which diagnostic expansion follows the worker's recovery walks
    pub const fn stack_replay(&self, stack: KeepCallStack) -> StackReplay {
        if !self.outcome.settled()
            || self.outcome.exits_run()
            || !matches!(stack, KeepCallStack::Kept)
        {
            return StackReplay::None;
        }
        let recover_again = match self.plan.context.mode {
            CheckMode::Continue => true,
            CheckMode::Bfs => false,
            CheckMode::Dfid | CheckMode::Simulate | CheckMode::Generate | CheckMode::Conform => {
                return StackReplay::None;
            }
        };
        match self.plan.context.failure {
            TraceFailure::EvalError(site) => match site {
                // doNextSetErr records an incomplete successor with keepCallStack false
                EvalErrorSite::InitialState | EvalErrorSite::SuccessorUnassigned(_) => {
                    StackReplay::None
                }
                EvalErrorSite::Expansion(_, DeadlockAfterError::Reported) if recover_again => {
                    StackReplay::None
                }
                EvalErrorSite::Expansion(..) | EvalErrorSite::SuccessorConstraint(_) => {
                    StackReplay::Actions(ReplayOrigin::BeforeAdmission { recover_again })
                }
                EvalErrorSite::SuccessorCheck(_) => StackReplay::Actions(ReplayOrigin::Check),
            },
            TraceFailure::Deadlock(_)
            | TraceFailure::Invariant(_)
            | TraceFailure::InitialProperty
            | TraceFailure::ActionProperty(_)
            | TraceFailure::Liveness => StackReplay::None,
        }
    }

    /// A failed printer does not prove that the worker also missed the successor
    pub fn with_worker(mut self, worker: PassEvidence) -> Option<Self> {
        use RecoveryFailureKind as K;
        use StepEvidence::{Clean, FailsLikeTlc, NotRequired};
        if !matches!(worker.prefix, Clean | NotRequired)
            || !matches!(worker.last_state, Clean | NotRequired)
        {
            return None;
        }
        match (&mut self.outcome, worker.final_step) {
            (TraceRecoveryOutcome::FailedLikeTlc(f), step) if f.kind == K::NullSuccessor => {
                match step {
                    Clean => f.kind = K::RecoveredNull,
                    FailsLikeTlc(K::NoMatchingTransition | K::NullSuccessor) => {}
                    _ => return None,
                }
            }
            // the worker stops at the same action error before calling any finalizer
            (TraceRecoveryOutcome::FailedLikeTlc(f), FailsLikeTlc(kind))
                if f.phase == RecoveryPhase::FinalActionRebuild
                    && f.kind == kind
                    && kind.blocks_finalizers() => {}
            (TraceRecoveryOutcome::Succeeded, Clean | NotRequired) => {}
            _ => return None,
        }
        Some(self)
    }

    /// Worker.doNextSetErr builds its own counterexample after printTraceAndStop
    /// returns, even when the printer threw. Only an exit or an unsettled trace
    /// precludes the walk. Without observers its terminal effects are dead
    pub const fn counterexample(
        &self,
        pruned: bool,
        observed: WorkerObservers,
    ) -> Option<CounterexampleRecovery> {
        // even without prints or finalizers, the diagnostic expansion can read
        // the registers the worker restored while rebuilding its counterexample
        let diagnostic = matches!(
            self.stack_replay(KeepCallStack::Kept),
            StackReplay::Actions(ReplayOrigin::BeforeAdmission {
                recover_again: false
            })
        );
        if (matches!(observed, WorkerObservers::Present) || diagnostic)
            && self.outcome.settled()
            && !self.outcome.exits_run()
        {
            self.plan.worker_walk(pruned)
        } else {
            None
        }
    }

    /// Apply a display limit after recovery without changing the evidence or outcome
    pub const fn emission_for(
        mut self,
        display: TraceDisplayPolicy,
        past_limit: bool,
    ) -> TraceEmission {
        self.plan.context.display = display;
        if past_limit
            && matches!(display, TraceDisplayPolicy::Truncated)
            && matches!(
                self.path,
                PathEvidence::SearchStates | PathEvidence::TlcRecoveredStates
            )
        {
            self.path = PathEvidence::OverTraceLimit;
        }
        trace_emission(&self)
    }

    /// The plan the outcome was decided under
    pub const fn plan(&self) -> RecoveryPlan {
        self.plan
    }

    /// The engine's path the outcome rests on
    pub const fn path(&self) -> PathEvidence {
        self.path
    }

    /// The outcome
    pub const fn outcome(&self) -> TraceRecoveryOutcome {
        self.outcome
    }
}

/// What one pass of TLC's recovery met
#[derive(Clone, Copy)]
struct PassFindings {
    /// The failure that ended TLC's printing of the trace
    ended: Option<RecoveryFailure>,
    /// The first failure after which TLC printed another state or action and went on
    other: Option<RecoveryFailure>,
}

/// Reads one pass of evidence in TLC's order; `taken` is whether TLC takes the pass at all
const fn read_pass(
    plan: &RecoveryPlan,
    pass: PassEvidence,
    taken: bool,
    path: PathEvidence,
) -> Result<PassFindings, UnresolvedRecoveryReason> {
    use UnresolvedRecoveryReason as Why;

    let mut found = PassFindings {
        ended: None,
        other: None,
    };
    let mut i = 0;
    while i < RecoveryPhase::TLC.len() {
        let phase = RecoveryPhase::TLC[i];
        i += 1;
        let evidence = pass.get(phase);
        if !(taken && plan.evidence_required(phase)) {
            match evidence {
                StepEvidence::NotRequired => continue,
                StepEvidence::NotGathered
                | StepEvidence::Clean
                | StepEvidence::FailsLikeTlc(_)
                | StepEvidence::Undetermined(_) => return Err(Why::PlanDisagreement(phase)),
            }
        }
        match evidence {
            StepEvidence::NotRequired => return Err(Why::PlanDisagreement(phase)),
            StepEvidence::NotGathered => {
                return Err(match path {
                    PathEvidence::OverTraceLimit => Why::OverTraceLimit,
                    PathEvidence::Diverged => Why::EnginePathDiverged,
                    PathEvidence::SearchStates
                    | PathEvidence::TlcRecoveredStates
                    | PathEvidence::NotGathered => Why::EvidenceNotGathered(phase),
                });
            }
            // evidence for a phase TLC takes rests on a path the engine has, whatever part of
            // it the display was cut to
            StepEvidence::Clean | StepEvidence::FailsLikeTlc(_) | StepEvidence::Undetermined(_)
                if !path.at_hand() =>
            {
                return Err(Why::PlanDisagreement(phase));
            }
            StepEvidence::Clean => {}
            StepEvidence::Undetermined(u) => {
                return Err(if plan.admits_uncertainty(phase, u) {
                    Why::Uncertain(phase, u)
                } else {
                    Why::PlanDisagreement(phase)
                });
            }
            StepEvidence::FailsLikeTlc(kind) => {
                let kind = match kind {
                    RecoveryFailureKind::NoMatchingTransition => plan.exhausted_actions(phase),
                    other => other,
                };
                if !plan.admits(phase, kind) {
                    return Err(Why::PlanDisagreement(phase));
                }
                if matches!(plan.continuation(), SearchContinuation::Continuing) {
                    return Err(Why::FailsWhileContinuing(kind));
                }
                let failure = RecoveryFailure { phase, kind };
                if !plan.models_failure(kind) {
                    return Err(Why::UnmodeledFailure(failure));
                }
                match kind.tlc_effect() {
                    TlcRecoveryEffect::ExitsRun | TlcRecoveryEffect::EndsTrace => {
                        found.ended = Some(failure);
                        return Ok(found);
                    }
                    TlcRecoveryEffect::PrintsOther => {
                        if found.other.is_none() {
                            found.other = Some(failure);
                        }
                    }
                }
            }
        }
    }
    Ok(found)
}

/// Decides TLC's recovery of the trace `plan` describes from what an engine observed. It
/// reads no display policy, so the same evidence gives the same outcome under `--no-trace`
/// and `--trace-limit`, and a phase TLC takes needs evidence whatever is shown. An engine
/// whose display rebuild stopped at `--trace-limit` may hold less of TLC's states, which can
/// leave the outcome unresolved, never settle it
pub const fn decide_recovery(
    plan: &RecoveryPlan,
    observation: RecoveryObservation,
) -> DecidedRecovery {
    DecidedRecovery {
        plan: *plan,
        path: observation.path,
        outcome: decide_recovery_outcome(plan, observation),
    }
}

/// The outcome of [`decide_recovery`] alone, for a caller that prints nothing from it
pub const fn decide_recovery_outcome(
    plan: &RecoveryPlan,
    observation: RecoveryObservation,
) -> TraceRecoveryOutcome {
    use TraceRecoveryOutcome::{FailedLikeTlc, Succeeded, Unresolved};
    use UnresolvedRecoveryReason as Why;

    // an engine holding its states has no path to diverge from
    if matches!(observation.path, PathEvidence::Diverged)
        && !plan.performs(RecoveryPhase::EnginePathRebuild)
    {
        return Unresolved(Why::PlanDisagreement(RecoveryPhase::EnginePathRebuild));
    }
    let first = match read_pass(plan, observation.first, true, observation.path) {
        Ok(found) => found,
        Err(why) => return Unresolved(why),
    };
    // `models_failure` refuses any failure in a two-pass recovery, so a second pass read
    // here follows a clean first one and needs no state from it
    let twice = matches!(plan.passes(), RecoveryPasses::Twice(_));
    if let Err(why) = read_pass(plan, observation.second, twice, observation.path) {
        return Unresolved(why);
    }
    if matches!(plan.requirements.shape, TraceShape::Behavior)
        && !matches!(observation.effects, EffectEvidence::NoEffects)
    {
        return Unresolved(Why::EffectsUnordered);
    }
    if plan.evaluates_effects() && matches!(observation.effects, EffectEvidence::NotReplayed) {
        return Unresolved(Why::EffectsNotReplayed);
    }
    if first.other.is_some() && !matches!(observation.path, PathEvidence::TlcRecoveredStates) {
        return Unresolved(Why::NotTlcStates);
    }
    match (first.ended, first.other) {
        (Some(failure), _) | (None, Some(failure)) => FailedLikeTlc(failure),
        (None, None) => Succeeded,
    }
}

/// How much of a trace is printed
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceExtent {
    /// The whole trace TLC prints, up to where a recovery failure ends it
    Full,
    /// The trace as `--trace-limit` lets the engine rebuild it
    UpToLimit,
}

/// What a run prints for one trace, decided only once the recovery outcome is known
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceEmission {
    /// Print nothing and stop the run with no verdict
    StopUnresolved(UnresolvedRecoveryReason),
    /// Print no trace (`--no-trace`); the verdict and the recovery's consequences stand
    Suppressed,
    /// Print a notice that the trace passed `--trace-limit`; the verdict stands, since the
    /// recovery outcome was settled without the display
    LimitNotice,
    /// Print the trace, once for each of TLC's passes
    Print {
        /// How much of it
        extent: TraceExtent,
        /// How many times
        passes: RecoveryPasses,
    },
}

/// What to print for a decided recovery, under the display its plan was made with and from
/// the path it was decided on. An unresolved outcome stops the run under every display, and
/// a display that needs a path the engine does not have stops it too
pub const fn trace_emission(decided: &DecidedRecovery) -> TraceEmission {
    use UnresolvedRecoveryReason as Why;
    if let TraceRecoveryOutcome::Unresolved(why) = decided.outcome {
        return TraceEmission::StopUnresolved(why);
    }
    let passes = decided.plan.passes();
    match (decided.plan.context.display, decided.path) {
        (TraceDisplayPolicy::Omitted, _) => TraceEmission::Suppressed,
        (
            TraceDisplayPolicy::Full,
            PathEvidence::SearchStates | PathEvidence::TlcRecoveredStates,
        ) => TraceEmission::Print {
            extent: TraceExtent::Full,
            passes,
        },
        (
            TraceDisplayPolicy::Truncated,
            PathEvidence::SearchStates | PathEvidence::TlcRecoveredStates,
        ) => TraceEmission::Print {
            extent: TraceExtent::UpToLimit,
            passes,
        },
        (TraceDisplayPolicy::Truncated, PathEvidence::OverTraceLimit) => TraceEmission::LimitNotice,
        // with no limit there is none to pass
        (TraceDisplayPolicy::Full, PathEvidence::OverTraceLimit) => {
            TraceEmission::StopUnresolved(Why::PlanDisagreement(RecoveryPhase::EnginePathRebuild))
        }
        (TraceDisplayPolicy::Full | TraceDisplayPolicy::Truncated, PathEvidence::NotGathered) => {
            TraceEmission::StopUnresolved(Why::EvidenceNotGathered(
                RecoveryPhase::EnginePathRebuild,
            ))
        }
        (TraceDisplayPolicy::Full | TraceDisplayPolicy::Truncated, PathEvidence::Diverged) => {
            TraceEmission::StopUnresolved(Why::EnginePathDiverged)
        }
    }
}

/// Whether a `--continue` run may print the traces it gathered
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContinueGate {
    /// Every emission is decided and none stops the run, so each trace may be printed, at its
    /// place among the run's output in TLC's order where the run prints TLC's output
    EmitAll,
    /// The emission at `index` stops the run, so no trace may be printed and the run stops
    /// with no verdict
    StopBeforeEmitting {
        /// The first stopping emission's place among those given
        index: usize,
        /// Why it stops the run
        reason: UnresolvedRecoveryReason,
    },
}

/// Gates a `--continue` run's traces on the emissions of all of their decided recoveries
/// ([`trace_emission`]), so none is printed before the run is known to be settled, whether an
/// outcome or the display stops it. TLC prints each as it meets it, so a run that prints
/// TLC's output holds all of it back until the gate opens
pub const fn gate_continue_emission(decided: &[DecidedRecovery]) -> ContinueGate {
    let mut index = 0;
    while index < decided.len() {
        if let TraceEmission::StopUnresolved(reason) = trace_emission(&decided[index]) {
            return ContinueGate::StopBeforeEmitting { index, reason };
        }
        index += 1;
    }
    ContinueGate::EmitAll
}

/// Whether warpspec could format a trace's values as TLC prints them. It is a display matter
/// only, with no effects, and no recovery outcome follows from it or leads to it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiagnosticFormatOutcome {
    /// Every value formatted as TLC prints it
    Formatted,
    /// A value has no TLC rendering warpspec can give, so it prints a marked fallback
    Unprintable,
}

/// How a printed trace's values read
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceText {
    /// As TLC prints them
    Tlc,
    /// With a marked fallback for a value warpspec cannot format as TLC does
    DiagnosticFallback,
}

impl DiagnosticFormatOutcome {
    /// Formatting is warpspec's own, so it never has effects TLC's run shows
    pub const fn visibility(self) -> RecoveryVisibility {
        RecoveryVisibility::DiagnosticOnly
    }

    /// How the printed values read
    pub const fn text(self) -> TraceText {
        match self {
            Self::Formatted => TraceText::Tlc,
            Self::Unprintable => TraceText::DiagnosticFallback,
        }
    }
}

/// A trace emission with how its values read, where it prints any
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RenderedTrace {
    /// What is printed, as the recovery outcome and display decided it
    pub emission: TraceEmission,
    /// How printed values read; `None` where nothing of the trace is printed
    pub text: Option<TraceText>,
}

/// Puts a formatting outcome on an emission, which it never changes: a fallback marks the text
/// of a trace that prints, and nothing else
pub const fn render_trace(
    emission: TraceEmission,
    format: DiagnosticFormatOutcome,
) -> RenderedTrace {
    let text = match emission {
        TraceEmission::Print { .. } => Some(format.text()),
        TraceEmission::StopUnresolved(_)
        | TraceEmission::Suppressed
        | TraceEmission::LimitNotice => None,
    };
    RenderedTrace { emission, text }
}

#[cfg(test)]
mod tests {
    use std::vec::Vec;

    use super::*;
    use ExpandedState::{Initial, Reached};
    use RecoveryFailureKind as K;
    use RecoveryPhase::{
        FinalActionRebuild as Final, LastStateRecovery as Last, PrefixRecovery as Prefix,
    };
    use StepEvidence::{Clean, FailsLikeTlc, NotGathered, NotRequired, Undetermined};
    use TraceRecoveryOutcome::{Succeeded, Unresolved};
    use UnresolvedRecoveryReason as Why;
    const EVAL_FAULT: K = K::EvalFault(crate::RaisedKind::Core);

    #[test]
    fn event_operands_are_inverses() {
        use BuildOutcome::*;
        for expected in [
            Intermediate,
            Kept,
            Pruned { code: 0 },
            Pruned { code: 7 },
            Failed { fault: 3, site: 17 },
            Fork,
        ] {
            let (tag, code, site) = expected.operands();
            assert_eq!(BuildOutcome::of_event(tag, code, site), Some(expected));
        }
        for (tag, code, site) in [
            (u32::MAX, 0, 0),
            (TracedBuild::Kept.as_wire(), 1, crate::NO_SITE),
            (TracedBuild::Kept.as_wire(), 0, 42),
            (TracedBuild::Pruned.as_wire(), 1, 42),
            (TracedBuild::Fork.as_wire(), 0, 42),
            (TracedBuild::Fork.as_wire(), 1, TraceSlots::FORK_SITE),
        ] {
            assert_eq!(BuildOutcome::of_event(tag, code, site), None);
        }
    }

    const NONE: SpecFeatures = SpecFeatures {
        symmetry: false,
        view: false,
        constraint: false,
        action_constraint: false,
    };

    const SYM_CONSTRAINT: SpecFeatures = SpecFeatures {
        symmetry: true,
        constraint: true,
        ..NONE
    };

    const VIEW_ACTION_CONSTRAINT: SpecFeatures = SpecFeatures {
        view: true,
        action_constraint: true,
        ..NONE
    };

    const ALL_FEATURES: SpecFeatures = SpecFeatures {
        symmetry: true,
        view: true,
        constraint: true,
        action_constraint: true,
    };

    const SEARCH_MODES: [CheckMode; 4] = [
        CheckMode::Bfs,
        CheckMode::Continue,
        CheckMode::Dfid,
        CheckMode::Simulate,
    ];

    const SUCC_REACHED: TraceFailure = TraceFailure::Invariant(InvariantSite::Successor(Reached));

    fn ctx(
        mode: CheckMode,
        storage: StorageMode,
        engine_states: StateSource,
        features: SpecFeatures,
        failure: TraceFailure,
        display: TraceDisplayPolicy,
    ) -> RecoveryContext {
        RecoveryContext {
            mode,
            storage,
            engine_states,
            features,
            failure,
            display,
        }
    }

    fn plan_for(
        mode: CheckMode,
        features: SpecFeatures,
        failure: TraceFailure,
        display: TraceDisplayPolicy,
    ) -> RecoveryPlan {
        plan_trace_recovery(&ctx(
            mode,
            StorageMode::Exact,
            StateSource::HeldState,
            features,
            failure,
            display,
        ))
    }

    fn pass(
        prefix: StepEvidence,
        last_state: StepEvidence,
        final_step: StepEvidence,
    ) -> PassEvidence {
        PassEvidence {
            prefix,
            last_state,
            final_step,
        }
    }

    /// `ev` in each phase `plan` takes, nothing in the others
    fn pass_of(plan: &RecoveryPlan, ev: StepEvidence) -> PassEvidence {
        let at = |phase| {
            if plan.evidence_required(phase) {
                ev
            } else {
                NotRequired
            }
        };
        pass(at(Prefix), at(Last), at(Final))
    }

    /// A one-pass observation on `path` with effects replayed
    fn seen(path: PathEvidence, first: PassEvidence) -> RecoveryObservation {
        RecoveryObservation {
            path,
            effects: EffectEvidence::ReplayedAsTlc,
            first,
            second: PassEvidence::NOT_REQUIRED,
        }
    }

    /// What an engine gives for `plan` where TLC recovers everything cleanly
    fn clean_for(plan: &RecoveryPlan) -> RecoveryObservation {
        let second = match plan.passes() {
            RecoveryPasses::Once => PassEvidence::NOT_REQUIRED,
            RecoveryPasses::Twice(_) => pass_of(plan, Clean),
        };
        // a liveness recovery's effects have no fixed order, so only an effect-free one settles
        let effects = match plan.requirements().shape() {
            TraceShape::Behavior => EffectEvidence::NoEffects,
            TraceShape::InitialCheck | TraceShape::Expanded(_) | TraceShape::Successor(_) => {
                EffectEvidence::ReplayedAsTlc
            }
        };
        RecoveryObservation {
            second,
            effects,
            ..seen(PathEvidence::SearchStates, pass_of(plan, Clean))
        }
    }

    fn failed(phase: RecoveryPhase, kind: RecoveryFailureKind) -> TraceRecoveryOutcome {
        TraceRecoveryOutcome::FailedLikeTlc(RecoveryFailure { phase, kind })
    }

    fn shown(display: TraceDisplayPolicy, passes: RecoveryPasses) -> TraceEmission {
        match display {
            TraceDisplayPolicy::Full => TraceEmission::Print {
                extent: TraceExtent::Full,
                passes,
            },
            TraceDisplayPolicy::Truncated => TraceEmission::Print {
                extent: TraceExtent::UpToLimit,
                passes,
            },
            TraceDisplayPolicy::Omitted => TraceEmission::Suppressed,
        }
    }

    #[test]
    fn a_lowered_check_needs_its_callback() {
        assert_eq!(
            TraceSlots::from_model(true, true, true),
            Ok(TraceSlots::WithPruned)
        );
        assert!(TraceSlots::from_model(true, true, false).is_err());
        assert_eq!(
            TraceSlots::from_model(false, false, false),
            Ok(TraceSlots::Kept)
        );
    }

    #[test]
    fn trace_failure_all_lists_every_value_once() {
        // an exhaustive count per variant, so a new variant or site cannot be left out of ALL
        fn values(f: TraceFailure) -> usize {
            match f {
                TraceFailure::Deadlock(_) | TraceFailure::ActionProperty(_) => 2,
                TraceFailure::Invariant(_) => 3,
                TraceFailure::InitialProperty | TraceFailure::Liveness => 1,
                TraceFailure::EvalError(_) => 11,
            }
        }
        let mut seen: Vec<TraceFailure> = Vec::new();
        for f in TraceFailure::ALL {
            assert!(!seen.contains(&f), "{f:?} listed twice");
            seen.push(f);
            let same = TraceFailure::ALL
                .iter()
                .filter(|g| core::mem::discriminant(*g) == core::mem::discriminant(&f))
                .count();
            assert_eq!(same, values(f), "{f:?}");
        }
        assert_eq!(seen.len(), 20);
    }

    #[test]
    fn requirements_follow_tlc_per_mode_and_failure() {
        use DeadlockAfterError::{NotReported, Reported};
        use FinalActionRebuild::{NotNeeded, RebuildFromParent};
        use RecoveryPasses::Once;
        let twice = RecoveryPasses::Twice;
        use SearchContinuation::{Continuing, Ending};
        use StateSource::{HeldState as Held, RecoveredFromFingerprint as Fp};
        use TraceFailure as F;
        let inv = |from| F::Invariant(InvariantSite::Successor(from));
        let err = F::EvalError;
        #[rustfmt::skip]
        let cases: &[(CheckMode, TraceFailure, StateSource, bool, FinalActionRebuild, SearchContinuation, RecoveryPasses)] = &[
            // breadth first: every reached state by fingerprint, a failing successor rebuilt
            (CheckMode::Bfs, inv(Reached), Fp, true, RebuildFromParent, Ending, Once),
            (CheckMode::Bfs, inv(Initial), Held, false, RebuildFromParent, Ending, Once),
            (CheckMode::Bfs, F::Deadlock(Reached), Fp, true, NotNeeded, Ending, Once),
            (CheckMode::Bfs, F::Deadlock(Initial), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Bfs, F::ActionProperty(Reached), Fp, true, RebuildFromParent, Ending, Once),
            (CheckMode::Bfs, err(EvalErrorSite::Expansion(Reached, NotReported)), Fp, true, NotNeeded, Ending, Once),
            // the deadlock check after an error prints nothing once the error latched
            (CheckMode::Bfs, err(EvalErrorSite::Expansion(Reached, Reported)), Fp, true, NotNeeded, Ending, Once),
            (CheckMode::Bfs, err(EvalErrorSite::Expansion(Initial, Reported)), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Bfs, err(EvalErrorSite::SuccessorUnassigned(Reached)), Fp, true, RebuildFromParent, Ending, Once),
            // a constraint's error is traced to the successor (`Worker.addElement`)
            (CheckMode::Bfs, err(EvalErrorSite::SuccessorConstraint(Reached)), Fp, true, RebuildFromParent, Ending, Once),
            (CheckMode::Bfs, err(EvalErrorSite::SuccessorConstraint(Initial)), Held, false, RebuildFromParent, Ending, Once),
            (CheckMode::Bfs, err(EvalErrorSite::SuccessorCheck(Reached)), Fp, true, RebuildFromParent, Ending, Once),
            (CheckMode::Bfs, err(EvalErrorSite::InitialState), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Bfs, F::Invariant(InvariantSite::InitialState), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Bfs, F::InitialProperty, Held, false, NotNeeded, Ending, Once),
            (CheckMode::Bfs, F::Liveness, Fp, false, NotNeeded, Ending, Once),
            // -continue goes on past a false invariant or [][A]_v conjunct only
            (CheckMode::Continue, inv(Reached), Fp, true, RebuildFromParent, Continuing, Once),
            (CheckMode::Continue, F::Invariant(InvariantSite::InitialState), Held, false, NotNeeded, Continuing, Once),
            (CheckMode::Continue, F::InitialProperty, Held, false, NotNeeded, Ending, Once),
            (CheckMode::Continue, F::ActionProperty(Reached), Fp, true, RebuildFromParent, Continuing, Once),
            (CheckMode::Continue, F::Deadlock(Reached), Fp, true, NotNeeded, Ending, Once),
            // and traces an invariant's or [][A]_v conjunct's error, an unassigned variable and
            // an expansion error before any successor twice, since no error latches
            (CheckMode::Continue, err(EvalErrorSite::SuccessorCheck(Reached)), Fp, true, RebuildFromParent, Ending, twice(SecondTrace::RaisedAgain)),
            (CheckMode::Continue, err(EvalErrorSite::SuccessorCheck(Initial)), Held, false, RebuildFromParent, Ending, twice(SecondTrace::RaisedAgain)),
            (CheckMode::Continue, err(EvalErrorSite::SuccessorUnassigned(Reached)), Fp, true, RebuildFromParent, Ending, twice(SecondTrace::UnassignedAgain)),
            (CheckMode::Continue, err(EvalErrorSite::SuccessorUnassigned(Initial)), Held, false, RebuildFromParent, Ending, twice(SecondTrace::UnassignedAgain)),
            (CheckMode::Continue, err(EvalErrorSite::Expansion(Reached, Reported)), Fp, true, NotNeeded, Ending, twice(SecondTrace::Deadlock)),
            (CheckMode::Continue, err(EvalErrorSite::Expansion(Initial, Reported)), Held, false, NotNeeded, Ending, twice(SecondTrace::Deadlock)),
            (CheckMode::Continue, err(EvalErrorSite::Expansion(Reached, NotReported)), Fp, true, NotNeeded, Ending, Once),
            (CheckMode::Continue, err(EvalErrorSite::SuccessorConstraint(Reached)), Fp, true, RebuildFromParent, Ending, Once),
            (CheckMode::Continue, F::Liveness, Fp, false, NotNeeded, Ending, Once),
            // depth first and simulation print the states they hold
            (CheckMode::Dfid, inv(Reached), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Dfid, F::Deadlock(Reached), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Dfid, F::Liveness, Fp, false, NotNeeded, Ending, Once),
            (CheckMode::Simulate, F::ActionProperty(Reached), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Simulate, err(EvalErrorSite::SuccessorConstraint(Reached)), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Dfid, err(EvalErrorSite::Expansion(Reached, Reported)), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Simulate, F::Liveness, Fp, false, NotNeeded, Ending, Once),
            (CheckMode::Generate, inv(Reached), Held, false, NotNeeded, Ending, Once),
            (CheckMode::Conform, inv(Reached), Held, false, NotNeeded, Ending, Once),
        ];
        for &(mode, failure, states, last, rebuild, cont, passes) in cases {
            let r = recovery_requirements(mode, failure, NONE);
            assert_eq!(
                (
                    r.tlc_states(),
                    r.takes(Last),
                    r.final_action(),
                    r.continuation(),
                    r.passes(),
                    r.pruned_twins()
                ),
                (states, last, rebuild, cont, passes, PrunedTwinRisk::Absent),
                "{mode:?} {failure:?}"
            );
            assert_eq!(r.shape(), failure.shape());
            assert!(
                !r.takes(RecoveryPhase::EnginePathRebuild) && !r.takes(RecoveryPhase::Formatting)
            );
            // the spec's features change only whether a pruned twin can match
            for features in SpecFeatures::ALL {
                let f = recovery_requirements(mode, failure, features);
                assert_eq!(
                    (
                        f.shape(),
                        f.tlc_states(),
                        f.takes(Last),
                        f.final_action(),
                        f.continuation(),
                        f.passes()
                    ),
                    (
                        r.shape(),
                        r.tlc_states(),
                        r.takes(Last),
                        r.final_action(),
                        r.continuation(),
                        r.passes()
                    ),
                    "{mode:?} {failure:?} {features:?}"
                );
            }
        }
    }

    #[test]
    fn requirements_ignore_display_storage_and_engine_source() {
        for mode in CheckMode::ALL {
            for failure in TraceFailure::ALL {
                for features in SpecFeatures::ALL {
                    let want = recovery_requirements(mode, failure, features);
                    let base = plan_for(mode, features, failure, TraceDisplayPolicy::Full);
                    for storage in StorageMode::ALL {
                        for engine in StateSource::ALL {
                            for display in TraceDisplayPolicy::ALL {
                                let c = ctx(mode, storage, engine, features, failure, display);
                                let plan = plan_trace_recovery(&c);
                                assert_eq!(plan.requirements(), want);
                                assert_eq!(plan.continuation(), c.continuation());
                                for phase in RecoveryPhase::TLC {
                                    // what TLC's phases need never weakens with the display
                                    assert_eq!(
                                        plan.evidence_required(phase),
                                        base.evidence_required(phase)
                                    );
                                    assert_eq!(plan.effects(phase), base.effects(phase));
                                    for kind in RecoveryFailureKind::ALL {
                                        assert_eq!(
                                            plan.admits(phase, kind),
                                            base.admits(phase, kind)
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn pruned_twin_risk_needs_aliasing_pruning_and_fingerprint_recovery() {
        for features in SpecFeatures::ALL {
            for mode in CheckMode::ALL {
                let r = recovery_requirements(mode, SUCC_REACHED, features);
                let want = features.fingerprints_alias()
                    && features.prunes()
                    && matches!(mode, CheckMode::Bfs | CheckMode::Continue);
                assert_eq!(
                    r.pruned_twins() == PrunedTwinRisk::Present,
                    want,
                    "{mode:?} {features:?}"
                );
            }
        }
        // an initial last state is held, so nothing matches by fingerprint
        let held = TraceFailure::Invariant(InvariantSite::Successor(Initial));
        assert_eq!(
            recovery_requirements(CheckMode::Bfs, held, SYM_CONSTRAINT).pruned_twins(),
            PrunedTwinRisk::Absent
        );
    }

    #[test]
    fn effects_separate_tlc_recovery_from_diagnostics() {
        for storage in StorageMode::ALL {
            for display in TraceDisplayPolicy::ALL {
                let held = plan_trace_recovery(&ctx(
                    CheckMode::Bfs,
                    storage,
                    StateSource::HeldState,
                    NONE,
                    SUCC_REACHED,
                    display,
                ));
                for phase in RecoveryPhase::TLC {
                    assert_eq!(
                        held.effects(phase),
                        Some(RecoveryVisibility::TlcVisibleEffects)
                    );
                }
                assert_eq!(held.effects(RecoveryPhase::EnginePathRebuild), None);
                assert_eq!(
                    held.effects(RecoveryPhase::Formatting),
                    Some(RecoveryVisibility::DiagnosticOnly)
                );

                let rebuilt = plan_trace_recovery(&ctx(
                    CheckMode::Bfs,
                    storage,
                    StateSource::RecoveredFromFingerprint,
                    NONE,
                    SUCC_REACHED,
                    display,
                ));
                assert_eq!(
                    rebuilt.effects(RecoveryPhase::EnginePathRebuild),
                    Some(RecoveryVisibility::DiagnosticOnly)
                );
            }
        }
        // a depth-first engine that rebuilds its path from fingerprints still runs no TLC effects
        let dfid = plan_trace_recovery(&ctx(
            CheckMode::Dfid,
            StorageMode::Compact,
            StateSource::RecoveredFromFingerprint,
            NONE,
            SUCC_REACHED,
            TraceDisplayPolicy::Full,
        ));
        for phase in RecoveryPhase::TLC {
            assert_eq!(dfid.effects(phase), None);
        }
        assert!(!dfid.tlc_evaluates());
        assert_eq!(
            dfid.effects(RecoveryPhase::EnginePathRebuild),
            Some(RecoveryVisibility::DiagnosticOnly)
        );
        for phase in RecoveryPhase::ALL {
            assert!(!dfid.evidence_required(phase));
        }
        for f in [
            DiagnosticFormatOutcome::Formatted,
            DiagnosticFormatOutcome::Unprintable,
        ] {
            assert_eq!(f.visibility(), RecoveryVisibility::DiagnosticOnly);
        }
    }

    #[test]
    fn clean_evidence_succeeds_in_every_mode_storage_and_display() {
        for mode in CheckMode::ALL {
            for failure in TraceFailure::ALL {
                for features in SpecFeatures::ALL {
                    for storage in StorageMode::ALL {
                        for engine in StateSource::ALL {
                            for display in TraceDisplayPolicy::ALL {
                                let plan = plan_trace_recovery(&ctx(
                                    mode, storage, engine, features, failure, display,
                                ));
                                let d = decide_recovery(&plan, clean_for(&plan));
                                assert_eq!(d.outcome(), Succeeded, "{mode:?} {failure:?}");
                                assert_eq!(d.path(), PathEvidence::SearchStates);
                                assert_eq!(trace_emission(&d), shown(display, plan.passes()));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn no_trace_never_skips_recovery_evidence() {
        // an engine that skips its trace search under --no-trace has no evidence, and a
        // breadth-first failure past Init must stop, whatever the storage and display
        for storage in StorageMode::ALL {
            for display in TraceDisplayPolicy::ALL {
                for mode in [CheckMode::Bfs, CheckMode::Continue] {
                    for failure in TraceFailure::ALL {
                        let plan = plan_trace_recovery(&ctx(
                            mode,
                            storage,
                            StateSource::RecoveredFromFingerprint,
                            NONE,
                            failure,
                            display,
                        ));
                        if !plan.tlc_evaluates() {
                            continue;
                        }
                        let skipped = seen(PathEvidence::NotGathered, pass_of(&plan, NotGathered));
                        let d = decide_recovery(&plan, skipped);
                        let phase = RecoveryPhase::TLC
                            .into_iter()
                            .find(|&p| plan.evidence_required(p))
                            .unwrap();
                        assert_eq!(
                            d.outcome(),
                            Unresolved(Why::EvidenceNotGathered(phase)),
                            "{mode:?} {failure:?}"
                        );
                        assert_eq!(
                            trace_emission(&d),
                            TraceEmission::StopUnresolved(Why::EvidenceNotGathered(phase))
                        );
                    }
                }
            }
        }
        // where TLC holds the states, --no-trace needs no evidence and prints nothing
        let skipped = seen(PathEvidence::NotGathered, PassEvidence::NOT_REQUIRED);
        let held = plan_for(
            CheckMode::Dfid,
            NONE,
            TraceFailure::Deadlock(Reached),
            TraceDisplayPolicy::Omitted,
        );
        let d = decide_recovery(&held, skipped);
        assert_eq!(d.outcome(), Succeeded);
        assert_eq!(trace_emission(&d), TraceEmission::Suppressed);
        // the same run with a trace to show needs the path it skipped
        let full = plan_for(
            CheckMode::Dfid,
            NONE,
            TraceFailure::Deadlock(Reached),
            TraceDisplayPolicy::Full,
        );
        assert_eq!(
            trace_emission(&decide_recovery(&full, skipped)),
            TraceEmission::StopUnresolved(Why::EvidenceNotGathered(
                RecoveryPhase::EnginePathRebuild
            ))
        );
    }

    #[test]
    fn trace_limit_never_skips_recovery_evidence() {
        for storage in StorageMode::ALL {
            let plan = plan_trace_recovery(&ctx(
                CheckMode::Bfs,
                storage,
                StateSource::RecoveredFromFingerprint,
                NONE,
                SUCC_REACHED,
                TraceDisplayPolicy::Truncated,
            ));
            let over = seen(PathEvidence::OverTraceLimit, pass_of(&plan, NotGathered));
            let d = decide_recovery(&plan, over);
            assert_eq!(d.outcome(), Unresolved(Why::OverTraceLimit));
            assert_eq!(
                trace_emission(&d),
                TraceEmission::StopUnresolved(Why::OverTraceLimit)
            );
            // evidence gathered apart from a display cut at the limit: the verdict stands with a notice
            let d = decide_recovery(
                &plan,
                seen(PathEvidence::OverTraceLimit, pass_of(&plan, Clean)),
            );
            assert_eq!(d.outcome(), Succeeded);
            assert_eq!(trace_emission(&d), TraceEmission::LimitNotice);
            // a TLC failure found that way stands too, and TLC still skips its postconditions
            let d = decide_recovery(
                &plan,
                seen(
                    PathEvidence::OverTraceLimit,
                    pass(Clean, Clean, FailsLikeTlc(K::TooManyNextStates)),
                ),
            );
            assert_eq!(d.outcome(), failed(Final, K::TooManyNextStates));
            assert!(d.outcome().skips_postconditions());
            assert_eq!(trace_emission(&d), TraceEmission::LimitNotice);
            // evidence with no path behind it contradicts the plan
            let d = decide_recovery(
                &plan,
                seen(PathEvidence::NotGathered, pass_of(&plan, Clean)),
            );
            assert_eq!(d.outcome(), Unresolved(Why::PlanDisagreement(Prefix)));
        }
        // a held-state mode settles without its path, so a display past the limit only notes it
        let over = seen(PathEvidence::OverTraceLimit, PassEvidence::NOT_REQUIRED);
        let held = plan_for(
            CheckMode::Simulate,
            NONE,
            SUCC_REACHED,
            TraceDisplayPolicy::Truncated,
        );
        let d = decide_recovery(&held, over);
        assert_eq!(d.outcome(), Succeeded);
        assert_eq!(trace_emission(&d), TraceEmission::LimitNotice);
        // with no limit, a path over one contradicts the display
        let full = plan_for(
            CheckMode::Simulate,
            NONE,
            SUCC_REACHED,
            TraceDisplayPolicy::Full,
        );
        assert_eq!(
            trace_emission(&decide_recovery(&full, over)),
            TraceEmission::StopUnresolved(Why::PlanDisagreement(RecoveryPhase::EnginePathRebuild))
        );
    }

    #[test]
    fn pruned_symmetry_twin_across_continue_no_trace_and_trace_limit() {
        let twin = pass(FailsLikeTlc(K::PrunedSymmetryTwin), Clean, Clean);
        for storage in StorageMode::ALL {
            for display in TraceDisplayPolicy::ALL {
                for engine in StateSource::ALL {
                    // ending search: TLC prints the twin and goes on, which an engine holding
                    // TLC's recovered states reproduces
                    let bfs = plan_trace_recovery(&ctx(
                        CheckMode::Bfs,
                        storage,
                        engine,
                        SYM_CONSTRAINT,
                        SUCC_REACHED,
                        display,
                    ));
                    assert_eq!(bfs.requirements().pruned_twins(), PrunedTwinRisk::Present);
                    let d = decide_recovery(&bfs, seen(PathEvidence::TlcRecoveredStates, twin));
                    assert_eq!(d.outcome(), failed(Prefix, K::PrunedSymmetryTwin));
                    // TLC raises nothing there, so its postconditions run
                    assert!(!d.outcome().skips_postconditions());
                    assert_eq!(trace_emission(&d), shown(display, RecoveryPasses::Once));
                    // the twin on the last state too
                    let d = decide_recovery(
                        &bfs,
                        seen(
                            PathEvidence::TlcRecoveredStates,
                            pass(Clean, FailsLikeTlc(K::PrunedSymmetryTwin), Clean),
                        ),
                    );
                    assert_eq!(d.outcome(), failed(Last, K::PrunedSymmetryTwin));
                    // an engine holding only the search's states cannot print TLC's
                    let d = decide_recovery(&bfs, seen(PathEvidence::SearchStates, twin));
                    assert_eq!(d.outcome(), Unresolved(Why::NotTlcStates));
                    assert_eq!(
                        trace_emission(&d),
                        TraceEmission::StopUnresolved(Why::NotTlcStates)
                    );

                    // -continue: TLC meets it in the middle of the search
                    let cont = plan_trace_recovery(&ctx(
                        CheckMode::Continue,
                        storage,
                        engine,
                        SYM_CONSTRAINT,
                        SUCC_REACHED,
                        display,
                    ));
                    let d = decide_recovery(&cont, seen(PathEvidence::TlcRecoveredStates, twin));
                    assert_eq!(
                        d.outcome(),
                        Unresolved(Why::FailsWhileContinuing(K::PrunedSymmetryTwin))
                    );
                    assert_eq!(
                        trace_emission(&d),
                        TraceEmission::StopUnresolved(Why::FailsWhileContinuing(
                            K::PrunedSymmetryTwin
                        ))
                    );

                    // an engine that cannot tell stops in either mode, whatever the display
                    let unsure = seen(
                        PathEvidence::SearchStates,
                        pass(Undetermined(Uncertainty::PrunedTwin), Clean, Clean),
                    );
                    for plan in [bfs, cont] {
                        assert_eq!(
                            decide_recovery_outcome(&plan, unsure),
                            Unresolved(Why::Uncertain(Prefix, Uncertainty::PrunedTwin))
                        );
                    }
                }
            }
        }
        // no CONSTRAINT prunes, so no twin can exist and claiming one contradicts the plan
        let unpruned = SpecFeatures {
            symmetry: true,
            ..NONE
        };
        let plan = plan_for(
            CheckMode::Bfs,
            unpruned,
            SUCC_REACHED,
            TraceDisplayPolicy::Full,
        );
        assert_eq!(
            decide_recovery_outcome(&plan, seen(PathEvidence::TlcRecoveredStates, twin)),
            Unresolved(Why::PlanDisagreement(Prefix))
        );
        let unsure = seen(
            PathEvidence::SearchStates,
            pass(Undetermined(Uncertainty::PrunedTwin), Clean, Clean),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, unsure),
            Unresolved(Why::PlanDisagreement(Prefix))
        );
        // the final step matches by equality, so a twin there contradicts the plan too
        let plan = plan_for(
            CheckMode::Bfs,
            SYM_CONSTRAINT,
            SUCC_REACHED,
            TraceDisplayPolicy::Full,
        );
        let late = seen(
            PathEvidence::TlcRecoveredStates,
            pass(Clean, Clean, FailsLikeTlc(K::PrunedSymmetryTwin)),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, late),
            Unresolved(Why::PlanDisagreement(Final))
        );
    }

    #[test]
    fn view_and_action_constraint_admit_a_pruned_view_match() {
        let deadlock = TraceFailure::Deadlock(Reached);
        let plan = plan_for(
            CheckMode::Bfs,
            VIEW_ACTION_CONSTRAINT,
            deadlock,
            TraceDisplayPolicy::Full,
        );
        assert_eq!(plan.requirements().pruned_twins(), PrunedTwinRisk::Present);
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(FailsLikeTlc(K::PrunedByConstraint), Clean, NotRequired),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            failed(Prefix, K::PrunedByConstraint)
        );
        // a symmetry twin needs SYMMETRY, which this cfg lacks
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(FailsLikeTlc(K::PrunedSymmetryTwin), Clean, NotRequired),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::PlanDisagreement(Prefix))
        );
        // and a pruned view match needs VIEW
        let plan = plan_for(
            CheckMode::Bfs,
            SYM_CONSTRAINT,
            deadlock,
            TraceDisplayPolicy::Full,
        );
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(FailsLikeTlc(K::PrunedByConstraint), Clean, NotRequired),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::PlanDisagreement(Prefix))
        );
    }

    #[test]
    fn failures_that_end_tlc_printing_decide_over_later_evidence() {
        let plan = plan_for(
            CheckMode::Bfs,
            SYM_CONSTRAINT,
            SUCC_REACHED,
            TraceDisplayPolicy::Full,
        );
        // TLC rebuilds the final step from the state the search held, so after printing a
        // twin for the last state it can still miss the failing successor and exit 1
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(
                Clean,
                FailsLikeTlc(K::PrunedSymmetryTwin),
                FailsLikeTlc(K::NoMatchingTransition),
            ),
        );
        let out = decide_recovery_outcome(&plan, o);
        assert_eq!(out, failed(Final, K::NoMatchingTransition));
        assert!(out.exits_run() && out.skips_postconditions());
        // a miss on Init's state ends the trace with EC 1000 and the verdict stands
        let o = seen(
            PathEvidence::SearchStates,
            pass(
                FailsLikeTlc(K::NoMatchingInitialState),
                NotGathered,
                NotGathered,
            ),
        );
        let out = decide_recovery_outcome(&plan, o);
        assert_eq!(out, failed(Prefix, K::NoMatchingInitialState));
        assert!(out.settled() && !out.exits_run() && out.skips_postconditions());
        // TLC exits in the earlier phase and never reaches the later ones
        for later in [
            NotGathered,
            Undetermined(Uncertainty::MaxSetSize),
            FailsLikeTlc(EVAL_FAULT),
        ] {
            let o = seen(
                PathEvidence::SearchStates,
                pass(FailsLikeTlc(K::NoMatchingTransition), later, later),
            );
            assert_eq!(
                decide_recovery_outcome(&plan, o),
                failed(Prefix, K::NoMatchingTransition)
            );
            let o = seen(
                PathEvidence::SearchStates,
                pass(Clean, FailsLikeTlc(K::NoMatchingTransition), later),
            );
            assert_eq!(
                decide_recovery_outcome(&plan, o),
                failed(Last, K::NoMatchingTransition)
            );
        }
        // TLC goes on past a twin, so the later phases still need evidence and an ending failure there decides
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(
                FailsLikeTlc(K::PrunedSymmetryTwin),
                Clean,
                FailsLikeTlc(K::TooManyNextStates),
            ),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            failed(Final, K::TooManyNextStates)
        );
        // the twin printed before it still needs TLC's states
        let o = seen(
            PathEvidence::SearchStates,
            pass(
                FailsLikeTlc(K::PrunedSymmetryTwin),
                Clean,
                FailsLikeTlc(K::TooManyNextStates),
            ),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::NotTlcStates)
        );
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(FailsLikeTlc(K::PrunedSymmetryTwin), Clean, NotGathered),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::EvidenceNotGathered(Final))
        );
        let o = seen(
            PathEvidence::TlcRecoveredStates,
            pass(
                FailsLikeTlc(K::PrunedSymmetryTwin),
                Clean,
                FailsLikeTlc(K::ActionSplitAmbiguous),
            ),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            failed(Prefix, K::PrunedSymmetryTwin)
        );
        // an earlier phase TLC cannot be shown to pass leaves the later ones moot
        let o = seen(
            PathEvidence::SearchStates,
            pass(
                Undetermined(Uncertainty::RaisedClass),
                Clean,
                FailsLikeTlc(EVAL_FAULT),
            ),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::Uncertain(Prefix, Uncertainty::RaisedClass))
        );
    }

    #[test]
    fn sibling_failures_take_their_own_phases() {
        let full = TraceDisplayPolicy::Full;
        let at = PathEvidence::SearchStates;
        // deadlock: every state by fingerprint, no final rebuild
        let plan = plan_for(CheckMode::Bfs, NONE, TraceFailure::Deadlock(Reached), full);
        let o = seen(
            at,
            pass(Clean, FailsLikeTlc(K::NoMatchingTransition), NotRequired),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            failed(Last, K::NoMatchingTransition)
        );
        let o = seen(at, pass(Clean, Clean, Clean));
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::PlanDisagreement(Final))
        );
        // deadlock on an initial state: TLC holds it and recovers nothing
        let plan = plan_for(CheckMode::Bfs, NONE, TraceFailure::Deadlock(Initial), full);
        assert_eq!(
            decide_recovery_outcome(&plan, seen(at, PassEvidence::NOT_REQUIRED)),
            Succeeded
        );
        let o = seen(
            at,
            pass(
                FailsLikeTlc(K::NoMatchingTransition),
                NotRequired,
                NotRequired,
            ),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::PlanDisagreement(Prefix))
        );
        // a constraint's error on a successor ends the trace in that successor, rebuilt from its parent
        let plan = plan_for(
            CheckMode::Bfs,
            NONE,
            TraceFailure::EvalError(EvalErrorSite::SuccessorConstraint(Reached)),
            full,
        );
        let o = seen(at, pass(Clean, Clean, NotRequired));
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::PlanDisagreement(Final))
        );
        let o = seen(at, pass(Clean, Clean, FailsLikeTlc(EVAL_FAULT)));
        assert_eq!(decide_recovery_outcome(&plan, o), failed(Final, EVAL_FAULT));
        // a successor of an initial state: only the final step is rebuilt, and TLC never
        // checks whether it found it, so only the printer fault is modeled
        let plan = plan_for(
            CheckMode::Bfs,
            NONE,
            TraceFailure::Invariant(InvariantSite::Successor(Initial)),
            full,
        );
        let o = seen(
            at,
            pass(
                NotRequired,
                NotRequired,
                FailsLikeTlc(K::NoMatchingTransition),
            ),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            failed(Final, K::NullSuccessor)
        );
        let o = seen(at, pass(NotRequired, NotRequired, FailsLikeTlc(EVAL_FAULT)));
        assert_eq!(decide_recovery_outcome(&plan, o), failed(Final, EVAL_FAULT));
        assert_eq!(plan.exhausted_actions(Final), K::NullSuccessor);
        let d = decide_recovery(
            &plan,
            seen(
                at,
                pass(
                    NotRequired,
                    NotRequired,
                    FailsLikeTlc(plan.exhausted_actions(Final)),
                ),
            ),
        );
        assert_eq!(d.outcome(), failed(Final, K::NullSuccessor));
        assert!(d.outcome().skips_postconditions());
        assert_eq!(
            d.counterexample(false, WorkerObservers::Present),
            Some(CounterexampleRecovery::KeptSuccessor)
        );
        assert_eq!(d.counterexample(false, WorkerObservers::None), None);
        // from a reached state the miss exits as TLC's does
        let plan = plan_for(CheckMode::Bfs, NONE, SUCC_REACHED, full);
        assert_eq!(plan.exhausted_actions(Final), K::NoMatchingTransition);
        let o = seen(
            at,
            pass(Clean, Clean, FailsLikeTlc(K::NoMatchingTransition)),
        );
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            failed(Final, K::NoMatchingTransition)
        );
        // a false [][A]_v conjunct under -continue fails while TLC searches on
        let plan = plan_for(
            CheckMode::Continue,
            NONE,
            TraceFailure::ActionProperty(Reached),
            full,
        );
        let o = seen(at, pass(Clean, Clean, FailsLikeTlc(EVAL_FAULT)));
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::FailsWhileContinuing(EVAL_FAULT))
        );
        // a false initial predicate ends a -continue search, unlike a false invariant there
        assert_eq!(
            plan_for(
                CheckMode::Continue,
                NONE,
                TraceFailure::InitialProperty,
                full
            )
            .continuation(),
            SearchContinuation::Ending
        );
        assert_eq!(
            plan_for(
                CheckMode::Continue,
                NONE,
                TraceFailure::Invariant(InvariantSite::InitialState),
                full
            )
            .continuation(),
            SearchContinuation::Continuing
        );
        // a constraint's error ends a -continue search, so its trace fails as an ending one
        let plan = plan_for(
            CheckMode::Continue,
            NONE,
            TraceFailure::EvalError(EvalErrorSite::SuccessorConstraint(Reached)),
            full,
        );
        assert_eq!(plan.continuation(), SearchContinuation::Ending);
        let o = seen(at, pass(Clean, Clean, FailsLikeTlc(EVAL_FAULT)));
        assert_eq!(decide_recovery_outcome(&plan, o), failed(Final, EVAL_FAULT));
        // a liveness trace is recovered by fingerprint even where the search holds states, and
        // a failure there is not modeled
        for mode in SEARCH_MODES {
            let plan = plan_for(
                mode,
                NONE,
                TraceFailure::Liveness,
                TraceDisplayPolicy::Omitted,
            );
            let o = seen(
                at,
                pass(
                    Undetermined(Uncertainty::MaxSetSize),
                    NotRequired,
                    NotRequired,
                ),
            );
            assert_eq!(
                decide_recovery_outcome(&plan, o),
                Unresolved(Why::Uncertain(Prefix, Uncertainty::MaxSetSize)),
                "{mode:?}"
            );
            let o = seen(
                at,
                pass(
                    FailsLikeTlc(K::NoMatchingTransition),
                    NotRequired,
                    NotRequired,
                ),
            );
            assert_eq!(
                decide_recovery_outcome(&plan, o),
                Unresolved(Why::UnmodeledFailure(RecoveryFailure {
                    phase: Prefix,
                    kind: K::NoMatchingTransition
                })),
                "{mode:?}"
            );
        }
        // a failure on an initial state is printed as held in every mode
        for mode in SEARCH_MODES {
            for failure in [
                TraceFailure::Invariant(InvariantSite::InitialState),
                TraceFailure::InitialProperty,
                TraceFailure::EvalError(EvalErrorSite::InitialState),
            ] {
                let plan = plan_for(mode, SYM_CONSTRAINT, failure, full);
                assert!(!plan.tlc_evaluates());
                assert_eq!(
                    decide_recovery_outcome(&plan, seen(at, PassEvidence::NOT_REQUIRED)),
                    Succeeded,
                    "{mode:?} {failure:?}"
                );
            }
        }
    }

    #[test]
    fn a_printer_exception_preempts_successor_error_replay() {
        for display in TraceDisplayPolicy::ALL {
            let plan = plan_for(
                CheckMode::Bfs,
                NONE,
                TraceFailure::EvalError(EvalErrorSite::SuccessorCheck(Initial)),
                display,
            );
            for kind in [K::TooManyNextStates, EVAL_FAULT, K::NullSuccessor] {
                let evidence = seen(
                    PathEvidence::SearchStates,
                    pass(NotRequired, NotRequired, FailsLikeTlc(kind)),
                );
                assert_eq!(
                    decide_recovery_outcome(&plan, evidence),
                    Unresolved(Why::UnmodeledFailure(RecoveryFailure {
                        phase: Final,
                        kind
                    }))
                );
            }
        }
    }

    #[test]
    fn diagnostic_expansion_observes_the_deadlock_walk() {
        let plan = plan_for(
            CheckMode::Bfs,
            NONE,
            TraceFailure::EvalError(EvalErrorSite::Expansion(
                Initial,
                DeadlockAfterError::Reported,
            )),
            TraceDisplayPolicy::Full,
        );
        let decision = decide_recovery(&plan, clean_for(&plan));
        assert_eq!(
            decision.counterexample(false, WorkerObservers::None),
            Some(CounterexampleRecovery::HeldParent)
        );
    }

    #[test]
    fn continue_traces_unlatched_errors_twice() {
        let sites = ExpandedState::ALL.into_iter().flat_map(|from| {
            [
                (
                    EvalErrorSite::SuccessorCheck(from),
                    SecondTrace::RaisedAgain,
                ),
                (
                    EvalErrorSite::SuccessorUnassigned(from),
                    SecondTrace::UnassignedAgain,
                ),
                (
                    EvalErrorSite::Expansion(from, DeadlockAfterError::Reported),
                    SecondTrace::Deadlock,
                ),
            ]
        });
        for (site, second) in sites {
            let failure = TraceFailure::EvalError(site);
            let plan = plan_for(CheckMode::Continue, NONE, failure, TraceDisplayPolicy::Full);
            assert_eq!(plan.passes(), RecoveryPasses::Twice(second));
            assert_eq!(plan.continuation(), SearchContinuation::Ending);
            // an initial parent or expanded state is held, so only a rebuilt step remains
            if !plan.tlc_evaluates() {
                let held = seen(PathEvidence::SearchStates, PassEvidence::NOT_REQUIRED);
                let d = decide_recovery(&plan, held);
                assert_eq!(d.outcome(), Succeeded, "{site:?}");
                assert_eq!(
                    trace_emission(&d),
                    TraceEmission::Print {
                        extent: TraceExtent::Full,
                        passes: RecoveryPasses::Twice(second)
                    }
                );
                continue;
            }
            let first = pass_of(&plan, Clean);
            let phase = RecoveryPhase::TLC
                .into_iter()
                .find(|&p| plan.evidence_required(p))
                .unwrap();
            // both passes clean: TLC prints the trace twice
            let both = RecoveryObservation {
                second: first,
                ..seen(PathEvidence::SearchStates, first)
            };
            let d = decide_recovery(&plan, both);
            assert_eq!(d.outcome(), Succeeded);
            assert_eq!(
                trace_emission(&d),
                TraceEmission::Print {
                    extent: TraceExtent::Full,
                    passes: RecoveryPasses::Twice(second)
                }
            );
            // the second pass needs its own evidence
            let one = seen(PathEvidence::SearchStates, first);
            assert_eq!(
                decide_recovery_outcome(&plan, one),
                Unresolved(Why::PlanDisagreement(phase))
            );
            let unread = RecoveryObservation {
                second: pass_of(&plan, NotGathered),
                ..one
            };
            assert_eq!(
                decide_recovery_outcome(&plan, unread),
                Unresolved(Why::EvidenceNotGathered(phase))
            );
            // a failure in either pass is not modeled
            let fails = pass_of(&plan, FailsLikeTlc(EVAL_FAULT));
            let o = RecoveryObservation {
                second: first,
                ..seen(PathEvidence::SearchStates, fails)
            };
            assert_eq!(
                decide_recovery_outcome(&plan, o),
                Unresolved(Why::UnmodeledFailure(RecoveryFailure {
                    phase,
                    kind: EVAL_FAULT
                }))
            );
            let o = RecoveryObservation {
                second: fails,
                ..one
            };
            assert_eq!(
                decide_recovery_outcome(&plan, o),
                Unresolved(Why::UnmodeledFailure(RecoveryFailure {
                    phase,
                    kind: EVAL_FAULT
                }))
            );
            // without -continue the same error is traced once, so a second pass contradicts the plan
            let bfs = plan_for(CheckMode::Bfs, NONE, failure, TraceDisplayPolicy::Full);
            assert_eq!(bfs.passes(), RecoveryPasses::Once);
            assert_eq!(
                decide_recovery_outcome(&bfs, both),
                Unresolved(Why::PlanDisagreement(phase))
            );
            assert_eq!(decide_recovery_outcome(&bfs, one), Succeeded);
        }
    }

    #[test]
    fn recovery_effects_must_happen_where_tlc_runs_them() {
        for (mode, failure) in [
            (CheckMode::Bfs, SUCC_REACHED),
            (CheckMode::Continue, SUCC_REACHED),
        ] {
            for display in TraceDisplayPolicy::ALL {
                let plan = plan_for(mode, NONE, failure, display);
                let clean = clean_for(&plan);
                let muted = RecoveryObservation {
                    effects: EffectEvidence::NotReplayed,
                    ..clean
                };
                assert_eq!(
                    decide_recovery_outcome(&plan, muted),
                    Unresolved(Why::EffectsNotReplayed),
                    "{mode:?} {failure:?}"
                );
                let pure = RecoveryObservation {
                    effects: EffectEvidence::NoEffects,
                    ..clean
                };
                assert_eq!(decide_recovery_outcome(&plan, pure), Succeeded);
            }
        }
        // a liveness recovery's effects have no fixed order in TLC, so only none settle it
        for mode in SEARCH_MODES {
            let plan = plan_for(mode, NONE, TraceFailure::Liveness, TraceDisplayPolicy::Full);
            let clean = clean_for(&plan);
            assert_eq!(decide_recovery_outcome(&plan, clean), Succeeded);
            for effects in [EffectEvidence::ReplayedAsTlc, EffectEvidence::NotReplayed] {
                let o = RecoveryObservation { effects, ..clean };
                assert_eq!(
                    decide_recovery_outcome(&plan, o),
                    Unresolved(Why::EffectsUnordered),
                    "{mode:?} {effects:?}"
                );
            }
        }
        // where TLC regenerates nothing there are no effects to replay
        let held = plan_for(
            CheckMode::Dfid,
            NONE,
            SUCC_REACHED,
            TraceDisplayPolicy::Full,
        );
        let muted = RecoveryObservation {
            effects: EffectEvidence::NotReplayed,
            ..seen(PathEvidence::SearchStates, PassEvidence::NOT_REQUIRED)
        };
        assert_eq!(decide_recovery_outcome(&held, muted), Succeeded);
    }

    #[test]
    fn every_recovery_failure_ends_or_stops_by_continuation() {
        for kind in RecoveryFailureKind::ALL {
            if matches!(kind, K::NullSuccessor | K::RecoveredNull) {
                let failure = TraceFailure::Invariant(InvariantSite::Successor(Initial));
                let evidence = seen(
                    PathEvidence::SearchStates,
                    pass(NotRequired, NotRequired, FailsLikeTlc(K::NullSuccessor)),
                );
                for display in TraceDisplayPolicy::ALL {
                    let plan = plan_for(CheckMode::Bfs, NONE, failure, display);
                    let worker = if kind == K::RecoveredNull {
                        Clean
                    } else {
                        FailsLikeTlc(K::NoMatchingTransition)
                    };
                    let out = decide_recovery(&plan, evidence)
                        .with_worker(pass(Clean, NotRequired, worker))
                        .unwrap()
                        .outcome();
                    assert_eq!(out, failed(Final, kind));
                    assert_eq!(out.skips_postconditions(), kind == K::NullSuccessor);
                    let cont = plan_for(CheckMode::Continue, NONE, failure, display);
                    assert_eq!(
                        decide_recovery_outcome(&cont, evidence),
                        Unresolved(Why::FailsWhileContinuing(K::NullSuccessor))
                    );
                }
                continue;
            }
            let o = seen(
                PathEvidence::TlcRecoveredStates,
                pass(FailsLikeTlc(kind), Clean, Clean),
            );
            for display in TraceDisplayPolicy::ALL {
                let ending = plan_for(CheckMode::Bfs, ALL_FEATURES, SUCC_REACHED, display);
                let out = decide_recovery_outcome(&ending, o);
                assert_eq!(out, failed(Prefix, kind));
                assert!(out.settled());
                // only a failure that ends TLC's printing skips its postconditions, and only a
                // miss past the initial state exits 1
                assert_eq!(
                    out.skips_postconditions(),
                    kind.tlc_effect() != TlcRecoveryEffect::PrintsOther
                );
                assert_eq!(out.exits_run(), kind == K::NoMatchingTransition);
                let cont = plan_for(CheckMode::Continue, ALL_FEATURES, SUCC_REACHED, display);
                assert_eq!(
                    decide_recovery_outcome(&cont, o),
                    Unresolved(Why::FailsWhileContinuing(kind))
                );
            }
        }
        assert_eq!(
            K::NoMatchingTransition.tlc_effect(),
            TlcRecoveryEffect::ExitsRun
        );
        for kind in [K::NoMatchingInitialState, EVAL_FAULT, K::TooManyNextStates] {
            assert_eq!(kind.tlc_effect(), TlcRecoveryEffect::EndsTrace);
        }
        // TLC recovers the initial state only with the states before the last expanded one
        let plan = plan_for(CheckMode::Bfs, NONE, SUCC_REACHED, TraceDisplayPolicy::Full);
        for (phase, p) in [
            (
                Last,
                pass(Clean, FailsLikeTlc(K::NoMatchingInitialState), Clean),
            ),
            (
                Final,
                pass(Clean, Clean, FailsLikeTlc(K::NoMatchingInitialState)),
            ),
        ] {
            assert_eq!(
                decide_recovery_outcome(&plan, seen(PathEvidence::SearchStates, p)),
                Unresolved(Why::PlanDisagreement(phase))
            );
        }
        for kind in [
            K::PrunedByConstraint,
            K::PrunedSymmetryTwin,
            K::ActionSplitAmbiguous,
        ] {
            assert_eq!(kind.tlc_effect(), TlcRecoveryEffect::PrintsOther);
        }
    }

    #[test]
    fn engine_path_evidence_must_match_the_engine() {
        for storage in StorageMode::ALL {
            let rebuilt = plan_trace_recovery(&ctx(
                CheckMode::Bfs,
                storage,
                StateSource::RecoveredFromFingerprint,
                NONE,
                SUCC_REACHED,
                TraceDisplayPolicy::Full,
            ));
            let diverged = seen(PathEvidence::Diverged, pass_of(&rebuilt, NotGathered));
            assert_eq!(
                decide_recovery_outcome(&rebuilt, diverged),
                Unresolved(Why::EnginePathDiverged)
            );
            let held = plan_trace_recovery(&ctx(
                CheckMode::Bfs,
                storage,
                StateSource::HeldState,
                NONE,
                SUCC_REACHED,
                TraceDisplayPolicy::Full,
            ));
            assert_eq!(
                decide_recovery_outcome(&held, diverged),
                Unresolved(Why::PlanDisagreement(RecoveryPhase::EnginePathRebuild))
            );
        }
        // a depth-first engine whose own rebuild diverged has no trace to print
        for (display, want) in [
            (
                TraceDisplayPolicy::Full,
                TraceEmission::StopUnresolved(Why::EnginePathDiverged),
            ),
            (TraceDisplayPolicy::Omitted, TraceEmission::Suppressed),
        ] {
            let dfid = plan_trace_recovery(&ctx(
                CheckMode::Dfid,
                StorageMode::Spill,
                StateSource::RecoveredFromFingerprint,
                NONE,
                SUCC_REACHED,
                display,
            ));
            let d = decide_recovery(
                &dfid,
                seen(PathEvidence::Diverged, PassEvidence::NOT_REQUIRED),
            );
            assert_eq!(d.outcome(), Succeeded);
            assert_eq!(trace_emission(&d), want);
        }
    }

    #[test]
    fn evidence_for_untaken_phases_contradicts_the_plan() {
        let plan = plan_for(
            CheckMode::Simulate,
            SYM_CONSTRAINT,
            TraceFailure::ActionProperty(Reached),
            TraceDisplayPolicy::Full,
        );
        for ev in [
            NotGathered,
            Clean,
            FailsLikeTlc(EVAL_FAULT),
            Undetermined(Uncertainty::EncodingLimit),
        ] {
            for (phase, p) in [
                (Prefix, pass(ev, NotRequired, NotRequired)),
                (Last, pass(NotRequired, ev, NotRequired)),
                (Final, pass(NotRequired, NotRequired, ev)),
            ] {
                assert_eq!(
                    decide_recovery_outcome(&plan, seen(PathEvidence::SearchStates, p)),
                    Unresolved(Why::PlanDisagreement(phase))
                );
            }
        }
        // and claiming a needed phase is not needed does too
        let plan = plan_for(
            CheckMode::Bfs,
            NONE,
            TraceFailure::ActionProperty(Reached),
            TraceDisplayPolicy::Full,
        );
        let o = seen(PathEvidence::SearchStates, pass(Clean, NotRequired, Clean));
        assert_eq!(
            decide_recovery_outcome(&plan, o),
            Unresolved(Why::PlanDisagreement(Last))
        );
    }

    #[test]
    fn unresolved_outcomes_stop_under_every_display() {
        for display in TraceDisplayPolicy::ALL {
            for path in PathEvidence::ALL {
                let plan = plan_for(CheckMode::Bfs, NONE, SUCC_REACHED, display);
                let first = match path {
                    PathEvidence::SearchStates
                    | PathEvidence::TlcRecoveredStates
                    | PathEvidence::OverTraceLimit => {
                        pass(Clean, Undetermined(Uncertainty::EncodingLimit), Clean)
                    }
                    PathEvidence::NotGathered | PathEvidence::Diverged => {
                        pass_of(&plan, NotGathered)
                    }
                };
                let d = decide_recovery(&plan, seen(path, first));
                let TraceRecoveryOutcome::Unresolved(why) = d.outcome() else {
                    panic!("{path:?} settled");
                };
                assert!(!d.outcome().settled() && !d.outcome().skips_postconditions());
                let e = trace_emission(&d);
                assert_eq!(e, TraceEmission::StopUnresolved(why));
                for format in [
                    DiagnosticFormatOutcome::Formatted,
                    DiagnosticFormatOutcome::Unprintable,
                ] {
                    assert_eq!(
                        render_trace(e, format),
                        RenderedTrace {
                            emission: e,
                            text: None
                        }
                    );
                }
            }
        }
        assert!(Succeeded.settled() && !Succeeded.skips_postconditions());
    }

    #[test]
    fn unprintable_formatting_never_stands_for_a_recovery_outcome() {
        let plan = plan_for(CheckMode::Bfs, NONE, SUCC_REACHED, TraceDisplayPolicy::Full);
        let fails = seen(
            PathEvidence::SearchStates,
            pass(Clean, Clean, FailsLikeTlc(EVAL_FAULT)),
        );
        for (o, want) in [
            (clean_for(&plan), Succeeded),
            (fails, failed(Final, EVAL_FAULT)),
        ] {
            let d = decide_recovery(&plan, o);
            assert_eq!(d.outcome(), want);
            let e = trace_emission(&d);
            assert_eq!(e, shown(TraceDisplayPolicy::Full, RecoveryPasses::Once));
            // a fallback marks the text and changes nothing else
            assert_eq!(
                render_trace(e, DiagnosticFormatOutcome::Formatted),
                RenderedTrace {
                    emission: e,
                    text: Some(TraceText::Tlc)
                }
            );
            assert_eq!(
                render_trace(e, DiagnosticFormatOutcome::Unprintable),
                RenderedTrace {
                    emission: e,
                    text: Some(TraceText::DiagnosticFallback)
                }
            );
        }
        // nothing printed carries no text, a fallback included
        for e in [TraceEmission::Suppressed, TraceEmission::LimitNotice] {
            assert_eq!(
                render_trace(e, DiagnosticFormatOutcome::Unprintable).text,
                None
            );
        }
    }

    #[test]
    fn continue_gate_withholds_every_trace_until_all_settle() {
        assert_eq!(gate_continue_emission(&[]), ContinueGate::EmitAll);
        // a --continue run with a clean false invariant, a clean false [][A]_v conjunct and a
        // twin on another false invariant: the twin stops the run before any trace prints,
        // under every display and storage
        let twin = Why::FailsWhileContinuing(K::PrunedSymmetryTwin);
        for storage in StorageMode::ALL {
            for display in TraceDisplayPolicy::ALL {
                let plan = |failure| {
                    plan_trace_recovery(&ctx(
                        CheckMode::Continue,
                        storage,
                        StateSource::RecoveredFromFingerprint,
                        SYM_CONSTRAINT,
                        failure,
                        display,
                    ))
                };
                let inv = plan(SUCC_REACHED);
                let act = plan(TraceFailure::ActionProperty(Reached));
                let clean_inv = decide_recovery(&inv, clean_for(&inv));
                let clean_act = decide_recovery(&act, clean_for(&act));
                let twinned = decide_recovery(
                    &inv,
                    seen(
                        PathEvidence::TlcRecoveredStates,
                        pass(FailsLikeTlc(K::PrunedSymmetryTwin), Clean, Clean),
                    ),
                );
                assert_eq!(
                    gate_continue_emission(&[clean_inv, clean_act]),
                    ContinueGate::EmitAll
                );
                assert_eq!(
                    gate_continue_emission(&[clean_inv, twinned, clean_act]),
                    ContinueGate::StopBeforeEmitting {
                        index: 1,
                        reason: twin
                    }
                );
            }
        }
        // a settled recovery whose trace cannot be shown stops the gate too: a false invariant
        // on an initial state needs no recovery, but the engine's own rebuild diverged
        let held_inv = plan_trace_recovery(&ctx(
            CheckMode::Continue,
            StorageMode::Compact,
            StateSource::RecoveredFromFingerprint,
            NONE,
            TraceFailure::Invariant(InvariantSite::InitialState),
            TraceDisplayPolicy::Full,
        ));
        let diverged = decide_recovery(
            &held_inv,
            seen(PathEvidence::Diverged, PassEvidence::NOT_REQUIRED),
        );
        assert_eq!(diverged.outcome(), Succeeded);
        let clean = decide_recovery(&held_inv, clean_for(&held_inv));
        assert_eq!(
            gate_continue_emission(&[clean, diverged]),
            ContinueGate::StopBeforeEmitting {
                index: 1,
                reason: Why::EnginePathDiverged
            }
        );
    }
}
