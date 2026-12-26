//! TLC's check order for each search mode, shared by every engine
//!
//! TLC checks a state in a fixed order that differs between its search modes, and an engine
//! that checks in another order answers differently wherever two checks both fail: a
//! CONSTRAINT that raises an error on an initial state whose invariant is false exits 75 in a
//! breadth-first search but 12 under `-simulate`. This module states that order once, for
//! every mode, at two levels: the steps TLC takes on each state it generates (an initial state
//! or a successor) and the steps it takes once per state it expands. [`walk_init`] and
//! [`walk_successor`] run a mode's steps with TLC's skipping rules, so an engine that drives
//! its checks through them cannot reorder them.
//!
//! Each row cites the TLC 2026.11.28 bytecode (`tools/tla2tools.jar`, `javap -c -p`) it
//! follows. `isGoodState` (a state with an unassigned variable) comes before every row and is
//! left out, as it is no check of the cfg's. The module also owns the decoding of a pruned
//! state's failure code ([`PrunedCheck`]), how TLC latches the first error ([`ErrorLatch`]),
//! how many invariants a state's check evaluates ([`InvariantScan`]), which failure a
//! `--continue` run exits with ([`ContinueExitPolicy`]), and the replay TLC runs once an
//! error stops the search while it expands a state ([`ReplayRule`], [`ReplayOutcome`]),
//! whose first raise, or under `-dfid` its first failed check, can replace the error's exit
//! code ([`later_invariant_error_exit`]), and
//! which TLC skips where its liveness step on that state raises ([`KeepCallStack`]), leaving
//! the code the error recorded ([`DoNextError::recorded_exit`]).
//!
//! The latch and diagnostic replay rules describe TLC compatibility output only.
//! A compiled exit claim uses the check order, not those overrides. A fatal check
//! ends the search even under continuation. Parent checks run only after all
//! successors were processed, and a deadlock stops before temporal evaluation.

use crate::fault::{FaultCause, RaisedKind, TrapReason};
use crate::packed::{
    DecodedPrunedCode, INV_EVAL_ERROR, INV_OVERFLOW, InvFailureKind, decode_inv_code,
    decode_pruned_code,
};

/// Which graph can establish a temporal verdict
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TemporalGraph {
    /// Record the safety graph directly, including a configured VIEW
    Direct,
    /// Keep reduced safety counts but record a separate graph of concrete states
    FullStates,
}

impl TemporalGraph {
    /// Dropping symmetry while keeping a VIEW does not recover the concrete graph
    pub fn select(symmetry: bool, view: bool) -> Result<Self, &'static str> {
        match (symmetry, view) {
            (false, _) => Ok(Self::Direct),
            (true, false) => Ok(Self::FullStates),
            (true, true) => Err(
                "temporal PROPERTIES with both VIEW and SYMMETRY cannot be checked unreduced while keeping VIEW; use --skip-liveness for safety only",
            ),
        }
    }
}

/// One kind of failure accumulated under `--continue`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ContinueFailure {
    /// A state whose `invariants_hold` code is this nonzero code
    Invariant(u32),
    /// A state with a successor outside the state encoding or raising an evaluation error
    Overflow,
    /// A state with no successor when deadlock checking is enabled
    Deadlock,
}

/// Whether TLC's `-continue` stops at a failure of this kind (any except a false invariant)
#[inline(always)]
pub fn is_continue_fatal(f: ContinueFailure) -> bool {
    match f {
        ContinueFailure::Invariant(code) => is_fatal_invariant(code),
        ContinueFailure::Overflow | ContinueFailure::Deadlock => true,
    }
}

/// Report and exit-code precedence rank for `--continue`:
/// false invariants in cfg order < invariant eval errors < invariant encoding overflows <
/// successor encoding overflow < deadlock
#[inline(always)]
pub fn rank_continue(f: ContinueFailure) -> (ReportRank, u32) {
    match f {
        ContinueFailure::Invariant(code) => {
            let index = code & crate::INV_CODE_MASK;
            let class = if code & crate::INV_OVERFLOW != 0 {
                ReportRank::InvariantLimit
            } else if code & crate::INV_EVAL_ERROR != 0 {
                ReportRank::Evaluation
            } else {
                ReportRank::Violation
            };
            (class, index)
        }
        ContinueFailure::Overflow => (ReportRank::Generation, 0),
        ContinueFailure::Deadlock => (ReportRank::Deadlock, 0),
    }
}

/// The provisional cause carried by a level reduction, not proof of encounter order.
/// Worker.run:165 tests deadlock after expansion; Worker.addElement:260 checks each
/// invariant as its state arrives. Only ordered replay can compare different parents
pub const fn level_cause(errors: u64) -> Option<crate::CheckerCauseKind> {
    use crate::CheckerCauseKind;
    if errors & crate::ERR_DEADLOCK != 0 {
        Some(CheckerCauseKind::Deadlock)
    } else if errors & crate::ERR_INVARIANT != 0 {
        Some(CheckerCauseKind::Invariant)
    } else if errors & crate::ERR_ENCODING != 0 {
        Some(CheckerCauseKind::EncodingOverflow)
    } else {
        None
    }
}

/// Whether reaching a CPU recount limit loses the first failure as well as its counts
pub const fn recount_ambiguous(errors: u64, multiple_invariants: bool) -> bool {
    (errors & crate::SPEC_ERRORS).count_ones() > 1
        || errors & crate::ERR_TABLE_FULL != 0
        || errors & crate::ERR_INVARIANT != 0 && multiple_invariants
}

/// A level's lowest invariant code proves the first failure only if no other code or
/// pruned origin could change it. Worker.addElement:260 checks invariants in generation
/// order, not in the order workers publish their results
pub const fn invariant_needs_order(one_code: bool, checks_pruned: bool) -> bool {
    !one_code || checks_pruned
}

/// Who can establish the first failure of a parallel search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Settlement {
    /// The parallel result stands even if a trace cannot be recovered
    Proven,
    /// Only an ordered search can select among the failures
    Ordered,
    /// A trace can establish the first invariant, else an ordered search must
    Trace,
    /// Dropped successors can hide even the kind of failure
    Incomplete,
}

/// What the ordered rerun found relative to the parallel reduction
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayMatch {
    /// The same failure, possibly with a more precise cause
    Same,
    /// A different failure the level also recorded
    InLevel,
    /// A different invariant than the minimum code
    OtherInvariant,
    /// A failure absent from the reduction
    OtherFailure,
    /// The rerun did not reach a failure
    NoFailure,
}

/// Which run can supply a verdict after replay
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resolution {
    /// Take the ordered result and its trace
    Ordered,
    /// A different VIEW representative left the proven parallel result without a trace
    Parallel,
    /// A VIEW rerun cannot fill in the dropped successors
    Capacity,
    /// The rerun cannot account for the parallel result
    Disagreement,
}

impl Settlement {
    /// Whether tracing on the parallel engine alone cannot settle this stop
    pub const fn requires_order(self) -> bool {
        matches!(self, Self::Ordered | Self::Incomplete)
    }

    /// An incomplete level cannot constrain which failure an ordered search finds.
    /// A different VIEW representative can preserve a proven stop, never prove one
    pub const fn resolve(self, replay: ReplayMatch, view: bool) -> Resolution {
        match (self, replay) {
            (Self::Incomplete, ReplayMatch::NoFailure) if view => Resolution::Capacity,
            (_, ReplayMatch::Same | ReplayMatch::InLevel | ReplayMatch::OtherInvariant)
            | (Self::Incomplete, ReplayMatch::OtherFailure) => Resolution::Ordered,
            (Self::Proven, _) if view => Resolution::Parallel,
            _ => Resolution::Disagreement,
        }
    }
}

/// Evidence retained at the end of a parallel level
#[derive(Clone, Copy, Debug)]
pub struct LevelEvidence {
    /// The level's accumulated error bits
    pub errors: u64,
    /// Init already placed the stop in generation order
    pub initial: bool,
    /// States share a representative under VIEW or SYMMETRY
    pub reduced: bool,
    /// An ordered search must determine the invariant code or origin
    pub ambiguous_invariant: bool,
}

impl LevelEvidence {
    /// Whether an incomplete level can have lost an earlier failure. Worker.addElement
    /// checks successors before Worker.run tests for deadlock at 165
    pub const fn incomplete(self) -> bool {
        use crate::{
            ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL,
            ERR_TABLE_FULL,
        };
        !self.initial
            && self.errors & (ERR_TABLE_FULL | ERR_FRONTIER_FULL | ERR_SET_FULL) != 0
            && (self.errors & (ERR_DEADLOCK | ERR_ENCODING) != 0
                || self.errors & ERR_INVARIANT != 0 && (self.reduced || self.ambiguous_invariant))
    }

    /// Whether the level needs an ordered search before even attempting a trace
    pub const fn competing(self, multiple_invariants: bool) -> bool {
        use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
        self.incomplete()
            || self.errors & ERR_DEADLOCK != 0 && self.errors & (ERR_INVARIANT | ERR_ENCODING) != 0
            || self.errors & ERR_INVARIANT != 0 && multiple_invariants
    }

    /// Resolve the proof obligation before tracing. A missing trace cannot be used as
    /// evidence that a competing stop did not occur
    pub const fn settlement(self, multiple_invariants: bool, replay_required: bool) -> Settlement {
        if self.incomplete() {
            Settlement::Incomplete
        } else if self.competing(multiple_invariants) || replay_required {
            Settlement::Ordered
        } else if self.ambiguous_invariant && self.errors & crate::ERR_INVARIANT != 0 {
            Settlement::Trace
        } else {
            Settlement::Proven
        }
    }
}

/// Public report order for a search that continued, distinct from TLC's encounter order
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReportRank {
    /// A false invariant
    Violation,
    /// An invariant that raised
    Evaluation,
    /// An invariant outside the representation
    InvariantLimit,
    /// A failure computing states
    Generation,
    /// A state without successors
    Deadlock,
}

/// The next event outside the kept successor stream
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OtherSuccessor {
    /// A constraint discarded the successor, but TLC still checks its invariants
    Pruned(u64, u32),
    /// Generation stopped at this slot
    Failed(u64),
}

impl OtherSuccessor {
    /// Merge events before the next kept successor. A pruned code precedes a truncation
    /// at the same slot (Worker.addElement:260 before the next generation attempt)
    pub fn before(next: u64, pruned: Option<(u64, u32)>, failed: Option<u64>) -> Option<Self> {
        match (pruned, failed) {
            (Some((at, code)), f) if at < next && f.is_none_or(|f| at <= f) => {
                Some(Self::Pruned(at, code))
            }
            (_, Some(f)) if f < next => Some(Self::Failed(f)),
            _ => None,
        }
    }
}

/// A TLC search mode whose check order this module gives
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "wire",
    derive(serde::Serialize, serde::Deserialize),
    serde(rename_all = "snake_case")
)]
pub enum CheckMode {
    /// A breadth-first search (`ModelChecker`, its workers' `Worker.addElement`)
    Bfs,
    /// A depth-first search with iterative deepening, `-dfid` (`DFIDModelChecker`)
    Dfid,
    /// A breadth-first search under `-continue`, which goes on past an invariant's violation
    Continue,
    /// Random simulation, `-simulate` (`Simulator`, `SimulationWorker`)
    Simulate,
    /// Random behavior generation, `-generate`, which TLC runs on its simulator, so it takes
    /// the simulator's order. The dumped classes do not show `-generate`'s entry point, so this
    /// row rests on the shared `SimulationWorker` alone
    Generate,
    /// warpspec's own trace conformance (`warpspec conform`), which matches a log of states
    /// against the spec. TLC has no such mode, so this row is warpspec's: the CONSTRAINT
    /// filters which states a log may match before any check, and a matched state's checks
    /// follow the breadth-first search's
    Conform,
}

/// Whether a mode checks each initial state as Init gives it, or computes all of Init first
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitBatch {
    /// Each state is checked as Init's enumeration reaches it, so an error in a later
    /// branch of Init comes after an earlier state's failure
    /// (`ModelChecker.doInit` -> `ITool.getInitStates(DoInitFunctor)`)
    Streamed,
    /// Init is computed whole before any of its states is checked, so an error anywhere in
    /// Init comes before any check (`DFIDModelChecker.doInit` and `Simulator.simulate` call
    /// `ITool.getInitStates()` and check the vector it returns)
    Whole,
}

/// One check TLC makes on an initial state
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitStep {
    /// The CONSTRAINT (`ITool.isInModel`): a state it rejects is pruned, which keeps it out
    /// of the search but not from the steps after it
    Constraint,
    /// The fingerprint set's `put`: a state already in it is seen, and its invariants and
    /// initial properties are not checked again. Only a state the CONSTRAINT keeps is put
    Seen,
    /// The liveness tableau's initial nodes (`ILiveCheck.addInitState`), which evaluates
    /// their temporal atoms; only on a new state the CONSTRAINT keeps
    TemporalInitAtoms,
    /// The invariants, in the cfg's order (`ITool.isValid` over `ITool.getInvariants`)
    Invariant,
    /// The `PROPERTY`'s initial predicates, in the cfg's order (`ITool.getImpliedInits`)
    InitialProperty,
}

/// One check TLC makes on a successor `t` of a state `s` it expands
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SuccStep {
    /// The CONSTRAINT on `t` (`ITool.isInModel`): a successor it rejects is pruned, which
    /// keeps it out of the search but not from the checks after it
    Constraint,
    /// The ACTION_CONSTRAINT on `s -> t` (`ITool.isInActions`), evaluated only when the
    /// CONSTRAINT keeps `t` (`isInModel(t) && isInActions(s, t)`); one it rejects prunes `t`
    ActionConstraint,
    /// The fingerprint set's `put` (`isSeenState`), only for a successor both constraints
    /// keep: one already in it is seen, and its invariants are not checked again
    Seen,
    /// The invariants on `t`, in the cfg's order
    Invariant,
    /// The `PROPERTY`'s `[][A]_v` conjuncts on `s -> t`, in the cfg's order
    /// (`ITool.getImpliedActions`), on every successor, a seen one too
    ActionProperty,
}

/// One check TLC makes once per state it expands, after all of its successors
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParentStep {
    /// A state with no successor the constraints keep is a deadlock, when the cfg checks it
    Deadlock,
    /// The liveness tableau's nodes over the state's successors
    /// (`ILiveCheck.addNextState`), which evaluates their temporal atoms
    TemporalNextAtoms,
}

/// How a step bears on the steps after it, which [`walk_init`] and [`walk_successor`] follow
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StepRole {
    /// It may prune the state, which still takes the steps after it
    Prune,
    /// It runs only on a state no earlier step pruned, and may prune it
    PruneKept,
    /// It runs only on a state no earlier step pruned, and may find it seen
    Seen,
    /// It runs only on a state that is neither pruned nor seen
    New,
    /// It runs on any state not seen
    Unseen,
    /// It runs on every state
    Every,
}

impl InitStep {
    /// How this step bears on the steps after it
    pub const fn role(self) -> StepRole {
        match self {
            Self::Constraint => StepRole::Prune,
            Self::Seen => StepRole::Seen,
            Self::TemporalInitAtoms => StepRole::New,
            // `DoInitFunctor.addElement` skips both when the state was seen
            // (`if (seen && !forceChecks) return`)
            Self::Invariant | Self::InitialProperty => StepRole::Unseen,
        }
    }
}

impl SuccStep {
    /// How this step bears on the steps after it
    pub const fn role(self) -> StepRole {
        match self {
            Self::Constraint => StepRole::Prune,
            Self::ActionConstraint => StepRole::PruneKept,
            Self::Seen => StepRole::Seen,
            Self::Invariant => StepRole::Unseen,
            // `Worker.addElement` calls `doNextCheckImplied` whether or not the state was seen
            Self::ActionProperty => StepRole::Every,
        }
    }
}

impl CheckMode {
    /// Every mode, for tests that cover each one
    pub const ALL: [CheckMode; 6] = [
        Self::Bfs,
        Self::Dfid,
        Self::Continue,
        Self::Simulate,
        Self::Generate,
        Self::Conform,
    ];

    /// The steps TLC takes on an initial state, in order
    pub const fn init_order(self) -> &'static [InitStep] {
        use InitStep::{Constraint, InitialProperty, Invariant, Seen, TemporalInitAtoms};
        match self {
            // `ModelChecker$DoInitFunctor.addElement`: `isInModel` (offset 146), `FPSet.put`
            // (173), `addInitState` (254), `isValid` over the invariants (305), then over
            // `getImpliedInits` (427)
            Self::Bfs | Self::Continue => &[
                Constraint,
                Seen,
                TemporalInitAtoms,
                Invariant,
                InitialProperty,
            ],
            // DFID refuses liveness before it can call addInitState
            Self::Dfid => &[Constraint, Seen, Invariant, InitialProperty],
            // `Simulator.simulate`: `isValid` over the invariants (offset 153), then
            // `isInModel` (251). TLC omits `getImpliedInits`, which silently passes specs
            // whose initial `PROPERTY` is false; check initial properties before `CONSTRAINT`
            // so simulation never publishes TLC's missed violation as a pass
            Self::Simulate | Self::Generate => &[Invariant, InitialProperty, Constraint],
            // the CONSTRAINT filtered the candidates already (`crates/host/src/conform.rs`)
            Self::Conform => &[TemporalInitAtoms, Invariant, InitialProperty],
        }
    }

    /// The steps TLC takes on each successor of a state it expands, in order
    pub const fn succ_order(self) -> &'static [SuccStep] {
        use SuccStep::{ActionConstraint, ActionProperty, Constraint, Invariant, Seen};
        match self {
            // `Worker.addElement`: `isInModel` (offset 66), `isInActions` (78), `isSeenState`
            // (103), `doNextCheckInvariants` (260), `doNextCheckImplied` (277), as
            // `ModelChecker.doNext` (118, 130, 162, 185, 198) and `DFIDModelChecker.doNext`
            // (`isInModel` 374, `isInActions` 386, `FPIntSet.setStatus` 423, invariants 571,
            // implied actions 796) do
            Self::Bfs | Self::Continue | Self::Dfid => &[
                Constraint,
                ActionConstraint,
                Seen,
                Invariant,
                ActionProperty,
            ],
            // `SimulationWorker.addElement`: `isValid` over the invariants (offset 259), over
            // `getImpliedActions` (408), then `isInModel` (523) and `isInActions` (537)
            Self::Simulate | Self::Generate => {
                &[Invariant, ActionProperty, Constraint, ActionConstraint]
            }
            // the constraints filtered the candidate steps already
            Self::Conform => &[Invariant, ActionProperty],
        }
    }

    /// The steps TLC takes once per state it expands, after its successors, in order
    pub const fn parent_order(self) -> &'static [ParentStep] {
        use ParentStep::{Deadlock, TemporalNextAtoms};
        match self {
            // `Worker.run`: the deadlock check (`doNextSetErr`, offset 165), then
            // `doNextCheckLiveness` (182)
            Self::Bfs | Self::Continue => &[Deadlock, TemporalNextAtoms],
            Self::Dfid => &[Deadlock],
            // `SimulationWorker.simulateRandomTrace`: deadlock (EC 2114, offset 184) when no
            // action gives a successor; the liveness check runs once over the whole behavior
            // (`ILiveCheck.checkTrace`, 285)
            Self::Simulate | Self::Generate => &[Deadlock],
            // a log's states need not continue, so conformance reports no deadlock
            Self::Conform => &[],
        }
    }

    /// Whether the mode checks Init's states as Init gives them or computes Init whole first
    pub const fn init_batch(self) -> InitBatch {
        match self {
            Self::Bfs | Self::Continue | Self::Conform => InitBatch::Streamed,
            Self::Dfid | Self::Simulate | Self::Generate => InitBatch::Whole,
        }
    }

    /// How many invariants the mode evaluates on a state that fails one, an initial state when
    /// `initial`
    pub const fn invariant_scan(self, initial: bool) -> InvariantScan {
        match (self, initial) {
            // `DoInitFunctor.addElement` prints a false invariant and goes on to the next
            // under `TLCGlobals.continuation` (offset 359)
            (Self::Continue, true) => InvariantScan::AllUntilFatal,
            // `ModelChecker.doNextCheckInvariants` returns after printing the first false
            // invariant under `-continue` (offset 77)
            _ => InvariantScan::FirstFailure,
        }
    }

    /// Whether the mode's first error stops the run (`AbstractChecker.setErrState` returns
    /// at once when `!continuation && done`)
    pub const fn error_latch(self) -> ErrorLatch {
        match self {
            Self::Continue => ErrorLatch::LastRaiseWins,
            _ => ErrorLatch::LatchFirst,
        }
    }

    /// What the mode does once an error stops it while it expands a state: TLC sets
    /// `keepCallStack` and expands that state again with its call-stack tool, against the
    /// fingerprint set as the error left it
    pub const fn replay_rule(self) -> ReplayRule {
        match self {
            // `ModelChecker.modelCheckImpl` (offsets 987-1148) calls `doNext(predErrState)` and
            // takes the exit from what it throws: a `FingerprintException` (2147), an
            // `EvalException`'s own code, or any other error (2103). A false invariant or
            // `[][A]_v` conjunct ends the replay, as `setErrState` stays latched
            Self::Bfs => ReplayRule::Override {
                on_false: ReplayFalse::Ends,
            },
            // the same replay, where `setErrState` never latches, so a false check is reported
            // and the replay goes on to the next successor
            Self::Continue => ReplayRule::Override {
                on_false: ReplayFalse::PassesOver,
            },
            // `DFIDModelChecker.modelCheckImpl` clears `done` once `runTLC` returns (offset
            // 517), then at the top of the next level's turn (385-456) replays
            // `doNext(predErrState)` and prints and drops whatever it throws, so the replay's
            // first failed check records its own code over the error's
            // (`AbstractChecker.setErrState` takes it while `done` is clear) and
            // `AbstractChecker.modelCheck` exits with that code. The last level ends the loop
            // before any replay
            Self::Dfid => ReplayRule::Recorded,
            // the simulator and conformance replay nothing
            Self::Simulate | Self::Generate | Self::Conform => ReplayRule::Off,
        }
    }

    /// Whether the mode checks an initial state's CONSTRAINT, and before its invariants, so
    /// the CONSTRAINT's effects (prints, `TLCSet`) run before the invariants are read. False
    /// where the CONSTRAINT is no step at all, as in conform, which filters candidates first
    pub const fn constraint_before_invariants(self) -> bool {
        let order = self.init_order();
        let (mut i, mut constraint) = (0, false);
        while i < order.len() {
            match order[i] {
                InitStep::Constraint => constraint = true,
                InitStep::Invariant => return constraint,
                _ => {}
            }
            i += 1;
        }
        false
    }

    /// Whether the mode checks a successor's CONSTRAINT, and after its invariants. False
    /// where the CONSTRAINT is no step at all, as in conform
    pub const fn invariants_before_constraint(self) -> bool {
        let order = self.succ_order();
        let (mut i, mut invariant) = (0, false);
        while i < order.len() {
            match order[i] {
                SuccStep::Invariant => invariant = true,
                SuccStep::Constraint | SuccStep::ActionConstraint => return invariant,
                _ => {}
            }
            i += 1;
        }
        false
    }
}

/// What became of a state once its checks ran
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "wire",
    derive(serde::Serialize, serde::Deserialize),
    serde(rename_all = "snake_case")
)]
pub enum Fate {
    /// The constraints keep it and it is new to the search
    Kept,
    /// The constraints keep it but the search holds it already
    Seen,
    /// A constraint rejects it
    Pruned,
}

/// An engine's checks on one initial state, which [`walk_init`] calls in a mode's order
pub trait InitChecks {
    /// A check's failure, which stops the walk
    type Fail;

    /// Whether the CONSTRAINT keeps the state
    fn constraint(&mut self) -> Result<bool, Self::Fail>;

    /// Puts the state in the fingerprint set, giving whether it was there already
    fn seen(&mut self) -> Result<bool, Self::Fail>;

    /// Evaluates the liveness tableau's initial nodes on the state
    fn temporal_init_atoms(&mut self) -> Result<(), Self::Fail>;

    /// Checks the invariants
    fn invariants(&mut self) -> Result<(), Self::Fail>;

    /// Checks the `PROPERTY`'s initial predicates
    fn initial_properties(&mut self) -> Result<(), Self::Fail>;
}

/// An engine's checks on one successor `s -> t`, which [`walk_successor`] calls in a mode's
/// order
pub trait SuccChecks {
    /// A check's failure, which stops the walk
    type Fail;

    /// Whether the CONSTRAINT keeps `t`
    fn constraint(&mut self) -> Result<bool, Self::Fail>;

    /// Whether the ACTION_CONSTRAINT keeps `s -> t`
    fn action_constraint(&mut self) -> Result<bool, Self::Fail>;

    /// Puts `t` in the fingerprint set, giving whether it was there already
    fn seen(&mut self) -> Result<bool, Self::Fail>;

    /// Checks the invariants on `t`
    fn invariants(&mut self) -> Result<(), Self::Fail>;

    /// Checks the `[][A]_v` conjuncts on `s -> t`
    fn action_properties(&mut self) -> Result<(), Self::Fail>;
}

/// Where a walk stands as it runs a state's steps
#[derive(Clone, Copy)]
struct Standing {
    pruned: bool,
    seen: bool,
}

impl Fate {
    /// Whether a check with this role runs on a state of this fate
    pub const fn runs(self, role: StepRole) -> bool {
        Standing {
            pruned: matches!(self, Self::Pruned),
            seen: matches!(self, Self::Seen),
        }
        .runs(role)
    }
}

impl Standing {
    const fn runs(self, role: StepRole) -> bool {
        match role {
            StepRole::Prune | StepRole::Every => true,
            StepRole::PruneKept | StepRole::Seen => !self.pruned,
            StepRole::New => !self.pruned && !self.seen,
            StepRole::Unseen => !self.seen,
        }
    }

    const fn fate(self) -> Fate {
        match (self.pruned, self.seen) {
            (true, _) => Fate::Pruned,
            (false, true) => Fate::Seen,
            (false, false) => Fate::Kept,
        }
    }
}

/// Runs `checks` on an initial state in `mode`'s order, as TLC does: a state the CONSTRAINT
/// prunes still has its invariants and initial properties checked, and one already seen has
/// neither. Gives what became of the state, or the first failure with the step it failed in
pub fn walk_init<C: InitChecks>(
    mode: CheckMode,
    checks: &mut C,
) -> Result<Fate, (InitStep, C::Fail)> {
    let mut at = Standing {
        pruned: false,
        seen: false,
    };
    for &step in mode.init_order() {
        if !at.runs(step.role()) {
            continue;
        }
        let r = match step {
            InitStep::Constraint => checks.constraint().map(|keep| at.pruned |= !keep),
            InitStep::Seen => checks.seen().map(|seen| at.seen = seen),
            InitStep::TemporalInitAtoms => checks.temporal_init_atoms(),
            InitStep::Invariant => checks.invariants(),
            InitStep::InitialProperty => checks.initial_properties(),
        };
        r.map_err(|f| (step, f))?;
    }
    Ok(at.fate())
}

/// Runs `checks` on a successor in `mode`'s order, as TLC does: the ACTION_CONSTRAINT runs
/// only where the CONSTRAINT keeps the successor, a pruned successor still has its invariants
/// and `[][A]_v` conjuncts checked, and a seen one only its `[][A]_v` conjuncts. Gives what
/// became of the successor, or the first failure with the step it failed in
pub fn walk_successor<C: SuccChecks>(
    mode: CheckMode,
    checks: &mut C,
) -> Result<Fate, (SuccStep, C::Fail)> {
    let mut at = Standing {
        pruned: false,
        seen: false,
    };
    for &step in mode.succ_order() {
        if !at.runs(step.role()) {
            continue;
        }
        let r = match step {
            SuccStep::Constraint => checks.constraint().map(|keep| at.pruned |= !keep),
            SuccStep::ActionConstraint => checks.action_constraint().map(|keep| at.pruned |= !keep),
            SuccStep::Seen => checks.seen().map(|seen| at.seen = seen),
            SuccStep::Invariant => checks.invariants(),
            SuccStep::ActionProperty => checks.action_properties(),
        };
        r.map_err(|f| (step, f))?;
    }
    Ok(at.fate())
}

/// How many of a state's invariants a check evaluates, in the cfg's order
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InvariantScan {
    /// Up to the first that fails
    FirstFailure,
    /// Every one, past any that is false, up to the first whose evaluation raises an error or
    /// gives a value outside the state encoding
    AllUntilFatal,
}

/// Whether TLC's first error stops the run (`AbstractChecker.setErrState`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorLatch {
    /// The first error is the run's, and later ones are not recorded
    LatchFirst,
    /// Under `-continue` no error latches, so a later error recorded for the same failure,
    /// such as the one `ModelChecker.doNextFailed` records for an exception
    /// `doNextEvalFailed` rethrew, gives the exit code
    LastRaiseWins,
}

/// Which failure sets the exit code of a run that goes on past failures
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContinueExitPolicy {
    /// TLC's own (`warpspec tlc -continue`): the deadlock or error that stopped the run, else
    /// 0 past any number of invariant violations, under [`ErrorLatch::LastRaiseWins`]
    TlcLastRaise,
    /// warpspec's report (`warpspec check --continue`): the highest-ranked failure the run
    /// found, so a run with a violation never exits 0
    RankedPrimary,
}

/// Whether and how a mode replays the state it was expanding when an error stopped it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayRule {
    /// No replay
    Off,
    /// The state is expanded again with TLC's stop cleared, so the first check that fails in
    /// the replay, false or raising, records its own code as the search's checks do, and
    /// that code gives the exit whatever class an error had ([`recorded_replay_exit`]). The
    /// replay ends there: the check returns, or the error it throws is printed and dropped
    Recorded,
    /// The state is expanded again, and the first error the replay throws gives the exit
    Override {
        /// What a check that is false, rather than raising, does to the replay
        on_false: ReplayFalse,
    },
}

impl ReplayRule {
    /// Whether the exit the replay gives depends on the Java class of the error it threw,
    /// which a run must then tell before it reports
    pub const fn reads_class(self) -> bool {
        match self {
            Self::Override { .. } => true,
            Self::Recorded | Self::Off => false,
        }
    }
}

/// What a false invariant or `[][A]_v` conjunct does to TLC's replay
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayFalse {
    /// It ends the replay ([`ReplayOutcome::Violated`]), which gives no exit of its own where
    /// `setErrState` is latched ([`ReplayRule::Override`]) and its violation's under
    /// [`ReplayRule::Recorded`]
    Ends,
    /// Under `-continue` it is reported and the replay goes on to the next successor
    PassesOver,
}

/// The error that stopped a search while it expanded a state, which decides where TLC's
/// replay of that state starts to differ from the search
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DoNextError {
    /// An invariant raised on a successor both constraints keep. The search put that successor
    /// in the fingerprint set before checking it, so the replay finds it seen, skips its
    /// invariants and goes on to the successors after it: one of them may raise first
    KeptInvariant,
    /// An invariant raised on a successor a constraint pruned, which is never put
    PrunedInvariant,
    /// A `[][A]_v` conjunct raised, which TLC checks on every successor, a seen one too
    ActionProperty,
    /// Computing a successor raised, or a CONSTRAINT or ACTION_CONSTRAINT on one raised or
    /// gave no Boolean
    Next,
}

impl DoNextError {
    /// Exit for a step that raised while computing Next or checking an action property
    /// BFS verifies that replay raises the same error, but DFID records what replay
    /// actually found, even if a register write changed the step
    pub const fn step_exit(
        self,
        mode: CheckMode,
        stack: KeepCallStack,
        kind: RaisedKind,
    ) -> Option<u8> {
        if !self.replay_meets_it_again() {
            return None;
        }
        match (mode.replay_rule(), stack) {
            (ReplayRule::Override { .. }, KeepCallStack::Cleared) => Some(self.recorded_exit(kind)),
            (ReplayRule::Override { .. }, KeepCallStack::Kept) => match kind {
                RaisedKind::Undefined => Some(75),
                _ => replay_exit(kind),
            },
            (ReplayRule::Recorded, KeepCallStack::Recorded(replay)) => {
                Some(recorded_replay_exit(replay, self.step_code()))
            }
            (ReplayRule::Off, KeepCallStack::Kept | KeepCallStack::Cleared) => {
                Some(self.step_code())
            }
            (ReplayRule::Recorded, KeepCallStack::Kept | KeepCallStack::Cleared)
            | (ReplayRule::Off | ReplayRule::Override { .. }, KeepCallStack::Recorded(_)) => None,
        }
    }

    /// Exit for the original step where the exception class does not decide it
    const fn step_code(self) -> u8 {
        match self {
            Self::Next => 255,
            Self::ActionProperty => 13,
            Self::PrunedInvariant | Self::KeptInvariant => 76,
        }
    }

    /// The exit for the code TLC records for this error of class `kind` (`setErrState`), which
    /// is the run's exit where no replay overrides it ([`KeepCallStack::Cleared`]): EC 2111
    /// (76) for an invariant's and EC 2113 (13) for a `[][A]_v` conjunct's, whatever raised
    /// them (`Worker.doNextCheckInvariants` and `doNextCheckImplied` hand those codes to
    /// `doNextEvalFailed`), and for an error computing a successor or in a constraint,
    /// `ModelChecker.doNextFailed`'s: a false Assert's EC 2132 (14), else EC 1000 or a
    /// standard module's own code (255)
    pub const fn recorded_exit(self, kind: RaisedKind) -> u8 {
        match (self, kind) {
            (Self::Next, RaisedKind::Assert) => 14,
            _ => self.step_code(),
        }
    }

    /// Whether a breadth-first replay must meet this error before anything else can raise
    /// Each successor before the failing one passed its checks already, and the replay
    /// checks the same ones against a fingerprint set that only grew, so only an error the
    /// replay skips can let a later successor's raise decide the exit
    pub const fn replay_meets_it_again(self) -> bool {
        match self {
            Self::KeptInvariant => false,
            Self::PrunedInvariant | Self::ActionProperty | Self::Next => true,
        }
    }
}

/// Which check TLC's replay found false, which ended it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ViolatedCheck {
    /// An invariant on a successor not yet seen, or on one a constraint prunes (EC 2110)
    Invariant,
    /// A `[][A]_v` conjunct on a step to any successor (EC 2112)
    ActionProperty,
}

impl ViolatedCheck {
    /// The name the runner's JSON report gives this check
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::ActionProperty => "action_property",
        }
    }

    /// Parses [`Self::as_wire`]
    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "invariant" => Some(Self::Invariant),
            "action_property" => Some(Self::ActionProperty),
            _ => None,
        }
    }
}

/// Which check raised the error that ended TLC's replay
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayCheck {
    /// An invariant on a successor not yet seen that both constraints keep
    Invariant,
    /// An invariant on a successor a constraint prunes
    PrunedInvariant,
    /// A `[][A]_v` conjunct on a step to any successor
    ActionProperty,
    /// Computing a later successor
    Next,
}

impl ReplayCheck {
    /// The name the runner's JSON report gives this check
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::PrunedInvariant => "pruned_invariant",
            Self::ActionProperty => "action_property",
            Self::Next => "next",
        }
    }

    /// Parses [`Self::as_wire`]
    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "invariant" => Some(Self::Invariant),
            "pruned_invariant" => Some(Self::PrunedInvariant),
            "action_property" => Some(Self::ActionProperty),
            "next" => Some(Self::Next),
            _ => None,
        }
    }
}

/// How the checker handled replay after an error while expanding a state
///
/// In breadth-first search, TLC's `keepCallStack` decides whether TLC replays the state
/// where expansion failed. `Worker.run` calls
/// `doNextCheckLiveness` on the state whatever stopped its successors (offset 182, past the
/// handler at 128 that records an error computing them), and so runs `LiveCheck.addNextState`
/// over the successors it put in its `SetOfStates` so far (`Worker.isSeenState`, before their
/// invariants) and the stuttering step. An error there clears `keepCallStack` (offset 164)
/// before `Assert.fail` rethrows it, so `ModelChecker.modelCheckImpl` skips its replay (988)
/// and `AbstractChecker.runTLC` returns the code the stop recorded (165-187):
/// [`DoNextError::recorded_exit`]. Only a stop that recorded its error with `keepCallStack`
/// set has a replay to skip: a violation, a deadlock and a successor Next left incomplete
/// record their exit whatever the liveness step does
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum KeepCallStack {
    /// The flag stands, so TLC replays the state ([`CheckMode::replay_rule`]): the run checks
    /// no temporal PROPERTY, or the liveness step raised nothing
    #[default]
    Kept,
    /// The liveness step on the state raised an error, so TLC replays nothing
    Cleared,
    /// DFID clears the error latch, so its next iteration can record a different failure
    Recorded(ReplayOutcome),
}

impl KeepCallStack {
    /// The name the runner's JSON gives a cleared flag; a kept one is left out
    pub const CLEARED_WIRE: &'static str = "cleared";

    /// Parses the runner's `keep_call_stack` field, absent for a kept flag
    pub fn from_wire(s: Option<&str>) -> Option<Self> {
        match s {
            None => Some(Self::Kept),
            Some(Self::CLEARED_WIRE) => Some(Self::Cleared),
            Some(_) => None,
        }
    }
}

/// What ended TLC's replay of the state an error stopped the search on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayOutcome {
    /// The replay ran through every successor and no check failed, so the error's own exit
    /// stands
    Quiet,
    /// TLC ran no replay, so the error's own exit stands: its liveness step on the state
    /// raised first ([`KeepCallStack::Cleared`]), or a depth-first search stopped in its last
    /// level, whose loop ends before the replay
    Skipped,
    /// DFID found no successors with deadlock checking enabled (EC 2114)
    Deadlock,
    /// The replay ended at this check, which was false
    Violated(ViolatedCheck),
    /// The replay threw an error at `check` first, of class `kind` where the run tells it
    Raised {
        check: ReplayCheck,
        kind: Option<RaisedKind>,
    },
}

/// TLC's exit for an error its replay threw: a core evaluation error reaches the replay as a
/// `FingerprintException` (EC 2147, exit 75), a standard module's `EvalException` and a
/// false `Assert` (EC 2132) with their own codes (255 and 14). `None` for an undefined name,
/// whose exit there no run has shown
pub const fn replay_exit(kind: RaisedKind) -> Option<u8> {
    match kind {
        RaisedKind::Core => Some(75),
        RaisedKind::Module => Some(255),
        RaisedKind::Assert => Some(14),
        RaisedKind::Undefined | RaisedKind::Unknown => None,
    }
}

/// TLC's exit where the first check that failed in a replay under [`ReplayRule::Recorded`]
/// recorded its code, `stands` where none did. `DFIDModelChecker.doNext` records EC 2110
/// (12) for a false invariant and EC 2111 (76) for one that raised, on a successor it had not
/// seen or one a constraint prunes, EC 2112 or 2113 (13) for a false or raising `[][A]_v`
/// conjunct, and EC 1000 (255) for any `Throwable` computing a successor or its constraints,
/// a false `Assert` too, so the class of an error never matters. An enabled deadlock check
/// records EC 2114 (11) if replay generated no successors
pub const fn recorded_replay_exit(replay: ReplayOutcome, stands: u8) -> u8 {
    match replay {
        ReplayOutcome::Quiet | ReplayOutcome::Skipped => stands,
        ReplayOutcome::Deadlock => 11,
        ReplayOutcome::Violated(ViolatedCheck::Invariant) => 12,
        ReplayOutcome::Violated(ViolatedCheck::ActionProperty) => 13,
        ReplayOutcome::Raised { check, .. } => match check {
            ReplayCheck::Invariant => DoNextError::KeptInvariant.step_code(),
            ReplayCheck::PrunedInvariant => DoNextError::PrunedInvariant.step_code(),
            ReplayCheck::ActionProperty => DoNextError::ActionProperty.step_code(),
            ReplayCheck::Next => DoNextError::Next.step_code(),
        },
    }
}

/// TLC's exit for a run whose search stopped where an invariant raised on a successor both
/// constraints keep ([`DoNextError::KeptInvariant`]), in `mode`. `own` is the class of that
/// error, which only `-continue` reads: `ModelChecker.doNextEvalFailed` records EC 2111 (76)
/// and rethrows, and `doNextFailed` records the exception again, which only takes where no
/// error latches, with 14 for a false `Assert` and 255 for any other. Then the replay, where
/// the mode lets it, replaces either: under breadth-first search its first raise by its
/// class, under `-dfid` its first failed check by the code it records. `None` where the exit
/// is not known: a class the caller could not tell where the mode reads it, or an undefined
/// name raised in a breadth-first replay
pub const fn later_invariant_error_exit(
    mode: CheckMode,
    own: Option<RaisedKind>,
    replay: ReplayOutcome,
) -> Option<u8> {
    let stands = match mode.error_latch() {
        ErrorLatch::LatchFirst => Some(DoNextError::KeptInvariant.step_code()),
        ErrorLatch::LastRaiseWins => match own {
            Some(RaisedKind::Assert) => Some(14),
            Some(
                RaisedKind::Core | RaisedKind::Module | RaisedKind::Undefined | RaisedKind::Unknown,
            ) => Some(255),
            None => None,
        },
    };
    match (mode.replay_rule(), replay) {
        (
            ReplayRule::Override { .. },
            ReplayOutcome::Raised {
                kind: Some(kind), ..
            },
        ) => replay_exit(kind),
        (
            ReplayRule::Override { .. },
            ReplayOutcome::Raised { kind: None, .. } | ReplayOutcome::Deadlock,
        ) => None,
        (
            ReplayRule::Override { .. },
            ReplayOutcome::Quiet | ReplayOutcome::Skipped | ReplayOutcome::Violated(_),
        )
        | (ReplayRule::Off, _) => stands,
        (ReplayRule::Recorded, _) => match stands {
            Some(stands) => Some(recorded_replay_exit(replay, stands)),
            None => None,
        },
    }
}

/// How a failure was raised in a check on a pruned state, decoded from the check's flags
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrunedRaise {
    /// An error TLC raises (`INV_EVAL_ERROR` alone)
    Eval,
    /// A false `Assert` (`INV_EVAL_ERROR | INV_OVERFLOW`)
    Assert,
    /// A value outside the state encoding, or a typed compiled trap (`INV_OVERFLOW` alone)
    Overflow(Option<TrapReason>),
}

impl PrunedRaise {
    /// The fault cause this raise names
    pub const fn cause(self) -> FaultCause {
        match self {
            Self::Eval => FaultCause::EvalError,
            Self::Assert => FaultCause::AssertFalse,
            Self::Overflow(None) => FaultCause::EncodingLimit,
            Self::Overflow(Some(reason)) => FaultCause::Trap(reason),
        }
    }
}

/// A check that failed on a state the CONSTRAINT or ACTION_CONSTRAINT pruned, decoded from
/// its nonzero code (a successor's `SUCC_PRUNED` code or an entry of `INIT_PRUNED`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrunedCheck {
    /// An `invariants_hold` code, with whether it is fatal: its evaluation raised an error
    /// or gave a value outside the encoding, which stops even `-continue`
    Invariant { code: u32, fatal: bool },
    /// A `PROPERTY` conjunct, by index into the model's action properties for a successor
    /// or its initial properties for an initial state; `error` says how evaluating it raised
    /// when it raised rather than gave FALSE
    Property {
        index: usize,
        error: Option<PrunedRaise>,
    },
    /// The slot cut a sequence short at its capacity, so the pruned state holds no value to
    /// check
    Truncated,
}

impl PrunedCheck {
    /// Decodes `code` with the ABI's flags, `None` for 0 or a code no model gives
    pub const fn from_code(code: u32) -> Option<Self> {
        match decode_pruned_code(code) {
            None => None,
            Some(DecodedPrunedCode::Truncated) => Some(Self::Truncated),
            Some(DecodedPrunedCode::Invariant(inv)) => Some(Self::Invariant {
                code,
                fatal: !matches!(inv.kind, InvFailureKind::Violated),
            }),
            Some(DecodedPrunedCode::Property {
                index,
                eval_error,
                overflow,
                trap,
            }) => Some(Self::Property {
                index,
                error: match (eval_error, overflow) {
                    (true, true) => Some(PrunedRaise::Assert),
                    (true, false) => Some(PrunedRaise::Eval),
                    (false, true) => Some(PrunedRaise::Overflow(trap)),
                    (false, false) => None,
                },
            }),
        }
    }

    /// Decodes `code`, a failure code a model gave
    ///
    /// # Panics
    /// When `code` is 0 or no model gives it, which a model's codes never are
    pub const fn parse(code: u32) -> Self {
        match Self::from_code(code) {
            Some(c) => c,
            None => panic!("invalid pruned-state failure code"),
        }
    }

    /// The invariant code, or 0 for anything else
    pub const fn invariant_code(self) -> u32 {
        match self {
            Self::Invariant { code, .. } => code,
            Self::Property { .. } | Self::Truncated => 0,
        }
    }

    /// Whether this failure stops a simulation's step: an invariant's or a truncation always,
    /// a `PROPERTY` conjunct's only where the run checks `PROPERTY`s (`props`)
    pub const fn stops_simulation(self, props: bool) -> bool {
        match self {
            Self::Invariant { .. } | Self::Truncated => true,
            Self::Property { .. } => props,
        }
    }
}

/// Whether a nonzero `invariants_hold` code is fatal: its evaluation raised an error or gave
/// a value outside the encoding, rather than the invariant being false
pub const fn is_fatal_invariant(code: u32) -> bool {
    code != 0 && code & (INV_EVAL_ERROR | INV_OVERFLOW) != 0
}

/// Whether a nonzero `invariants_hold` code is a plain violation, decoding none other
pub const fn is_violation(code: u32) -> bool {
    matches!(
        decode_inv_code(code),
        Some(d) if matches!(d.kind, InvFailureKind::Violated)
    )
}

/// Outcome of checking a state's initial-state `PROPERTY` conjuncts in cfg order against the
/// `bits` and 1-based error code `err` returned by `live_state`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitPropCheck {
    /// Every initial-state conjunct evaluated to true.
    Holds,
    /// Conjunct `k` evaluated to false before any earlier error.
    Violated(usize),
    /// Evaluating an initial-state conjunct raised an error at 1-based atom code `err`, or an
    /// earlier atom erred before this conjunct could be evaluated.
    Error(u32),
}

/// Checks `init_props` in cfg order using `live_state`'s output `bits` and 1-based error code
/// `err`, for a model whose `live_state` evaluates state atoms in ascending index order and
/// stops at the first error `err`, so an atom `a` was evaluated without error iff
/// `err == 0 || a + 1 < err`.
#[inline]
pub fn check_init_props<T>(init_props: &[(T, u32)], bits: &[u64], err: u32) -> InitPropCheck {
    for (k, &(_, a)) in init_props.iter().enumerate() {
        if err != 0 && a + 1 >= err {
            return InitPropCheck::Error(err);
        }
        let holds = bits
            .get((a / 64) as usize)
            .is_some_and(|w| (w >> (a % 64)) & 1 != 0);
        if !holds {
            return InitPropCheck::Violated(k);
        }
    }
    InitPropCheck::Holds
}

#[cfg(test)]
mod tests {
    use std::vec::Vec;

    use super::*;
    use crate::packed::{PRUNED_PROPERTY, PRUNED_TRUNCATED};

    #[test]
    fn a_level_reduction_is_not_an_ordered_stop() {
        use crate::{ERR_DEADLOCK, ERR_INVARIANT, ERR_TABLE_FULL};
        let level = LevelEvidence {
            errors: ERR_INVARIANT,
            initial: false,
            reduced: false,
            ambiguous_invariant: true,
        };
        assert_eq!(level.settlement(false, false), Settlement::Trace);
        let mixed = LevelEvidence {
            errors: ERR_INVARIANT | ERR_DEADLOCK,
            ..level
        };
        assert_eq!(mixed.settlement(false, false), Settlement::Ordered);
        let full = LevelEvidence {
            errors: ERR_INVARIANT | ERR_TABLE_FULL,
            ..level
        };
        assert_eq!(full.settlement(true, true), Settlement::Incomplete);
        assert_eq!(
            Settlement::Ordered.resolve(ReplayMatch::NoFailure, true),
            Resolution::Disagreement
        );
        assert_eq!(
            Settlement::Proven.resolve(ReplayMatch::NoFailure, true),
            Resolution::Parallel
        );
        assert_eq!(
            Settlement::Incomplete.resolve(ReplayMatch::OtherFailure, false),
            Resolution::Ordered
        );
        assert_eq!(
            OtherSuccessor::before(4, Some((2, 7)), Some(2)),
            Some(OtherSuccessor::Pruned(2, 7))
        );
        assert_eq!(
            OtherSuccessor::before(4, Some((2, 7)), Some(1)),
            Some(OtherSuccessor::Failed(1))
        );
        assert_eq!(
            DoNextError::Next.step_exit(CheckMode::Bfs, KeepCallStack::Kept, RaisedKind::Module),
            Some(255)
        );
    }

    /// Which step failed, and how the scripted checks answer
    #[derive(Default)]
    struct Script {
        keep: bool,
        keep_action: bool,
        seen: bool,
        fail: Option<&'static str>,
        calls: Vec<&'static str>,
    }

    impl Script {
        fn new() -> Self {
            Self {
                keep: true,
                keep_action: true,
                ..Default::default()
            }
        }

        fn call(&mut self, name: &'static str) -> Result<(), &'static str> {
            self.calls.push(name);
            match self.fail {
                Some(f) if f == name => Err(name),
                _ => Ok(()),
            }
        }
    }

    impl InitChecks for Script {
        type Fail = &'static str;
        fn constraint(&mut self) -> Result<bool, &'static str> {
            self.call("constraint").map(|()| self.keep)
        }
        fn seen(&mut self) -> Result<bool, &'static str> {
            self.call("seen").map(|()| self.seen)
        }
        fn temporal_init_atoms(&mut self) -> Result<(), &'static str> {
            self.call("atoms")
        }
        fn invariants(&mut self) -> Result<(), &'static str> {
            self.call("invariants")
        }
        fn initial_properties(&mut self) -> Result<(), &'static str> {
            self.call("properties")
        }
    }

    impl SuccChecks for Script {
        type Fail = &'static str;
        fn constraint(&mut self) -> Result<bool, &'static str> {
            self.call("constraint").map(|()| self.keep)
        }
        fn action_constraint(&mut self) -> Result<bool, &'static str> {
            self.call("action_constraint").map(|()| self.keep_action)
        }
        fn seen(&mut self) -> Result<bool, &'static str> {
            self.call("seen").map(|()| self.seen)
        }
        fn invariants(&mut self) -> Result<(), &'static str> {
            self.call("invariants")
        }
        fn action_properties(&mut self) -> Result<(), &'static str> {
            self.call("action_properties")
        }
    }

    #[test]
    fn search_modes_check_an_initial_state_after_its_constraint() {
        for mode in [CheckMode::Bfs, CheckMode::Dfid, CheckMode::Continue] {
            let mut s = Script::new();
            assert_eq!(walk_init(mode, &mut s), Ok(Fate::Kept));
            if mode == CheckMode::Dfid {
                assert_eq!(s.calls, ["constraint", "seen", "invariants", "properties"]);
                assert_eq!(mode.parent_order(), &[ParentStep::Deadlock]);
            } else {
                assert_eq!(
                    s.calls,
                    ["constraint", "seen", "atoms", "invariants", "properties"]
                );
            }
            assert!(mode.constraint_before_invariants());

            // a CONSTRAINT error stops before the invariants (TLC: exit 75)
            let mut s = Script {
                fail: Some("constraint"),
                ..Script::new()
            };
            assert_eq!(
                walk_init(mode, &mut s),
                Err((InitStep::Constraint, "constraint"))
            );
            assert_eq!(s.calls, ["constraint"]);

            // a pruned state is never put or given to the tableau, but is checked
            let mut s = Script {
                keep: false,
                ..Script::new()
            };
            assert_eq!(walk_init(mode, &mut s), Ok(Fate::Pruned));
            assert_eq!(s.calls, ["constraint", "invariants", "properties"]);

            // a seen state is checked no further
            let mut s = Script {
                seen: true,
                ..Script::new()
            };
            assert_eq!(walk_init(mode, &mut s), Ok(Fate::Seen));
            assert_eq!(s.calls, ["constraint", "seen"]);
        }
    }

    #[test]
    fn only_a_mode_with_a_constraint_step_orders_it_against_the_invariants() {
        for mode in CheckMode::ALL {
            let (before, after) = match mode {
                CheckMode::Bfs | CheckMode::Dfid | CheckMode::Continue => (true, false),
                CheckMode::Simulate | CheckMode::Generate => (false, true),
                // conform filters candidates by the CONSTRAINT before any check
                CheckMode::Conform => (false, false),
            };
            assert_eq!(mode.constraint_before_invariants(), before, "{mode:?}");
            assert_eq!(mode.invariants_before_constraint(), after, "{mode:?}");
        }
    }

    #[test]
    fn simulation_checks_an_initial_states_invariants_before_its_constraint() {
        for mode in [CheckMode::Simulate, CheckMode::Generate] {
            let mut s = Script {
                fail: Some("invariants"),
                ..Script::new()
            };
            assert_eq!(
                walk_init(mode, &mut s),
                Err((InitStep::Invariant, "invariants"))
            );
            assert_eq!(s.calls, ["invariants"]);
            assert!(!mode.constraint_before_invariants());

            let mut s = Script {
                keep: false,
                ..Script::new()
            };
            assert_eq!(walk_init(mode, &mut s), Ok(Fate::Pruned));
            assert_eq!(s.calls, ["invariants", "properties", "constraint"]);
        }
    }

    #[test]
    fn search_modes_check_a_successor_after_both_constraints_and_the_seen_set() {
        for mode in [CheckMode::Bfs, CheckMode::Dfid, CheckMode::Continue] {
            let mut s = Script::new();
            assert_eq!(walk_successor(mode, &mut s), Ok(Fate::Kept));
            assert_eq!(
                s.calls,
                [
                    "constraint",
                    "action_constraint",
                    "seen",
                    "invariants",
                    "action_properties"
                ]
            );
            assert!(!mode.invariants_before_constraint());

            // the ACTION_CONSTRAINT runs only when the CONSTRAINT keeps the successor
            let mut s = Script {
                keep: false,
                ..Script::new()
            };
            assert_eq!(walk_successor(mode, &mut s), Ok(Fate::Pruned));
            assert_eq!(s.calls, ["constraint", "invariants", "action_properties"]);

            let mut s = Script {
                keep_action: false,
                ..Script::new()
            };
            assert_eq!(walk_successor(mode, &mut s), Ok(Fate::Pruned));
            assert_eq!(
                s.calls,
                [
                    "constraint",
                    "action_constraint",
                    "invariants",
                    "action_properties"
                ]
            );

            // a seen successor still has its [][A]_v conjuncts checked
            let mut s = Script {
                seen: true,
                ..Script::new()
            };
            assert_eq!(walk_successor(mode, &mut s), Ok(Fate::Seen));
            assert_eq!(
                s.calls,
                [
                    "constraint",
                    "action_constraint",
                    "seen",
                    "action_properties"
                ]
            );
        }
    }

    #[test]
    fn simulation_checks_a_successor_before_its_constraints() {
        for mode in [CheckMode::Simulate, CheckMode::Generate] {
            let mut s = Script::new();
            assert_eq!(walk_successor(mode, &mut s), Ok(Fate::Kept));
            assert_eq!(
                s.calls,
                [
                    "invariants",
                    "action_properties",
                    "constraint",
                    "action_constraint"
                ]
            );
            assert!(mode.invariants_before_constraint());

            let mut s = Script {
                fail: Some("action_properties"),
                ..Script::new()
            };
            assert_eq!(
                walk_successor(mode, &mut s),
                Err((SuccStep::ActionProperty, "action_properties"))
            );
            assert_eq!(s.calls, ["invariants", "action_properties"]);
        }
    }

    #[test]
    fn every_mode_takes_each_step_at_most_once() {
        for mode in CheckMode::ALL {
            let init = mode.init_order();
            for (i, a) in init.iter().enumerate() {
                assert!(!init[i + 1..].contains(a), "{mode:?} {a:?}");
            }
            let succ = mode.succ_order();
            for (i, a) in succ.iter().enumerate() {
                assert!(!succ[i + 1..].contains(a), "{mode:?} {a:?}");
            }
            // the seen set follows both constraints wherever it is consulted
            if let Some(seen) = succ.iter().position(|s| *s == SuccStep::Seen) {
                assert!(succ[..seen].contains(&SuccStep::Constraint));
                assert!(succ[..seen].contains(&SuccStep::ActionConstraint));
            }
        }
    }

    #[test]
    fn continue_scans_every_invariant_of_an_initial_state_only() {
        assert_eq!(
            CheckMode::Continue.invariant_scan(true),
            InvariantScan::AllUntilFatal
        );
        assert_eq!(
            CheckMode::Continue.invariant_scan(false),
            InvariantScan::FirstFailure
        );
        for mode in CheckMode::ALL {
            if mode != CheckMode::Continue {
                assert_eq!(mode.invariant_scan(true), InvariantScan::FirstFailure);
                assert_eq!(mode.error_latch(), ErrorLatch::LatchFirst);
            }
        }
        assert_eq!(CheckMode::Continue.error_latch(), ErrorLatch::LastRaiseWins);
    }

    #[test]
    fn the_replay_overrides_the_exit_as_tlc_does_in_each_mode() {
        use RaisedKind::{Assert, Core, Module};
        use ReplayCheck::{ActionProperty, Invariant, Next, PrunedInvariant};
        let raised = |check, kind| ReplayOutcome::Raised {
            check,
            kind: Some(kind),
        };
        let exit = later_invariant_error_exit;
        // TLC 2026.11.28, `-workers 1`: x = 0 steps to x = 1, whose invariant raises `own`,
        // then to its sibling x = 2, which raises in the replay
        for mode in [CheckMode::Bfs, CheckMode::Continue] {
            // R1 to R4: the sibling's class decides, whatever the first error's
            assert_eq!(exit(mode, Some(Module), raised(Invariant, Core)), Some(75));
            assert_eq!(exit(mode, Some(Core), raised(Invariant, Module)), Some(255));
            assert_eq!(exit(mode, Some(Assert), raised(Invariant, Core)), Some(75));
            assert_eq!(exit(mode, Some(Core), raised(Invariant, Assert)), Some(14));
            // a pruned sibling, a sibling's `[][A]_v` and a later successor's Next raise too
            assert_eq!(
                exit(mode, Some(Core), raised(PrunedInvariant, Module)),
                Some(255)
            );
            assert_eq!(
                exit(mode, Some(Core), raised(ActionProperty, Module)),
                Some(255)
            );
            assert_eq!(exit(mode, Some(Module), raised(Next, Core)), Some(75));
            assert_eq!(exit(mode, Some(Module), raised(Next, Assert)), Some(14));
        }
        // with a quiet replay, BFS keeps EC 2111, and -continue the class of the error itself
        assert_eq!(exit(CheckMode::Bfs, None, ReplayOutcome::Quiet), Some(76));
        assert_eq!(
            exit(CheckMode::Bfs, Some(Assert), ReplayOutcome::Quiet),
            Some(76)
        );
        assert_eq!(
            exit(CheckMode::Continue, Some(Assert), ReplayOutcome::Quiet),
            Some(14)
        );
        assert_eq!(
            exit(CheckMode::Continue, Some(Core), ReplayOutcome::Quiet),
            Some(255)
        );
        assert_eq!(
            exit(CheckMode::Continue, Some(Module), ReplayOutcome::Quiet),
            Some(255)
        );
        assert_eq!(exit(CheckMode::Continue, None, ReplayOutcome::Quiet), None);
        // a breadth-first replay that ends at a false check records nothing, and one whose
        // class no run told has no known exit
        for violated in [ViolatedCheck::Invariant, ViolatedCheck::ActionProperty] {
            assert_eq!(
                exit(CheckMode::Bfs, None, ReplayOutcome::Violated(violated)),
                Some(76)
            );
        }
        let unclassed = |check| ReplayOutcome::Raised { check, kind: None };
        assert_eq!(exit(CheckMode::Bfs, None, unclassed(Next)), None);
        assert!(CheckMode::Bfs.replay_rule().reads_class());
        // an undefined name's exit in the replay is unknown, and the simulator replays
        // nothing, so its EC 2111 stands
        assert_eq!(
            exit(
                CheckMode::Bfs,
                None,
                raised(Invariant, RaisedKind::Undefined)
            ),
            None
        );
        for mode in [CheckMode::Simulate, CheckMode::Generate, CheckMode::Conform] {
            assert_eq!(mode.replay_rule(), ReplayRule::Off);
            assert_eq!(exit(mode, Some(Core), raised(Invariant, Module)), Some(76));
        }
        // a false check ends the replay only where errors latch
        assert_eq!(
            CheckMode::Bfs.replay_rule(),
            ReplayRule::Override {
                on_false: ReplayFalse::Ends
            }
        );
        assert_eq!(
            CheckMode::Continue.replay_rule(),
            ReplayRule::Override {
                on_false: ReplayFalse::PassesOver
            }
        );
        // only a kept successor's invariant is skipped by the replay
        assert!(!DoNextError::KeptInvariant.replay_meets_it_again());
        for e in [
            DoNextError::PrunedInvariant,
            DoNextError::ActionProperty,
            DoNextError::Next,
        ] {
            assert!(e.replay_meets_it_again());
        }
        for c in [Invariant, PrunedInvariant, ActionProperty, Next] {
            assert_eq!(ReplayCheck::from_wire(c.as_wire()), Some(c));
        }
    }

    #[test]
    fn a_dfid_replay_records_its_first_failed_check_whatever_its_class() {
        use ReplayCheck::{ActionProperty, Invariant, Next, PrunedInvariant};
        let exit = |replay| later_invariant_error_exit(CheckMode::Dfid, None, replay);
        assert_eq!(CheckMode::Dfid.replay_rule(), ReplayRule::Recorded);
        assert!(!CheckMode::Dfid.replay_rule().reads_class());
        // TLC 2026.11.28, `-workers 1 -dfid 3`: x = 0 steps to x = 1, whose invariant raises,
        // then the replay meets its sibling x = 2 or a later action
        assert_eq!(exit(ReplayOutcome::Quiet), Some(76));
        // `-dfid 2` stops in its last level, which runs no replay
        assert_eq!(exit(ReplayOutcome::Skipped), Some(76));
        assert_eq!(exit(ReplayOutcome::Deadlock), Some(11));
        // a false invariant on the sibling, kept or pruned
        assert_eq!(
            exit(ReplayOutcome::Violated(ViolatedCheck::Invariant)),
            Some(12)
        );
        // a false `[][A]_v` conjunct on the step to it, and one that raises
        assert_eq!(
            exit(ReplayOutcome::Violated(ViolatedCheck::ActionProperty)),
            Some(13)
        );
        for kind in [
            None,
            Some(RaisedKind::Core),
            Some(RaisedKind::Module),
            Some(RaisedKind::Assert),
            Some(RaisedKind::Undefined),
        ] {
            // the sibling's invariant raises EC 2111 again, whatever its class
            for check in [Invariant, PrunedInvariant] {
                assert_eq!(exit(ReplayOutcome::Raised { check, kind }), Some(76));
            }
            assert_eq!(
                exit(ReplayOutcome::Raised {
                    check: ActionProperty,
                    kind
                }),
                Some(13)
            );
            // a later action that raises is EC 1000, a false `Assert` too
            assert_eq!(exit(ReplayOutcome::Raised { check: Next, kind }), Some(255));
        }
        for c in [ViolatedCheck::Invariant, ViolatedCheck::ActionProperty] {
            assert_eq!(ViolatedCheck::from_wire(c.as_wire()), Some(c));
        }
    }

    #[test]
    fn a_liveness_error_on_the_stopped_state_leaves_the_recorded_exit() {
        use RaisedKind::{Assert, Core, Module, Undefined};
        // TLC 2026.11.28, `-workers 1`, with a WF whose ENABLED raises on the state the search
        // stopped expanding: the replay never runs, and each stop exits with its own code
        let recorded = DoNextError::recorded_exit;
        // `CASE` with no arm in Next, an undefined prime, a CONSTRAINT's error or no Boolean
        for kind in [Core, Undefined] {
            assert_eq!(recorded(DoNextError::Next, kind), 255);
        }
        assert_eq!(recorded(DoNextError::Next, Module), 255);
        assert_eq!(recorded(DoNextError::Next, Assert), 14);
        // a pruned successor's invariant raises: EC 2111, where the replay would give 75
        assert_eq!(recorded(DoNextError::PrunedInvariant, Core), 76);
        assert_eq!(recorded(DoNextError::KeptInvariant, Module), 76);
        // a `[][A]_v` conjunct raises: EC 2113, where the replay would give 75
        assert_eq!(recorded(DoNextError::ActionProperty, Core), 13);
        // a kept successor's invariant: the skipped replay overrides nothing
        let exit = later_invariant_error_exit;
        assert_eq!(exit(CheckMode::Bfs, None, ReplayOutcome::Skipped), Some(76));
        assert_eq!(
            exit(CheckMode::Continue, Some(Assert), ReplayOutcome::Skipped),
            Some(14)
        );
        assert_eq!(KeepCallStack::from_wire(None), Some(KeepCallStack::Kept));
        assert_eq!(
            KeepCallStack::from_wire(Some(KeepCallStack::CLEARED_WIRE)),
            Some(KeepCallStack::Cleared)
        );
        assert_eq!(KeepCallStack::from_wire(Some("kept")), None);
    }

    #[test]
    fn pruned_codes_decode_with_the_abis_flags() {
        assert_eq!(
            PrunedCheck::from_code(2),
            Some(PrunedCheck::Invariant {
                code: 2,
                fatal: false
            })
        );
        assert_eq!(
            PrunedCheck::parse(2 | INV_EVAL_ERROR),
            PrunedCheck::Invariant {
                code: 2 | INV_EVAL_ERROR,
                fatal: true
            }
        );
        assert_eq!(
            PrunedCheck::parse(PRUNED_PROPERTY | 1),
            PrunedCheck::Property {
                index: 0,
                error: None
            }
        );
        assert_eq!(
            PrunedCheck::parse(PRUNED_PROPERTY | INV_EVAL_ERROR | 2),
            PrunedCheck::Property {
                index: 1,
                error: Some(PrunedRaise::Eval)
            }
        );
        assert_eq!(
            PrunedCheck::parse(PRUNED_PROPERTY | INV_EVAL_ERROR | INV_OVERFLOW | 1),
            PrunedCheck::Property {
                index: 0,
                error: Some(PrunedRaise::Assert)
            }
        );
        assert_eq!(
            PrunedCheck::parse(PRUNED_PROPERTY | INV_OVERFLOW | 1),
            PrunedCheck::Property {
                index: 0,
                error: Some(PrunedRaise::Overflow(None))
            }
        );
        assert_eq!(
            PrunedCheck::parse(
                PRUNED_PROPERTY | INV_OVERFLOW | TrapReason::SetCharge.to_inv_bits() | 1
            ),
            PrunedCheck::Property {
                index: 0,
                error: Some(PrunedRaise::Overflow(Some(TrapReason::SetCharge)))
            }
        );
        assert_eq!(PrunedCheck::parse(PRUNED_TRUNCATED), PrunedCheck::Truncated);
        // contradictory flags and empty indices are no model's codes
        assert_eq!(PrunedCheck::from_code(0), None);
        assert_eq!(PrunedCheck::from_code(PRUNED_PROPERTY), None);
        assert_eq!(
            PrunedCheck::from_code(PRUNED_PROPERTY | PRUNED_TRUNCATED | 1),
            None
        );
        assert!(is_fatal_invariant(1 | INV_OVERFLOW));
        assert!(!is_fatal_invariant(3));
        assert!(is_violation(3));
        assert!(!is_violation(3 | INV_EVAL_ERROR));
    }
}
