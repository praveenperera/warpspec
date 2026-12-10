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
//! how many invariants a state's check evaluates ([`InvariantScan`]) and which failure a
//! `--continue` run exits with ([`ContinueExitPolicy`]).

use crate::fault::FaultCause;
use crate::packed::{
    DecodedPrunedCode, INV_EVAL_ERROR, INV_OVERFLOW, InvFailureKind, decode_inv_code,
    decode_pruned_code,
};

/// A TLC search mode whose check order this module gives
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
            // `getImpliedInits` (427). `DFIDModelChecker.doInit` takes the same steps
            // (`isInModel` 97, `FPIntSet.setStatus` 125, `addInitState` 180, invariants 216,
            // implied inits 303)
            Self::Bfs | Self::Continue | Self::Dfid => &[
                Constraint,
                Seen,
                TemporalInitAtoms,
                Invariant,
                InitialProperty,
            ],
            // `Simulator.simulate`: `isValid` over the invariants (offset 153), then
            // `isInModel` (251). The simulator neither puts the state in a fingerprint set nor
            // checks the PROPERTY's initial predicates
            Self::Simulate | Self::Generate => &[Invariant, Constraint],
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
            // `doNextCheckLiveness` (182); `DFIDModelChecker.doNext`: deadlock (EC 2114,
            // offset 1028), then `addNextState` (1120)
            Self::Bfs | Self::Continue | Self::Dfid => &[Deadlock, TemporalNextAtoms],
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

/// How a failure was raised in a check on a pruned state, decoded from the check's flags
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrunedRaise {
    /// An error TLC raises (`INV_EVAL_ERROR` alone)
    Eval,
    /// A false `Assert` (`INV_EVAL_ERROR | INV_OVERFLOW`)
    Assert,
    /// A value outside the state encoding, no error of TLC's (`INV_OVERFLOW` alone)
    Overflow,
}

impl PrunedRaise {
    /// The fault cause this raise names
    pub const fn cause(self) -> FaultCause {
        match self {
            Self::Eval => FaultCause::EvalError,
            Self::Assert => FaultCause::AssertFalse,
            Self::Overflow => FaultCause::EncodingLimit,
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
            }) => Some(Self::Property {
                index,
                error: match (eval_error, overflow) {
                    (true, true) => Some(PrunedRaise::Assert),
                    (true, false) => Some(PrunedRaise::Eval),
                    (false, true) => Some(PrunedRaise::Overflow),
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

#[cfg(test)]
mod tests {
    use std::vec::Vec;

    use super::*;
    use crate::packed::{PRUNED_PROPERTY, PRUNED_TRUNCATED};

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
            assert_eq!(
                s.calls,
                ["constraint", "seen", "atoms", "invariants", "properties"]
            );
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
            assert_eq!(s.calls, ["invariants", "constraint"]);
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
                error: Some(PrunedRaise::Overflow)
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
