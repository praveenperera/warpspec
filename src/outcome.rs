//! How a check ended, parsed once from the generator's and the runner's output into types
//! that the report and the exit code read

use std::path::PathBuf;
pub use warpspec_trace::gen_meta::IntError;

use crate::report::Mode;
use serde::ser::{SerializeMap, Serializer};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use warpspec_abi::RaisedKind;
pub use warpspec_abi::check_order::KeepCallStack;
use warpspec_abi::check_order::{
    CheckMode, ContinueExitPolicy, DoNextError, ReplayCheck, ReplayOutcome, ViolatedCheck,
    later_invariant_error_exit, replay_exit,
};
use warpspec_host::generated::{COMPOSED_SITE, INCOMPLETE_SITE};
pub use warpspec_trace::gen_meta::TemporalFailure;
use warpspec_trace::gen_meta::{GenFailure, GenHint, GenMeta, Site, SiteKind};

/// What TLC checks once the search is done, in this order: the command line's
/// postconditions (`-postcondition`), the cfg's `_POSSIBLE` predicates, then its
/// `POSTCONDITION`s
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum AfterKind {
    /// A `POSTCONDITION`, from the cfg or the command line
    Postcondition,
    /// A `_POSSIBLE` predicate, which fails when the search never witnessed it
    Possible,
}

impl AfterKind {
    /// The kind's name in `--json`'s `violation.kind` and `postcondition.checked[].kind`
    pub fn name(self) -> &'static str {
        match self {
            Self::Postcondition => "postcondition",
            Self::Possible => "possible",
        }
    }
}

/// The search's totals, as TLC reports them
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct Stats {
    pub distinct: u64,
    /// Every state Next generated, TLC's "states generated"
    pub generated: u64,
    pub depth: u64,
    /// What the runner measures besides the totals
    #[serde(flatten)]
    pub search: SearchStats,
    /// How far a `--dfid` search went, or `None` for a breadth-first search
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dfid: Option<DepthBound>,
}

/// What Init gave: the distinct initial states, and every state it generated, repeats and
/// the ones a CONSTRAINT pruned included, which TLC's summary tells apart when they differ
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InitTotals {
    pub distinct: u64,
    pub generated: u64,
}

impl InitTotals {
    /// `n` distinct initial states, as a search that counts no repeat apart reports them,
    /// which TLC's summary words as all distinct
    pub fn counted_once(n: u64) -> Self {
        Self {
            distinct: n,
            generated: n,
        }
    }

    fn write<M: SerializeMap>(&self, m: &mut M) -> Result<(), M::Error> {
        m.serialize_entry("init", &self.distinct)?;
        m.serialize_entry("init_generated", &self.generated)?;
        Ok(())
    }
}

/// Both Init counts, including when all states are distinct
impl Serialize for InitTotals {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut m = s.serialize_map(None)?;
        self.write(&mut m)?;
        m.end()
    }
}

/// The bound of a depth-first iterative deepening search
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct DepthBound {
    /// The most states a behavior it explored may have
    pub max_depth: u32,
    /// No state was left within the bound, so every reachable state was checked; otherwise
    /// states deeper than `max_depth` went unexplored
    pub complete: bool,
    /// The model checks deadlock, which the search does in the states before the bound
    pub deadlock: bool,
}

/// A search's measurements beyond TLC's totals
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct SearchStats {
    /// States still waiting when the checker stopped taking work
    pub queue: u64,
    /// The states Init gave, reported as `init` and `init_generated`
    #[serde(flatten)]
    pub init: InitTotals,
    pub widest_level: u64,
    /// Search time, without setup or compilation
    pub seconds: f64,
    pub distinct_per_s: f64,
    pub generated_per_s: f64,
}

/// What a simulation's runner measured: its counts over the behaviors it walked before any
/// that failed
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct SimRun {
    /// Temporal branches announced by TLC before simulation
    pub temporal_checks: u64,
    /// Counts before and after initial-state constraints
    #[serde(flatten)]
    pub initial: Option<InitTotals>,
    /// Behaviors that ran to the depth bound, or to a state with no successor the CONSTRAINT
    /// keeps, without failing
    pub traces_completed: u64,
    /// Every state Next generated on every step, and Init's states once
    pub states_generated: u64,
    /// Steps of the longest completed behavior
    pub max_depth_reached: u64,
    /// Steps of a completed behavior on average
    pub mean_depth: f64,
    /// The behavior that failed, numbered from 0, when one did
    pub failing_trace: Option<u64>,
    /// Simulation time, without setup or compilation
    pub seconds: f64,
    pub states_per_s: f64,
}

/// Lasso dimensions for a temporal/liveness counterexample
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Lasso {
    pub stem: u64,
    pub cycle: u64,
}

/// The result of a check
#[derive(Clone, Debug)]
pub enum Verdict {
    /// Every reachable state satisfies every invariant and property
    Passed(Stats),
    /// `--simulate` walked every behavior it was asked for and none failed an invariant or
    /// deadlocked; the report's `simulation` holds the counts. Unlike `Passed`, states the
    /// walks missed may still fail
    Simulated,
    /// A reachable state violates the named invariant or `[]P` property
    Violated { property: String },
    /// An initial-state or action `PROPERTY` (`[][A]_v`) was violated, which TLC exits 13 for,
    /// as for a liveness violation
    PropertyViolated {
        kind: String,
        property: String,
        stats: Option<Box<Stats>>,
    },
    /// A temporal/liveness `PROPERTY` was violated
    LivenessViolated {
        property: String,
        lasso: Option<Lasso>,
        stats: Option<Box<Stats>>,
    },
    /// A reachable state has no successor and the cfg checks deadlock
    Deadlock,
    /// The check found nothing else, but a `POSTCONDITION` is FALSE, constant, or failed to
    /// evaluate after it, or a `_POSSIBLE` predicate was never witnessed; TLC exits 10 unless
    /// `constant`, which exits 255 in BFS; `message` is TLC's error, the stats the run's
    PostconditionFailed {
        kind: AfterKind,
        postcondition: String,
        message: String,
        constant: bool,
        stats: Option<Box<Stats>>,
    },
    /// `--continue` found these failures before the search ended, then checked
    /// the POSTCONDITIONs and `_POSSIBLE` predicates as `after` says
    Violations {
        found: Violations,
        stats: Stats,
        after: AfterContinue,
    },
    /// TLC would stop with an error here too
    Error(EvalError),
    /// A value fell outside warpspec's state encoding where no wider layout the check tried
    /// holds it, or one TLC may hold in a form or meet in an order warpspec does not know:
    /// warpspec's own limit, which TLC does not have, so the check stops with no answer of
    /// TLC's (exit 1) rather than one of TLC's error codes. Where no CPU trace tells them
    /// apart, a successor's site may also stand for an error TLC raises, whose exit code
    /// warpspec then does not know either
    EncodingLimit(OverflowSite),
    /// The check could not run to an answer
    Stopped(Stop),
    /// `--build-only`: the runner is compiled and cached, and no search ran
    Built,
    /// Ctrl-C, SIGTERM or the checkpoint testing hook paused the search at a level boundary,
    /// whose checkpoint `--recover` resumes; the stats count the search so far
    Paused { stats: Stats, checkpoint: String },
}

/// Where the check that stopped a successor ran (`Next`, `CONSTRAINT`, or `ACTION_CONSTRAINT`)
pub use warpspec_host::generated::Stage as CheckStage;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// An ASSUME is false, or cannot be evaluated where TLC requires it
    Assumption(String),
    /// Evaluating the named invariant raised an error, such as a failed Assert, on a successor
    /// both constraints keep. TLC then expands the state it came from again to print the call
    /// stack, and in a breadth-first check the first error that replay raises gives the exit
    Invariant {
        name: String,
        replay: InvariantReplay,
    },
    /// Under `--continue`, evaluating the named invariant raised an error on a successor both
    /// constraints keep, where TLC's `-continue` stops: it records the error's own class again
    /// (14 for a false Assert, 255 for any other), and its replay's first raise replaces that
    ContinuedInvariant {
        name: String,
        raised: Box<ContinuedRaise>,
    },
    /// Evaluating the named invariant raised an error on an initial state, which TLC raises
    /// while it still computes the initial states (TLC's exit 75), as the one-state trace
    /// to it shows
    InitInvariant(String),
    /// Evaluating the named invariant raised an error on a successor CONSTRAINT or
    /// ACTION_CONSTRAINT prunes; `cause` records which TLC exception class TLC's BFS
    /// call-stack replay catches (`Assert` -> exit 14, `Module` -> exit 255, `Eval` -> exit 75),
    /// unless the liveness step on the state it came from cleared `keep_call_stack`, which
    /// leaves the code TLC recorded for the invariant (exit 76)
    PrunedInvariant {
        name: String,
        cause: PrunedCause,
        keep_call_stack: KeepCallStack,
    },
    /// Evaluating the named invariant raised an error on an initial state during simulation,
    /// where TLC exits 255 after generating all initial states
    SimInitInvariant(String),
    /// Evaluating a PROPERTY's predicate, the named atom, raised an error on an initial state
    /// where it stops TLC inside Init (TLC's exit 75): a property's initial predicate, or a
    /// temporal state predicate as TLC computes Init again after another one raised
    InitAtom(String),
    /// Computing a successor raised an error TLC raises too, with the action the
    /// counterexample trace names and the check stage where it ran. A breadth-first check
    /// exits as TLC's replay raises it again, unless the liveness step on the state cleared
    /// `keep_call_stack`, which leaves the code TLC recorded for it
    Next {
        action: Option<String>,
        raised: Raised,
        stage: CheckStage,
        keep_call_stack: KeepCallStack,
    },
    /// Computing a successor raised an error inside an action composition `A \cdot B`,
    /// which TLC raises as its general error (exit 255), with the action the trace names
    Composed { action: Option<String> },
    /// A successor of the named action leaves a variable unassigned, which TLC generates and
    /// then rejects: `Successor state is not completely specified` (its exit 75)
    Incomplete { action: Option<String> },
    /// Evaluating a PROPERTY's `[][A]_v` conjunct on a step raised an error, which a
    /// breadth-first check exits on as TLC's replay raises it again, unless the liveness step
    /// on the state the step leaves cleared `keep_call_stack` (exit 13)
    ActionProperty {
        property: String,
        raised: Raised,
        keep_call_stack: KeepCallStack,
    },
    /// Evaluating the named atom of a temporal PROPERTY or a fairness condition raised an
    /// error as the liveness checks evaluated it on a state or a step, while TLC's search
    /// expanded a state. With what it raised, TLC stops with that error and the behavior up to
    /// the state, exiting 14 for a false Assert and 255 for another; with none, the model
    /// could not tell, and the run stops with TLC's general error (exit 255) and no behavior.
    /// An error in a PROPERTY's initial predicate on an initial state is `InitInvariant`, as
    /// TLC raises it while computing the initial states
    LivenessAtom {
        atom: String,
        raised: Option<Raised>,
    },
    /// Evaluating the cfg's VIEW on an initial state failed (TLC's exit 75)
    InitView,
    /// The SPECIFICATION has no `[][Next]_v`, which TLC raises on the first state it would
    /// expand (`EC.TLC_STATES_AND_NO_NEXT_ACTION`, its exit 75)
    NoNextAction,
    /// Evaluating a temporal PROPERTY's state predicate, the named atom, on an initial state
    /// raised an error. TLC prints it and computes Init again with every check forced, which
    /// may report a false check with its state, and exits for the atom's error (TLC's exit 255)
    InitTemporal {
        atom: String,
        reported: Option<InitReported>,
        raised: Option<Raised>,
    },
    /// Computing the initial states raised an error TLC raises there too, such as
    /// `Tail(<<>>)` or a false Assert in Init, before any initial state (TLC's exit 75)
    Init(String),
    /// An initial state Init left with a variable unassigned, which TLC reports with
    /// EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL (2102), the partial state (`null`
    /// where unassigned), no closing totals, and exit 255
    InitIncomplete(String),
    /// An initial state whose value TLC cannot fingerprint or print (such as an unsorted set
    /// enumeration whose members do not compare): `ModelChecker.modelCheck` throws an uncaught
    /// `RuntimeException` in `errState.toString()`, exiting 255 with no closing totals
    InitUnexpected(String),
    /// Evaluating the cfg's `_POSSIBLE` predicate on an initial state failed with `message`,
    /// which TLC raises while it still computes the initial states, before its invariants
    /// and anything its search would find (TLC's exit 75)
    InitPossible { predicate: String, message: String },
    /// `--tlc-ints`: an error of TLC's 32-bit integer arithmetic, such as an overflow
    Int { at: OverflowAt, error: IntError },
    /// `--tlc-ints`: a numeral outside TLC's 32-bit integers, which TLC fails on before it
    /// computes a state, `TLC can't handle a number this big`; TLC reads the cfg's numbers
    /// first, so `in_cfg` is TLC's general error rather than its message for a spec's
    NumberTooBig { numeral: String, in_cfg: bool },
    /// The cfg's INVARIANT names a definition with primes or temporal operators, which TLC
    /// refuses before it computes a state (`EC.TLC_INVARIANT_VIOLATED_LEVEL`, exit 76)
    InvariantLevel(String),
    /// The PROPERTYs' temporal conjuncts simplify to TRUE, so TLC finds their negation
    /// unsatisfiable and refuses them as a tautology (`EC.TLC_LIVE_FORMULA_TAUTOLOGY`, exit 77)
    Tautology,
    /// A constant part of PROPERTY `property` fails to evaluate, or is no Boolean, as TLC
    /// builds its liveness tableau before it checks the ASSUMEs: TLC's general error, exit 255
    Temporal {
        property: String,
        failure: TemporalFailure,
    },
    /// TLC stopped processing the specification before computing initial states (e.g. a
    /// cyclic `[][Next]_vars` subscript causing `StackOverflowError`), exit 255
    Spec(String),
}

/// A false check TLC reports, with the initial state that fails it, beside an error that
/// decides its exit ([`EvalError::InitTemporal`])
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitReported {
    /// The named invariant
    Invariant(String),
    /// The named PROPERTY's initial-state conjunct
    Property(String),
}

/// Which of the `_POSSIBLE` predicates' evaluations TLC made before it raised an error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PossibleBefore {
    /// None that can be replayed: it raised the error before any state (an ASSUME, a
    /// numeral) or on a predicate itself
    Nothing,
    /// Those on the initial states it computed before the error, which it raised computing
    /// them or checking one, in an order warpspec does not know
    InitialStates,
    /// Those on every initial state and on each successor its search met before the state or
    /// step the error was raised on
    Search,
}

impl From<Mode> for CheckMode {
    fn from(mode: Mode) -> Self {
        match mode {
            Mode::Exhaustive => Self::Bfs,
            Mode::Dfid => Self::Dfid,
            Mode::Simulate => Self::Simulate,
        }
    }
}

impl EvalError {
    /// TLC's exit code for this error in a check of `mode`. A breadth-first check exits with
    /// the error's own code: 75 for its core evaluator's, 255 for a standard module's and 14
    /// for a false Assert. Simulation and `-dfid` exit 255 for any error computing a
    /// successor, and 13 for one in a `[][A]_v` conjunct, which they check with liveness;
    /// simulation exits 255 for an error computing the initial states too
    pub fn exit_code(&self, mode: Mode) -> u8 {
        let check_mode = mode.into();
        // TLC's exit for an error raised computing an initial state or its fingerprint, which
        // simulation raises as its generic error
        let initial = match mode {
            Mode::Simulate => 255,
            Mode::Exhaustive | Mode::Dfid => 75,
        };
        match self {
            Self::Assumption(_) => 10,
            // TLC's "Evaluating invariant X failed", which a breadth-first or depth-first
            // check's replay can replace; a simulation replays nothing
            Self::Invariant { replay, .. } => match mode {
                Mode::Exhaustive => replay.exit(CheckMode::Bfs, None),
                Mode::Dfid => replay.exit(CheckMode::Dfid, None),
                Mode::Simulate => 76,
            },
            Self::ContinuedInvariant { raised, .. } => match mode {
                Mode::Exhaustive => raised.replay.exit(CheckMode::Continue, raised.own),
                // no run against TLC has shown another code for its depth-first search or its
                // simulator, so these keep EC 2111's
                Mode::Dfid | Mode::Simulate => 76,
            },
            Self::InvariantLevel(_) => 76,
            Self::Tautology => 77,
            Self::Next {
                raised,
                keep_call_stack,
                ..
            } => DoNextError::Next
                .repeated_exit(check_mode, *keep_call_stack, raised.kind())
                .unwrap_or_else(|| StopKind::Runner.exit_code()),
            Self::ActionProperty {
                raised,
                keep_call_stack,
                ..
            } => DoNextError::ActionProperty
                .repeated_exit(check_mode, *keep_call_stack, raised.kind())
                .unwrap_or_else(|| StopKind::Runner.exit_code()),
            Self::LivenessAtom { raised, .. } => match raised {
                Some(Raised::Assert) => 14,
                Some(Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown)
                | None => 255,
            },
            Self::PrunedInvariant {
                cause,
                keep_call_stack,
                ..
            } => match (keep_call_stack, cause) {
                (KeepCallStack::Cleared, _) => {
                    DoNextError::PrunedInvariant.recorded_exit(cause.kind())
                }
                (KeepCallStack::Kept, PrunedCause::Eval) => 75,
                (KeepCallStack::Kept, PrunedCause::Assert) => 14,
                (KeepCallStack::Kept, PrunedCause::Module) => 255,
            },
            Self::Init(_) | Self::InitInvariant(_) | Self::InitView => initial,
            // TLC's EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL or uncaught RuntimeException
            Self::InitIncomplete(_) | Self::InitUnexpected(_) => 255,
            Self::Incomplete { .. }
            | Self::InitPossible { .. }
            | Self::InitAtom(_)
            | Self::NoNextAction => 75,
            Self::Int { at, .. } => match at {
                OverflowAt::Init | OverflowAt::Invariant { initial: true, .. } => initial,
                OverflowAt::Invariant { replayed: true, .. } => 255,
                OverflowAt::Invariant {
                    initial: false,
                    replayed: false,
                    ..
                } => 76,
                // TLC raises it as a general error while it computes a successor
                OverflowAt::Next { .. } => 255,
            },
            Self::InitTemporal {
                raised: Some(Raised::Undefined),
                ..
            } => 151,
            Self::NumberTooBig { .. }
            | Self::Composed { .. }
            | Self::Temporal { .. }
            | Self::Spec(_)
            | Self::InitTemporal { .. }
            | Self::SimInitInvariant(_) => 255,
        }
    }

    /// Whether TLC raises this error computing a successor before Next generated it, so a
    /// state that generated none before it is one TLC's `-continue` finds deadlocked too: not
    /// a successor TLC generated and found incomplete, nor a constraint's error on one it
    /// generated (`Worker.run` checks `statesGenerated` after `doNextFailed`)
    pub fn raised_before_deadlock(&self) -> bool {
        matches!(
            self,
            Self::Next {
                stage: CheckStage::Next,
                ..
            } | Self::Composed { .. }
                | Self::Int {
                    at: OverflowAt::Next { .. },
                    ..
                }
        )
    }

    /// Which `_POSSIBLE` evaluations TLC made before it raised this error
    pub fn possible_before(&self) -> PossibleBefore {
        match self {
            // the search raised these on a state or step it met, or, without a next-state
            // action, on the first initial state it would expand
            Self::Next { .. }
            | Self::Composed { .. }
            | Self::Incomplete { .. }
            | Self::ActionProperty { .. }
            | Self::LivenessAtom { .. }
            | Self::NoNextAction
            | Self::Invariant { .. }
            | Self::ContinuedInvariant { .. }
            | Self::PrunedInvariant { .. } => PossibleBefore::Search,
            Self::Int { at, .. } => match at {
                OverflowAt::Next { .. } | OverflowAt::Invariant { initial: false, .. } => {
                    PossibleBefore::Search
                }
                OverflowAt::Init | OverflowAt::Invariant { initial: true, .. } => {
                    PossibleBefore::InitialStates
                }
            },
            Self::InitInvariant(_)
            | Self::SimInitInvariant(_)
            | Self::InitAtom(_)
            | Self::InitTemporal { .. }
            | Self::InitView
            | Self::Init(_)
            | Self::InitIncomplete(_)
            | Self::InitUnexpected(_) => PossibleBefore::InitialStates,
            // TLC refuses these before it computes a state
            Self::Assumption(_)
            | Self::InitPossible { .. }
            | Self::NumberTooBig { .. }
            | Self::InvariantLevel(_)
            | Self::Tautology
            | Self::Temporal { .. }
            | Self::Spec(_) => PossibleBefore::Nothing,
        }
    }
}

/// What TLC's replay met, of the state whose successor's invariant raised an error the
/// search stopped at, which decides a breadth-first, `-continue` or `-dfid` check's exit
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvariantReplay {
    /// It ran through every successor and no check failed
    Quiet,
    /// TLC ran none: its liveness step on the state raised first
    /// ([`KeepCallStack::Cleared`]), or a depth-first search stopped in its last level
    Skipped,
    /// It ended at this check, which was false
    Violated(ViolatedCheck),
    /// It raised an error of this class first
    Raised {
        check: ReplayCheck,
        kind: RaisedKind,
    },
    /// It raised first evaluating invariant `invariant` on `state` (`{"tla", "level"}`), a
    /// successor the search had not seen, in a class the generator tells by staging the
    /// invariant there
    Unclassified {
        check: ReplayCheck,
        invariant: String,
        state: Box<Value>,
    },
    /// It raised first at `check`, in a class the run cannot tell, for the reason given,
    /// which only a mode whose exit reads the class needs
    Unclassed { check: ReplayCheck, why: String },
    /// The run cannot tell what it met, for the reason given
    Unknown(String),
}

/// Why a run that names no replay cannot tell what TLC's replay meets
const NOT_REPLAYED: &str =
    "the run did not expand again the state the error was raised beside, as TLC does";

impl InvariantReplay {
    /// What a replay that met `o` tells
    pub fn of_outcome(o: ReplayOutcome) -> Self {
        match o {
            ReplayOutcome::Quiet => Self::Quiet,
            ReplayOutcome::Skipped => Self::Skipped,
            ReplayOutcome::Violated(check) => Self::Violated(check),
            ReplayOutcome::Raised {
                check,
                kind: Some(kind),
            } => Self::Raised { check, kind },
            ReplayOutcome::Raised { check, kind: None } => Self::Unclassed {
                check,
                why: "the run does not tell the class of the error TLC's replay raised".into(),
            },
        }
    }

    /// What a run that did not replay the step tells: nothing
    pub fn unreplayed() -> Self {
        Self::Unknown(NOT_REPLAYED.to_string())
    }

    /// Parses the runner's `replay` record, which a run that never replayed lacks
    fn of_runner(v: Option<&Value>) -> Result<Self, Stop> {
        let Some(v) = v else {
            return Ok(Self::unreplayed());
        };
        let unparsed = || Err(protocol_error("invalid replay record"));
        if v.get("kind").is_some() && v["outcome"] != "raised"
            || v.get("check").is_some()
                && !matches!(v["outcome"].as_str(), Some("raised" | "violated"))
        {
            return unparsed();
        }
        Ok(match v["outcome"].as_str() {
            Some("quiet") => Self::Quiet,
            Some("skipped") => Self::Skipped,
            Some("violated") => match v["check"].as_str().and_then(ViolatedCheck::from_wire) {
                Some(check) => Self::Violated(check),
                None => return unparsed(),
            },
            Some("raised") => {
                let Some(check) = v["check"].as_str().and_then(ReplayCheck::from_wire) else {
                    return unparsed();
                };
                let kind = v["kind"].as_str().and_then(RaisedKind::from_wire);
                if (!v["kind"].is_null() && kind.is_none())
                    || (!v["state"].is_null() && !v["state"].is_object())
                    || (!v["name"].is_null() && !v["name"].is_string())
                {
                    return unparsed();
                }
                let state = v.get("state").filter(|s| s.is_object());
                match (kind, v["name"].as_str(), state) {
                    // a compiled model raises the same fault for a standard module's error
                    // computing a successor as for another, which TLC exits apart (255 and 75)
                    (Some(RaisedKind::Core), _, _) if check == ReplayCheck::Next => Self::Unclassed {
                        check,
                        why: "TLC's replay raised an error computing a successor, which the compiled model does not tell from a standard module's"
                            .to_string(),
                    },
                    (Some(kind), _, _) => Self::Raised { check, kind },
                    (None, Some(name), Some(state))
                        if matches!(check, ReplayCheck::Invariant | ReplayCheck::PrunedInvariant) =>
                    {
                        Self::Unclassified {
                            check,
                            invariant: name.to_string(),
                            state: Box::new(state.clone()),
                        }
                    }
                    _ => Self::Unclassed {
                        check,
                        why: "TLC's replay raised an error whose class the run does not name"
                            .to_string(),
                    },
                }
            }
            Some("unknown") => Self::Unknown(required_name(v, "why")?),
            _ => return unparsed(),
        })
    }

    /// What it met, with the class of an error where the run or the generator told it
    pub fn outcome(&self) -> Option<ReplayOutcome> {
        match self {
            Self::Quiet => Some(ReplayOutcome::Quiet),
            Self::Skipped => Some(ReplayOutcome::Skipped),
            Self::Violated(check) => Some(ReplayOutcome::Violated(*check)),
            Self::Raised { check, kind } => Some(ReplayOutcome::Raised {
                check: *check,
                kind: Some(*kind),
            }),
            Self::Unclassified { check, .. } | Self::Unclassed { check, .. } => {
                Some(ReplayOutcome::Raised {
                    check: *check,
                    kind: None,
                })
            }
            Self::Unknown(_) => None,
        }
    }

    /// Why what it met is not known yet as far as `mode`'s exit reads it, if it is not
    pub fn unsettled(&self, mode: CheckMode) -> Option<String> {
        let reads_class = mode.replay_rule().reads_class();
        match self {
            Self::Quiet | Self::Skipped | Self::Violated(_) => None,
            Self::Raised { kind, .. } => (reads_class && replay_exit(*kind).is_none()).then(|| {
                "TLC's replay raised an undefined name, whose exit no run has shown".to_string()
            }),
            Self::Unclassified { invariant, .. } => reads_class.then(|| format!(
                "TLC's replay raised an error evaluating invariant {invariant} on another successor, whose class no pass told"
            )),
            Self::Unclassed { why, .. } => reads_class.then(|| why.clone()),
            Self::Unknown(why) => Some(why.clone()),
        }
    }

    /// TLC's exit in `mode` where the invariant's own error is of class `own`. Where neither
    /// tells it, warpspec's refusal exit: a check settles the replay or stops before it
    /// reports (`check::refuse_unsettled_replay`), so no run gives TLC's 76 in its place
    pub fn exit(&self, mode: CheckMode, own: Option<RaisedKind>) -> u8 {
        self.outcome()
            .and_then(|o| later_invariant_error_exit(mode, own, o))
            .unwrap_or_else(|| StopKind::Runner.exit_code())
    }
}

/// What TLC's `-continue` records for an invariant's error on a kept successor it stops at
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinuedRaise {
    /// The error's own class, which `-continue` records again; `None` until the generator
    /// or the interpreter tells it
    pub own: Option<RaisedKind>,
    /// The state it was raised on (`{"tla", "level"}`), where the generator tells its class
    pub state: Option<Value>,
    /// What TLC's replay of the state it expanded met
    pub replay: InvariantReplay,
}

impl ContinuedRaise {
    /// Why the exit is not known yet, if it is not
    pub fn unsettled(&self, name: &str) -> Option<String> {
        if self.exit_known() {
            return None;
        }
        Some(match self.replay.unsettled(CheckMode::Continue) {
            Some(why) => why,
            None => format!("the class of the error evaluating invariant {name} is not known"),
        })
    }

    /// Why the exit cannot be settled by the post-search classification pass either, so an
    /// exhaustive check may hand it to tier 0
    pub fn unsettled_before_explain(&self, name: &str) -> Option<String> {
        if self.exit_known() {
            return None;
        }
        if matches!(self.replay, InvariantReplay::Unclassified { .. }) {
            return None;
        }
        match self.replay.unsettled(CheckMode::Continue) {
            Some(why) => Some(why),
            None if self.state.is_some() => None,
            None => Some(format!(
                "the class of the error evaluating invariant {name} is not known"
            )),
        }
    }

    /// Whether TLC's `-continue` exit for it is known
    fn exit_known(&self) -> bool {
        self.replay
            .outcome()
            .and_then(|o| later_invariant_error_exit(CheckMode::Continue, self.own, o))
            .is_some()
    }
}

/// Which TLC exception class an invariant evaluation error on a pruned successor in BFS
/// raises during TLC's call-stack replay, which sets TLC's exit code
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PrunedCause {
    /// Core `Tool`/`Value` error (`FingerprintException` / `TLCRuntimeException`, exit 75)
    #[default]
    Eval,
    /// False `Assert(FALSE, _)` (`EvalException(2132)`, exit 14)
    Assert,
    /// Java module override `EvalException` (such as `\div` by zero, integer overflow,
    /// `Head(<<>>)`, `Tail(<<>>)`, exit 255)
    Module,
}

impl PrunedCause {
    /// Its class as the ABI's check order names it
    pub fn kind(self) -> RaisedKind {
        match self {
            Self::Eval => RaisedKind::Core,
            Self::Assert => RaisedKind::Assert,
            Self::Module => RaisedKind::Module,
        }
    }
}

/// Where TLC's integer overflow happened, which decides its exit code
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverflowAt {
    /// Computing the initial states, or a constant they need (TLC's exit 75)
    Init,
    /// Computing a successor (TLC's exit 255), with the action the counterexample names
    Next { action: Option<String> },
    /// Evaluating the named invariant: on an initial state TLC is still computing the initial
    /// states (exit 75), where TLC's call-stack replay runs it catches the module
    /// `EvalException` (exit 255), and otherwise TLC reports the invariant (exit 76)
    Invariant {
        name: String,
        initial: bool,
        /// Whether TLC replays the step under its call stack: on a pruned successor in BFS,
        /// unless its liveness step after the stop cleared the call stack
        replayed: bool,
    },
}

/// Which error an evaluation raised, which TLC gives exit codes apart
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Raised {
    /// An Assert whose first argument is FALSE (TLC exit 14)
    Assert,
    /// An error TLC's core evaluator raises, such as a function applied outside its domain
    Error,
    /// An error a standard module's operator raises, such as `\div` by zero or `Head(<<>>)`
    Module,
    /// An unassigned identifier/prime error (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, exit 151
    /// on an initial state's liveness atom)
    Undefined,
    /// An evaluation error whose core vs standard-module class the generator could not prove
    /// statically; BFS must settle it with tier 0 or fail closed
    Unknown,
}

impl Raised {
    /// The runner's name for it
    fn parse(name: &str) -> Option<Self> {
        RaisedKind::from_wire(name).map(Self::of_kind)
    }

    /// Parses a required `raised` string field on `obj`, returning a runner stop on missing,
    /// non-string, or unrecognized values
    fn required_field(obj: &Value, context: &str) -> Result<Self, Stop> {
        let Some(field) = obj.get("raised") else {
            return Err(Stop::new(
                StopKind::Runner,
                format!("{context} missing required `raised` field: {obj}"),
            ));
        };
        let Some(name) = field.as_str() else {
            return Err(Stop::new(
                StopKind::Runner,
                format!("{context} has non-string `raised` field: {obj}"),
            ));
        };
        Self::parse(name).ok_or_else(|| {
            Stop::new(
                StopKind::Runner,
                format!("{context} has unrecognized `raised` value `{name}`: {obj}"),
            )
        })
    }

    /// Parses an optional `raised` string field on `obj`: absent yields `Ok(None)`, whereas a
    /// present non-string or unrecognized value returns a runner stop
    fn optional_field(obj: &Value, context: &str) -> Result<Option<Self>, Stop> {
        let Some(field) = obj.get("raised") else {
            return Ok(None);
        };
        let Some(name) = field.as_str() else {
            return Err(Stop::new(
                StopKind::Runner,
                format!("{context} has non-string `raised` field: {obj}"),
            ));
        };
        Self::parse(name).map(Some).ok_or_else(|| {
            Stop::new(
                StopKind::Runner,
                format!("{context} has unrecognized `raised` value `{name}`: {obj}"),
            )
        })
    }

    /// The error of class `kind`, as the ABI's check order names it
    pub fn of_kind(kind: RaisedKind) -> Self {
        match kind {
            RaisedKind::Assert => Self::Assert,
            RaisedKind::Core => Self::Error,
            RaisedKind::Module => Self::Module,
            RaisedKind::Undefined => Self::Undefined,
            RaisedKind::Unknown => Self::Unknown,
        }
    }

    /// Its class as the ABI's check order names it
    pub fn kind(self) -> RaisedKind {
        match self {
            Self::Assert => RaisedKind::Assert,
            Self::Error => RaisedKind::Core,
            Self::Module => RaisedKind::Module,
            Self::Undefined => RaisedKind::Undefined,
            Self::Unknown => RaisedKind::Unknown,
        }
    }
}

/// Why TLC fails (or may fail) rebuilding the counterexample trace's last step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceRebuild {
    /// The printer received a null successor, but the worker rebuilds the path separately
    NullSuccessor,
    /// The worker recovered the successor the printer missed
    RecoveredNull,
    /// A later successor in the stop's action raises an error TLC raises too
    Raised(Raised),
    /// An action reached rebuilding the trace's last step passes TLC's `StateVec` cap
    TooManyNextStates,
    /// Whether TLC can rebuild the trace's last step cleanly is not known
    Unknown,
}

impl TraceRebuild {
    /// The failure in the public report, independent of the search backend
    pub fn name(self) -> &'static str {
        match self {
            Self::NullSuccessor => "null_successor",
            Self::RecoveredNull => "recovered_null",
            Self::Raised(r) => r.kind().as_wire(),
            Self::TooManyNextStates => "too_many_next_states",
            Self::Unknown => "unknown",
        }
    }

    /// Whether the worker cannot build the counterexample for postconditions
    pub fn blocks_finalizers(self) -> bool {
        use warpspec_abi::RecoveryFailureKind as Kind;
        match self {
            Self::NullSuccessor => Kind::NullSuccessor,
            Self::RecoveredNull => Kind::RecoveredNull,
            Self::TooManyNextStates => Kind::TooManyNextStates,
            Self::Raised(r) => Kind::EvalFault(r.kind()),
            Self::Unknown => return true,
        }
        .blocks_finalizers()
    }

    /// Whether warpspec cannot tell what TLC meets, so the check stops with no verdict
    pub fn unknown(self) -> bool {
        matches!(self, Self::Unknown)
    }
}

impl TraceRebuild {
    /// Parses the runner's `trace_rebuild` JSON string
    fn parse(name: &str) -> Option<Self> {
        match name {
            "too_many_next_states" => Some(Self::TooManyNextStates),
            "unknown" => Some(Self::Unknown),
            other => Raised::parse(other).map(Self::Raised),
        }
    }
}

/// Where an encoding overflow happened
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverflowSite {
    /// Evaluating the named invariant
    Invariant(String),
    /// Evaluating the named atom of a temporal PROPERTY or fairness condition as the liveness
    /// checks met it on a state or step
    LivenessAtom(String),
    /// Computing a successor, with the action that overflowed and the overflow site its
    /// failed check left when the counterexample trace names them: 0 for an error TLC raises
    /// too, else an entry of the generator's site table, from 1
    Next {
        action: Option<String>,
        site: Option<u64>,
    },
}

/// Where a `--continue` search met an invariant's error on a state both constraints keep
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvaluatedOn {
    /// An initial state, which TLC reports as an Init error (exit 75)
    Initial,
    /// A later state, with what TLC's `-continue` records for it where it stops there
    Later(ContinuedRaise),
}

/// One kind of failure a `--continue` search counts and traces apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The named invariant is false
    Invariant(String),
    /// Evaluating the named invariant raised an error, on the state `on` says
    Evaluation {
        name: String,
        on: EvaluatedOn,
    },
    /// Evaluating the named invariant raised an error first on a successor CONSTRAINT or
    /// ACTION_CONSTRAINT prunes
    PrunedEvaluation {
        name: String,
        cause: PrunedCause,
    },
    /// A value fell outside the state encoding: while evaluating the named invariant, or
    /// while computing a successor
    EncodingOverflow(Option<String>),
    /// Computing a successor with the named action raised an error TLC raises too, which the
    /// failure's trace told apart from an overflow
    Next {
        action: Option<String>,
        raised: Raised,
        stage: CheckStage,
    },
    /// Computing a successor with the named action raised an error inside an action
    /// composition, worded as [`EvalError::Composed`]
    Composed {
        action: Option<String>,
    },
    /// A successor of the named action leaves a variable unassigned, worded as
    /// [`EvalError::Incomplete`]
    Incomplete {
        action: Option<String>,
    },
    Deadlock,
    /// A branch of Init raised TLC's error after the initial states before it, worded as
    /// [`EvalError::Init`]
    Init(String),
    /// A branch of Init left a variable unassigned after the initial states before it, worded
    /// as [`EvalError::InitIncomplete`]
    InitIncomplete(String),
}

impl Failure {
    /// The verdict a search that stops at the first failure gives for this one
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Invariant(n) => Verdict::Violated {
                property: n.clone(),
            },
            Self::Evaluation {
                name,
                on: EvaluatedOn::Initial,
            } => Verdict::Error(EvalError::InitInvariant(name.clone())),
            Self::Evaluation {
                name,
                on: EvaluatedOn::Later(raised),
            } => Verdict::Error(EvalError::ContinuedInvariant {
                name: name.clone(),
                raised: Box::new(raised.clone()),
            }),
            // a continued search runs no liveness step, so TLC's replay ran
            Self::PrunedEvaluation { name, cause } => Verdict::Error(EvalError::PrunedInvariant {
                name: name.clone(),
                cause: *cause,
                keep_call_stack: KeepCallStack::Kept,
            }),
            Self::EncodingOverflow(n) => Verdict::EncodingLimit(match n {
                Some(n) => OverflowSite::Invariant(n.clone()),
                None => OverflowSite::Next {
                    action: None,
                    site: None,
                },
            }),
            Self::Next {
                action,
                raised,
                stage,
            } => Verdict::Error(EvalError::Next {
                action: action.clone(),
                raised: *raised,
                stage: *stage,
                keep_call_stack: KeepCallStack::Kept,
            }),
            Self::Composed { action } => Verdict::Error(EvalError::Composed {
                action: action.clone(),
            }),
            Self::Incomplete { action } => Verdict::Error(EvalError::Incomplete {
                action: action.clone(),
            }),
            Self::Deadlock => Verdict::Deadlock,
            Self::Init(m) => Verdict::Error(EvalError::Init(m.clone())),
            Self::InitIncomplete(m) => Verdict::Error(EvalError::InitIncomplete(m.clone())),
        }
    }

    /// Whether the state the trace ends at fails an invariant, rather than its successor or
    /// its lack of one failing
    pub fn on_a_state(&self) -> bool {
        matches!(
            self,
            Self::Invariant(_)
                | Self::Evaluation { .. }
                | Self::PrunedEvaluation { .. }
                | Self::EncodingOverflow(Some(_))
        )
    }

    /// The level whose expansion finds this failure at the end of a trace of `depth` states:
    /// a state's invariants are checked as the state before is expanded
    pub fn expanded_at(&self, depth: u64) -> u64 {
        if self.on_a_state() {
            depth.saturating_sub(1)
        } else {
            depth
        }
    }

    /// The `kind` of the failure in the JSON report
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Invariant(_) => "invariant",
            Self::Evaluation { .. } | Self::PrunedEvaluation { .. } => "evaluation",
            Self::EncodingOverflow(_) => "encoding_overflow",
            Self::Next {
                raised: Raised::Assert,
                ..
            } => "assert",
            Self::Next {
                raised: Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                ..
            } => "next_evaluation",
            Self::Composed { .. } => "composed_evaluation",
            Self::Incomplete { .. } => "incomplete_successor",
            Self::Deadlock => "deadlock",
            Self::Init(_) | Self::InitIncomplete(_) => "init_evaluation",
        }
    }

    /// The invariant it names, if any
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Invariant(n)
            | Self::Evaluation { name: n, .. }
            | Self::PrunedEvaluation { name: n, .. } => Some(n),
            Self::EncodingOverflow(n) => n.as_deref(),
            Self::Next { action, .. } | Self::Composed { action } | Self::Incomplete { action } => {
                action.as_deref()
            }
            Self::Deadlock | Self::Init(_) | Self::InitIncomplete(_) => None,
        }
    }

    /// The exit `warpspec check --continue` gives where this failure ranks first: an
    /// invariant's error on a later state exits with EC 2111's code, which TLC prints it with,
    /// as the ranking need not pick the failure TLC's `-continue` stops at
    pub fn ranked_exit(&self, mode: Mode) -> u8 {
        match self {
            Self::Evaluation {
                on: EvaluatedOn::Later(_),
                ..
            } => 76,
            _ => self.verdict().exit_code(mode),
        }
    }

    /// Why TLC's `-continue` exit is not known where it stops at this failure, if it is not
    pub fn unsettled_exit(&self) -> Option<String> {
        match self {
            Self::Evaluation {
                name,
                on: EvaluatedOn::Later(raised),
            } => raised.unsettled(name),
            _ => None,
        }
    }

    /// Whether this is an error computing a successor that TLC raises before Next generated
    /// it, so a state that generated none before it is deadlocked too: not a successor TLC
    /// generated and found incomplete, nor a constraint's error on one it generated
    pub fn raised_before_deadlock(&self) -> bool {
        matches!(self.verdict(), Verdict::Error(e) if e.raised_before_deadlock())
    }

    /// Which failure outranks which for the exit code, as one level's errors rank when the
    /// search stops at the first: lower first
    fn rank(&self) -> warpspec_abi::check_order::ReportRank {
        use warpspec_abi::check_order::ReportRank;
        match self {
            Self::Invariant(_) => ReportRank::Violation,
            Self::Evaluation { .. } | Self::PrunedEvaluation { .. } => ReportRank::Evaluation,
            Self::EncodingOverflow(_)
            | Self::Next { .. }
            | Self::Composed { .. }
            | Self::Incomplete { .. }
            | Self::Init(_)
            | Self::InitIncomplete(_) => ReportRank::Generation,
            Self::Deadlock => ReportRank::Deadlock,
        }
    }
}

/// A failure a `--continue` search found, how often, and a trace to its first state
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    pub failure: Failure,
    /// Distinct states that failed this way
    pub states: u64,
    /// The states in a shortest trace to one, counting the initial state
    pub depth: u64,
    /// The trace's states, as a safety counterexample's
    pub trace: Option<Value>,
    /// The trace as TLC prints it
    pub trace_text: Option<String>,
    /// Why the search shows no trace
    pub trace_error: Option<TraceGap>,
    /// Where the search first met one: the level it expanded, the place in that level of
    /// the state it expanded, and the order Next emitted it among that state's successors,
    /// kept or pruned
    pub first: Option<(u64, u64, u64)>,
    /// When `failure` is `PrunedEvaluation`, the failing pruned successor's TLA+ state and
    /// 1-based TLC level (`{"tla": ..., "level": ...}`) for `--explain-error` when no trace
    /// is available
    pub pruned_state: Option<Value>,
    /// Where this failure sits against the one TLC's `-continue` stops at, when the runner
    /// replayed the search in one worker's order to find that stop
    pub placed: Option<Placed>,
}

/// Why a `--continue` search shows no trace for a failure it found
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceGap {
    /// The trace is one TLC recovers as the search found it, but it ends at a pruned
    /// successor holding a value warpspec cannot print: there is no trace to show, and so
    /// none to mistake for TLC's
    Unprintable(String),
    /// The trace search could not find or check the trace, such as past `--trace-limit`
    Failed(String),
}

impl TraceGap {
    /// The gap from a failure the runner reported: its `trace_error` message, and whether it
    /// marked the trace one it cannot print (`trace_unprintable`)
    fn of(v: &Value) -> Option<Self> {
        let message = v.get("trace_error")?.as_str()?.to_string();
        Some(match v.get("trace_unprintable") {
            Some(Value::Bool(true)) => Self::Unprintable(message),
            _ => Self::Failed(message),
        })
    }

    /// Why there is no trace, as the runner said
    pub fn message(&self) -> &str {
        match self {
            Self::Unprintable(m) | Self::Failed(m) => m,
        }
    }
}

impl std::fmt::Display for TraceGap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.message())
    }
}

/// Where a `--continue` failure sits against the first failure TLC's `-continue` stops at, in
/// the order one worker's search generates and checks states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    /// A false invariant TLC met before it stopped, which it reports
    Before,
    /// The failure TLC stops at, with its totals there
    Stop(BfsTotals),
    /// A failure TLC never reaches, as it stops first
    After,
}

impl Placed {
    /// The runner's `tlc_cutoff` and `stopped_bfs` fields of a failure
    fn of(v: &Value) -> Option<Self> {
        match v.get("tlc_cutoff")?.as_str()? {
            "before" => Some(Self::Before),
            "stop" => v.get("stopped_bfs").and_then(BfsTotals::of).map(Self::Stop),
            "after" => Some(Self::After),
            _ => None,
        }
    }
}

impl Found {
    /// Whether this failure stops TLC while it is still computing the initial states
    pub fn stops_in_init(&self) -> bool {
        match self.failure {
            Failure::Init(_)
            | Failure::InitIncomplete(_)
            | Failure::Evaluation {
                on: EvaluatedOn::Initial,
                ..
            } => true,
            Failure::EncodingOverflow(Some(_)) => self.depth == 1,
            _ => false,
        }
    }

    /// Whether this is an invariant an initial state violates, which TLC reports as Init finds
    /// it, by the state alone
    pub fn in_init(&self) -> bool {
        matches!(self.failure, Failure::Invariant(_)) && self.depth == 1
    }

    /// Whether the search met this failure before `other`: by the level it expanded, then by
    /// the state it expanded in it, then by the order Next emitted the successor failing; a
    /// runner that gives no place leaves a level's failures equal
    fn met_before(&self, other: &Found) -> std::cmp::Ordering {
        let level = self
            .failure
            .expanded_at(self.depth)
            .cmp(&other.failure.expanded_at(other.depth));
        let place = match (self.first, other.first) {
            (Some(x), Some(y)) => x.cmp(&y),
            _ => std::cmp::Ordering::Equal,
        };
        level.then(place)
    }
}

/// How the POSTCONDITIONs and `_POSSIBLE` predicates came out once a `--continue` search ran
/// past its violations to its end, as TLC checks them then
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AfterContinue {
    /// Each held, or there were none
    #[default]
    Held,
    /// One failed, which TLC exits 10 for
    Failed,
    /// A cfg POSTCONDITION is a constant, which TLC exits 255 for in BFS
    Constant,
    /// warpspec cannot evaluate one, which TLC would
    Refused,
}

/// The failures of a `--continue` search, never empty, the one that sets the exit code
/// first and the rest in the runner's order, false invariants by the depth and discovery
/// position the search first met each at, as one worker's search meets every state of a depth
/// in order before the next depth's
#[derive(Clone, Debug)]
pub struct Violations(Vec<Found>);

/// How to let a `--continue` search place TLC's stop it could not
pub const CONTINUE_PLACE_HINT: &str = "raise --trace-limit past the states the search holds up to the stop and give the fingerprint table the memory to hold the search without spilling, or run without --continue";

impl Violations {
    /// `None` when `found` is empty
    pub fn new(mut found: Vec<Found>) -> Option<Self> {
        found.sort_by_key(|f| {
            let place = match f.failure {
                Failure::Invariant(_) => {
                    (f.depth, f.first.unwrap_or((u64::MAX, u64::MAX, u64::MAX)))
                }
                _ => (0, (0, 0, 0)),
            };
            (f.failure.rank(), place)
        });
        (!found.is_empty()).then_some(Self(found))
    }

    /// Drops every failure's trace, for a report that shows none
    pub fn clear_traces(&mut self) {
        for f in &mut self.0 {
            (f.trace, f.trace_text) = (None, None);
        }
    }

    /// Mutable access to the failures, for post-search classification passes such as `explain`
    pub fn all_mut(&mut self) -> &mut [Found] {
        &mut self.0
    }

    /// The failure that sets the exit code: the error TLC's `-continue` stops at inside Init,
    /// which ends the check before any search, or else the highest-ranked failure
    pub fn primary(&self) -> &Found {
        self.init_stop().unwrap_or(&self.0[0])
    }

    /// The failure TLC's `-continue` stops at while it is still computing the initial states,
    /// past the false invariants an initial state broke before it
    pub fn init_stop(&self) -> Option<&Found> {
        self.tlc_stop()
            .filter(|s| s.failure.expanded_at(s.depth) == 0 || s.stops_in_init())
    }

    /// The failure TLC's `-continue` stops at: it searches past a state that fails an
    /// invariant, but stops at the first deadlock or error. The runner's replay in one
    /// worker's order names it where it ran. Otherwise TLC checks a state's invariants as it
    /// generates the state, expanding the state before, and finds a deadlock or an error
    /// computing a successor as it expands the trace's last state, so the earliest level
    /// expanded decides, then the state the search expanded first in it; from one state, a
    /// deadlock before an invariant's error before a successor's
    pub fn tlc_stop(&self) -> Option<&Found> {
        if let Some(stop) = self
            .0
            .iter()
            .find(|f| matches!(f.placed, Some(Placed::Stop(_))))
        {
            return Some(stop);
        }
        let rank = |f: &Found| match f.failure {
            Failure::Deadlock => 0,
            _ if f.failure.on_a_state() => 1,
            _ => 2,
        };
        self.0
            .iter()
            .filter(|f| !matches!(f.failure, Failure::Invariant(_)))
            .min_by(|a, b| a.met_before(b).then(rank(a).cmp(&rank(b))))
    }

    /// The failures TLC's `-continue` reports: the false invariants found before it stops,
    /// as the runner's replay placed them or, without one, up to the level it stops at, and
    /// what it stops at
    pub fn tlc_reported(&self) -> Vec<&Found> {
        let stop = self.tlc_stop();
        self.0
            .iter()
            .filter(|f| match (stop, &f.failure, f.placed) {
                (None, _, _) => true,
                (Some(_), Failure::Invariant(_), Some(p)) => p == Placed::Before,
                (Some(s), Failure::Invariant(_), None) => f.met_before(s).is_le(),
                (Some(s), _, _) => std::ptr::eq(*f, s),
            })
            .collect()
    }

    /// TLC's totals where its `-continue` stops: past Init's states, the ones at the failure it
    /// stops at; None where it stops at none, as it searches every state then, or stops inside
    /// Init, where the search's own totals stand. An error when the runner gave none for the
    /// stop, as a search that spilled to disk, or that a fork too wide to count stops, does not
    pub fn tlc_totals(&self) -> Result<Option<BfsTotals>, String> {
        let Some(stop) = self.tlc_stop() else {
            return Ok(None);
        };
        if self.init_stop().is_some() {
            return Ok(None);
        }
        let totals = match stop.placed {
            Some(Placed::Stop(t)) => Some(t),
            _ => None,
        };
        totals.map(Some).ok_or_else(|| {
            let what = match stop.failure.name() {
                Some(n) => format!("{} {n}", stop.failure.kind().replace('_', " ")),
                None => stop.failure.kind().replace('_', " "),
            };
            format!(
                "the --continue search cannot tell TLC's totals where -continue stops at the {what}, as its replay to the stop ends at --trace-limit and cannot run once the search spills to disk or a fork too wide to count stops it, so it prints none rather than the whole search's"
            )
        })
    }

    /// Two false invariants met at the same depth where at least one kept no discovery place
    /// (as happens once a continued search spills to disk), so their order in TLC's
    /// single-worker BFS is not known
    fn unordered_invariants(&self) -> Option<String> {
        let mut by_depth: std::collections::BTreeMap<u64, Vec<&Found>> = Default::default();
        for f in &self.0 {
            if matches!(f.failure, Failure::Invariant(_)) {
                by_depth.entry(f.depth).or_default().push(f);
            }
        }
        for (depth, invs) in by_depth {
            if invs.len() > 1 && invs.iter().any(|f| f.first.is_none()) {
                let first = invs[0].failure.name().unwrap_or("invariant");
                let second = invs[1].failure.name().unwrap_or("invariant");
                return Some(format!(
                    "the --continue search kept no order among the states it expanded at depth {}, \
                     as it does once it spills to disk, so it cannot tell whether TLC's -continue \
                     meets invariant {} or invariant {} first",
                    depth.saturating_sub(1),
                    first,
                    second
                ));
            }
        }
        None
    }

    /// Why the search's order cannot settle what TLC's `-continue` reports: another failure
    /// met in the level that TLC stops in, where the search kept no place for one of the
    /// two (the spill tier keeps none), may come before the stop or after it, or two false
    /// invariants at the same depth in a completed search where at least one kept no discovery
    /// place. The runner's replay in one worker's order settles a stop where it ran
    pub fn unordered(&self) -> Option<String> {
        let Some(stop) = self.tlc_stop() else {
            return self.unordered_invariants();
        };
        if stop.placed.is_some() {
            return None;
        }
        let level = |f: &Found| f.failure.expanded_at(f.depth);
        let other = self.0.iter().find(|f| {
            !std::ptr::eq(*f, stop)
                && level(f) == level(stop)
                && (f.first.is_none() || stop.first.is_none())
        })?;
        let what = |f: &Found| match f.failure.name() {
            Some(n) => format!("{} {n}", f.failure.kind().replace('_', " ")),
            None => f.failure.kind().replace('_', " "),
        };
        Some(format!(
            "the --continue search kept no order among the states it expanded at depth {}, as \
             it does once it spills to disk, so it cannot tell whether TLC's -continue meets the \
             {} or the {} first",
            level(stop),
            what(stop),
            what(other)
        ))
    }

    pub fn all(&self) -> &[Found] {
        &self.0
    }

    /// What these failures come to once TLC's `-continue` stop is placed. Past Init's states:
    /// the stop's verdict, trace and totals with the false invariants before it, or a refusal
    /// where the search could not place it, as one that spilled to disk cannot; otherwise the
    /// failures themselves, as the search ran to its end or stopped inside Init (refusing when
    /// same-depth invariants lost their discovery order after spilling). A trace the search
    /// kept for the stop is TLC's, as the search placed the stop in one worker's order
    pub fn settle(self, counter: Counter) -> Settled {
        // TLC stops inside Init, before any search the replay orders
        if self.init_stop().is_some() {
            return Settled::Ran(self);
        }
        let Some(stop) = self.tlc_stop() else {
            if let Some(why) = self.unordered_invariants() {
                return Settled::Stopped(Box::new(StoppedAt {
                    verdict: Stop::new(StopKind::Runner, why)
                        .with_hint(CONTINUE_PLACE_HINT)
                        .into(),
                    trace: None,
                    trace_text: None,
                    stop: None,
                }));
            }
            return Settled::Ran(self);
        };
        let Some(Placed::Stop(totals)) = stop.placed else {
            let why = self
                .unordered()
                .or_else(|| self.tlc_totals().err())
                .unwrap_or_else(|| {
                    "the --continue search could not place where TLC's -continue stops".into()
                });
            return Settled::Stopped(Box::new(StoppedAt {
                verdict: Stop::new(StopKind::Runner, why)
                    .with_hint(CONTINUE_PLACE_HINT)
                    .into(),
                trace: None,
                trace_text: None,
                stop: None,
            }));
        };
        let verdict = stop.failure.verdict();
        // the error TLC printed at the state it then found deadlocked, which the search
        // records first at the same place
        let raised = match verdict {
            Verdict::Deadlock => self.0.iter().find_map(|f| match f.placed {
                Some(Placed::Before) if f.failure.raised_before_deadlock() => {
                    match f.failure.verdict() {
                        Verdict::Error(e) => Some(e),
                        _ => None,
                    }
                }
                _ => None,
            }),
            _ => None,
        };
        let before = self
            .0
            .iter()
            .filter(|f| matches!(f.failure, Failure::Invariant(_)))
            .filter(|f| f.placed == Some(Placed::Before))
            .cloned()
            .collect();
        Settled::Stopped(Box::new(StoppedAt {
            verdict,
            trace: stop.trace.clone(),
            trace_text: stop.trace_text.clone(),
            stop: Some(ContinueStop {
                totals,
                counter,
                before,
                raised,
            }),
        }))
    }
}

/// Why a check stopped without a verdict
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stop {
    pub kind: StopKind,
    pub message: String,
    pub hint: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopKind {
    /// Bad arguments
    Usage,
    /// The spec is missing, or SANY rejects it: TLC's exit 150
    Spec,
    /// The cfg is missing, does not parse, or names what the spec does not define: TLC's
    /// exit 151
    Config,
    /// The generator refused the spec, usually naming an unsupported construct
    Generation,
    /// Compiling the runner or the GPU kernels failed
    Build,
    /// `--gpu` without a usable GPU or cuda-oxide toolchain
    GpuUnavailable,
    /// The fingerprint table, frontier or compact set filled up
    Capacity,
    /// A level failed past the CPU search's replay limit under `--compact`, `--spill` or
    /// several threads, so warpspec cannot recount TLC's totals at the failure and reports none
    RecountLimit,
    /// The compiled pipeline cannot tell TLC's answer, which hangs on what only the
    /// interpreter models, such as how TLC splits `Next` into actions or which traces its
    /// `-continue` prints; the default check hands it to tier 0
    Unsettled,
    /// The runner failed in a way the CLI does not recognise
    Runner,
}

impl Serialize for StopKind {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.abi_kind().as_wire())
    }
}

impl StopKind {
    pub const fn abi_kind(self) -> warpspec_abi::StopKind {
        match self {
            Self::Usage => warpspec_abi::StopKind::Usage,
            Self::Spec => warpspec_abi::StopKind::Spec,
            Self::Config => warpspec_abi::StopKind::Config,
            Self::Generation => warpspec_abi::StopKind::Generation,
            Self::Build => warpspec_abi::StopKind::Build,
            Self::GpuUnavailable => warpspec_abi::StopKind::GpuUnavailable,
            Self::Capacity => warpspec_abi::StopKind::Capacity,
            Self::RecountLimit => warpspec_abi::StopKind::RecountLimit,
            // the wire and exit keep a runner stop's, which only the hand-off tells apart
            Self::Unsettled | Self::Runner => warpspec_abi::StopKind::Runner,
        }
    }

    /// The exit code of a check that stopped for this reason: TLC's for a spec or cfg TLC
    /// rejects too, and 1 for the rest, which TLC has no code for
    pub fn exit_code(self) -> u8 {
        self.abi_kind().exit_code()
    }
}

impl Stop {
    pub fn new(kind: StopKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            hint: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }
}

impl std::fmt::Display for Stop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)?;
        if let Some(h) = &self.hint {
            write!(f, " ({h})")?;
        }
        Ok(())
    }
}

impl Verdict {
    /// Retain the unexpanded initial states when a continued search stops in Init
    pub fn continued(found: Violations, mut stats: Stats) -> Self {
        if found.init_stop().is_some() {
            stats.search.queue = stats.distinct;
        }
        Self::Violations {
            found,
            stats,
            after: AfterContinue::Held,
        }
    }

    /// The invariant whose evaluation stopped TLC and the replay that determines its
    /// exit. A continued search can report a different failure first in its JSON
    pub fn stopping_replay(&self) -> Option<(&str, &InvariantReplay)> {
        match self {
            Self::Error(EvalError::Invariant { name, replay }) => Some((name, replay)),
            Self::Violations { found, .. } => {
                let stop = found.tlc_stop()?;
                if !matches!(stop.placed, Some(Placed::Stop(_))) {
                    return None;
                }
                match &stop.failure {
                    Failure::Evaluation {
                        name,
                        on: EvaluatedOn::Later(raised),
                    } => Some((name, &raised.replay)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The public exit after the postcondition pass. A constant simulation postcondition
    /// is a configuration error regardless of the search result
    pub fn report_exit(
        &self,
        mode: Mode,
        post: Option<&crate::postcondition::PostconditionReport>,
    ) -> u8 {
        if mode == Mode::Simulate && post.is_some_and(|p| p.constant_error().is_some()) {
            return 151;
        }
        self.exit_code(mode)
    }

    /// The failure described by a continued search's public violation and error fields
    pub fn reported(&self) -> std::borrow::Cow<'_, Self> {
        match self {
            Self::Violations { found, .. } => {
                std::borrow::Cow::Owned(found.primary().failure.verdict())
            }
            _ => std::borrow::Cow::Borrowed(self),
        }
    }

    /// Resolve the order and exit of TLC's continued search before rendering any messages
    pub fn for_tlc(self, mode: Mode, continuing: bool) -> Self {
        if continuing && let Self::Violations { found, .. } = &self {
            if let Some(why) = found.unordered().or_else(|| found.tlc_totals().err()) {
                return Stop::new(StopKind::Capacity, why)
                    .with_hint("give the search the memory to hold its fingerprints, or run without -continue")
                    .into();
            }
            if mode == Mode::Exhaustive
                && let Some(why) = found.tlc_stop().and_then(|f| f.failure.unsettled_exit())
            {
                return Stop::new(
                    StopKind::Runner,
                    format!("cannot give the code TLC's -continue exits with: {why}"),
                )
                .with_hint("check this spec with WARPSPEC_CPU_BACKEND=interp, or with TLC")
                .into();
            }
        }
        self
    }

    /// Whether the search stopped on an error computing a successor that TLC raises too, or a
    /// `--continue` search found only such errors; an overflow its trace names no site for is
    /// counted, as a model whose Next is only TLC's error has no other
    pub fn computing_a_successor_failed(&self) -> bool {
        match self {
            Self::Error(EvalError::Next {
                raised: Raised::Error,
                ..
            })
            | Self::EncodingLimit(OverflowSite::Next {
                site: None | Some(0),
                ..
            }) => true,
            Self::Violations { found, .. } => found.all().iter().all(|f| {
                matches!(
                    f.failure,
                    Failure::Next {
                        raised: Raised::Error,
                        ..
                    } | Failure::EncodingOverflow(None)
                )
            }),
            _ => false,
        }
    }

    /// TLC's exit code for this result (`EC.ExitStatus`) in a check of `mode`, and 1 when the
    /// check stopped for a reason TLC has no code for
    pub fn exit_code(&self, mode: Mode) -> u8 {
        match self {
            Self::Passed(_) | Self::Simulated | Self::Built => 0,
            Self::PostconditionFailed { constant: true, .. } => 255,
            Self::PostconditionFailed { .. } => 10,
            Self::Deadlock => 11,
            Self::Violated { .. } => 12,
            Self::PropertyViolated { kind, .. } if kind == "safety_temporal" => 12,
            // TLC files a violated initial-state or action property with liveness
            Self::PropertyViolated { .. } | Self::LivenessViolated { .. } => 13,
            Self::Error(e) => e.exit_code(mode),
            // warpspec's own limit, which TLC has no code for
            Self::EncodingLimit(_) => 1,
            Self::Stopped(s) => s.kind.exit_code(),
            // `warpspec check --continue` exits as its report ranks its failures
            Self::Violations { .. } => {
                self.continue_exit_code(ContinueExitPolicy::RankedPrimary, mode)
            }
            Self::Paused { .. } => 3,
        }
    }

    /// The exit code of a run that went on past its failures, as `policy` picks the failure
    /// that sets it: the highest-ranked one, or the one TLC's `-continue` stops at, past any
    /// number of violated invariants, which exits 0 when nothing else failed, a POSTCONDITION
    /// after the search included. Any other verdict exits with its own code
    pub fn continue_exit_code(&self, policy: ContinueExitPolicy, mode: Mode) -> u8 {
        match (self, policy) {
            (Self::Violations { found, .. }, ContinueExitPolicy::RankedPrimary) => {
                found.primary().failure.ranked_exit(mode)
            }
            // a search TLC stopped exits as that failure, and one that ran to its end as the
            // POSTCONDITIONs checked after it
            (Self::Violations { found, after, .. }, ContinueExitPolicy::TlcLastRaise) => {
                match (found.tlc_stop(), after) {
                    (Some(f), _) => f.failure.verdict().exit_code(mode),
                    (None, AfterContinue::Held) => 0,
                    (None, AfterContinue::Failed) => 10,
                    (None, AfterContinue::Constant) => 255,
                    (None, AfterContinue::Refused) => StopKind::Generation.exit_code(),
                }
            }
            (v, _) => v.exit_code(mode),
        }
    }

    /// The `result` field of the JSON report
    pub fn label(&self) -> &'static str {
        match self {
            Self::Passed(_) | Self::Simulated => "ok",
            Self::Violated { .. }
            | Self::PropertyViolated { .. }
            | Self::LivenessViolated { .. }
            | Self::PostconditionFailed { .. } => "violation",
            Self::Deadlock => "deadlock",
            Self::Error(_) => "error",
            Self::EncodingLimit(_) | Self::Stopped(_) => "stopped",
            Self::Built => "built",
            Self::Violations { found, .. } => found.primary().failure.verdict().label(),
            Self::Paused { .. } => "paused",
        }
    }

    /// This verdict with `other`'s counts and timings in place of its own, where both carry
    /// them: a GPU search's failure that the CPU runner reran for its trace reports the GPU
    /// search, as the check's timings do
    pub fn with_stats_of(mut self, other: &Verdict) -> Self {
        if let (
            Self::PropertyViolated { stats, .. } | Self::LivenessViolated { stats, .. },
            Some(s),
        ) = (&mut self, other.stats())
        {
            *stats = Some(Box::new(s.clone()));
        }
        self
    }

    pub fn stats(&self) -> Option<&Stats> {
        match self {
            Self::Passed(s) | Self::Violations { stats: s, .. } | Self::Paused { stats: s, .. } => {
                Some(s)
            }
            Self::PropertyViolated { stats, .. }
            | Self::LivenessViolated { stats, .. }
            | Self::PostconditionFailed { stats, .. } => stats.as_deref(),
            _ => None,
        }
    }
}

impl From<Stop> for Verdict {
    fn from(s: Stop) -> Self {
        Self::Stopped(s)
    }
}

/// For the paths that box a verdict, as it is large and failure is their rare case
impl From<Stop> for Box<Verdict> {
    fn from(s: Stop) -> Self {
        Box::new(Verdict::Stopped(s))
    }
}

/// Removes ANSI escape sequences, which color-eyre writes even into a pipe
pub fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' && chars.peek() == Some(&'[') {
            chars.next();
            // parameters and intermediates, then one final byte in @..~
            for d in chars.by_ref() {
                if ('@'..='~').contains(&d) {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// A color-eyre report on stderr split into what the program printed before it and the
/// error's message chain, outermost first
#[derive(Debug, Default)]
pub struct EyreReport {
    pub before: Vec<String>,
    pub chain: Vec<String>,
}

impl EyreReport {
    pub fn parse(stderr: &str) -> Self {
        let text = strip_ansi(stderr);
        let lines: Vec<&str> = text.lines().collect();
        // color-eyre writes `Error:` on its own line before numbered frames (`   0: ...`);
        // a TLC counterexample trace printed earlier on stderr starts with `Error: Invariant ...`
        // or `Error: Deadlock reached.`, so prefer the last bare `Error:` header
        let at = lines
            .iter()
            .rposition(|l| l.trim() == "Error:")
            .or_else(|| lines.iter().rposition(|l| l.starts_with("Error:")));
        let Some(at) = at else {
            // a panic or a crash: keep the tail as the message
            let tail: Vec<String> = lines
                .iter()
                .rev()
                .filter(|l| !l.trim().is_empty())
                .take(3)
                .map(|l| l.trim().to_string())
                .collect();
            return Self {
                before: Vec::new(),
                chain: tail.into_iter().rev().collect(),
            };
        };

        let before = lines[..at].iter().map(|l| l.to_string()).collect();
        let mut chain = Vec::new();
        let inline = lines[at]["Error:".len()..].trim();
        if !inline.is_empty() {
            chain.push(inline.to_string());
        }
        for l in &lines[at + 1..] {
            let t = l.trim();
            if t.is_empty() || t == "Location:" {
                if chain.is_empty() {
                    continue;
                }
                break;
            }
            // `   0: message`; a message continued over lines has no number
            match t
                .split_once(": ")
                .filter(|(n, _)| n.chars().all(|c| c.is_ascii_digit()))
            {
                Some((_, msg)) => chain.push(msg.to_string()),
                None => match chain.last_mut() {
                    Some(last) => {
                        last.push(' ');
                        last.push_str(t);
                    }
                    None => chain.push(t.to_string()),
                },
            }
        }
        Self { before, chain }
    }

    pub fn message(&self) -> String {
        if self.chain.is_empty() {
            "no error message".to_string()
        } else {
            self.chain.join(": ")
        }
    }
}

/// The verdict of a failed generator run that exited with `status`, from the typed failure and
/// hint its `--meta-out` record names. Only a run that crashed names none, so its stderr's
/// tail is the message, as display text
pub fn generator_failure(meta: &GenMeta, stderr: &[u8], status: Option<i32>) -> Verdict {
    let msg = match &meta.failure {
        Some(GenFailure::ActionSplit(m)) => return Verdict::Error(EvalError::Spec(m.clone())),
        Some(GenFailure::Spec(m)) => return Stop::new(StopKind::Spec, m.clone()).into(),
        Some(GenFailure::Config(m)) => return Stop::new(StopKind::Config, m.clone()).into(),
        Some(GenFailure::TooBig { numeral, in_cfg }) => {
            return Verdict::Error(EvalError::NumberTooBig {
                numeral: numeral.clone(),
                in_cfg: *in_cfg,
            });
        }
        Some(GenFailure::Init(m)) => return Verdict::Error(EvalError::Init(m.clone())),
        Some(GenFailure::InitInteger(error)) => {
            return Verdict::Error(EvalError::Int {
                at: OverflowAt::Init,
                error: error.clone(),
            });
        }
        Some(GenFailure::Assumption(m)) => return Verdict::Error(EvalError::Assumption(m.clone())),
        Some(GenFailure::InvariantLevel { invariant }) => {
            return Verdict::Error(EvalError::InvariantLevel(invariant.clone()));
        }
        Some(GenFailure::Tautology) => return Verdict::Error(EvalError::Tautology),
        Some(GenFailure::Temporal { property, failure }) => {
            return Verdict::Error(EvalError::Temporal {
                property: property.clone(),
                failure: failure.clone(),
            });
        }
        Some(GenFailure::DrawReplay(m) | GenFailure::Other(m)) => m.clone(),
        None => {
            let tail = EyreReport::parse(&String::from_utf8_lossy(stderr)).message();
            match status {
                Some(code) => format!("the generator stopped with exit code {code}: {tail}"),
                None => format!("the generator was killed by a signal: {tail}"),
            }
        }
    };
    let hint = match meta.hint {
        Some(GenHint::MissingModule) => {
            Some("pass the directory holding it with --lib, such as CommunityModules/modules")
        }
        Some(GenHint::SkipLiveness) => Some("rerun with --skip-liveness to check safety only"),
        None => None,
    };
    let stop = Stop::new(StopKind::Generation, msg);
    Verdict::Stopped(match hint {
        Some(h) => stop.with_hint(h),
        None => stop,
    })
}

/// What the runner printed: its verdict, the raw JSON summary when it finished, any
/// counterexample (a safety trace or a liveness lasso as structured JSON, and TLC-format
/// text), and the lines it wrote to stderr before any error or counterexample, such as level
/// progress
#[derive(Debug)]
pub struct RunnerOutcome {
    pub verdict: Verdict,
    pub raw: Option<Value>,
    /// Private path for interpreter verification, never part of the public runner summary
    pub verification_trace: Option<Value>,
    /// Private inputs for postconditions, never part of the public runner record
    pub recovery_regs: Option<std::collections::BTreeMap<i64, i64>>,
    /// Lines emitted after the worker trace during diagnostic replay
    pub stack_prints: Vec<String>,
    /// The states of a safety counterexample
    pub trace: Option<Value>,
    /// The stem, cycle and closing step of a liveness counterexample
    pub lasso_trace: Option<Value>,
    pub trace_text: Option<String>,
    pub log: Vec<String>,
    /// A simulation's counts, which it reports whether or not a behavior failed
    pub simulation: Option<SimRun>,
    /// What a depth-first search counted before a failure stopped it; no other search
    /// reports its counts with a failure
    pub stopped_dfid: Option<Stats>,
    /// TLC's totals where a failure stopped a breadth-first search
    pub stopped_bfs: Option<StopTotals>,
    /// What Print and PrintT printed as the search ran, one line each
    pub prints: Vec<String>,
    /// Why TLC fails (or may fail) rebuilding the trace's last step, after the states before it
    pub trace_rebuild: Option<TraceRebuild>,
    /// The runner's `then_deadlocked`: the error computing a successor stopped the state's
    /// expansion before Next generated any successor, with deadlock checking, so TLC checked
    /// the state for a deadlock too and ran the POSTCONDITIONs
    pub then_deadlocked: bool,
    /// Whether the failing level also observed an encoding overflow in Next beside a failed
    /// invariant (from the typed `runner_stop` record)
    pub level_overflow: bool,
}

/// TLC's totals where a failure stopped a breadth-first search, typed by who counted them,
/// so the JSON report keeps tier 0's apart from a compiled search's
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StopTotals {
    /// Tier 0's, counted at the failure as TLC counts them: the failing successor generated
    /// and distinct but not queued, the rest of the level queued
    Tier0(BfsTotals),
    /// The compiled runner's: one-worker TLC's where it placed the stop, or, for a GPU search
    /// that traces its own stop, the counts as the failing level started
    Compiled(BfsTotals),
    /// The ordered prefix of a continued run up to where TLC's `-continue` stops. The full
    /// search's counts and traces do not apply here
    Interrupted(ContinueStop),
    /// warpspec cannot give them, for this reason; never the counts the failing level started
    /// from, which are not TLC's
    Unknown(String),
}

impl StopTotals {
    /// The runner's `stopped_bfs` object, or its `stopped_bfs_unknown` reason
    fn of(v: &Value) -> Option<Self> {
        match v.get("stopped_bfs_unknown").and_then(Value::as_str) {
            Some(why) => Some(Self::Unknown(why.to_string())),
            None => v
                .get("stopped_bfs")
                .and_then(BfsTotals::of)
                .map(Self::Compiled),
        }
    }

    /// The totals, when warpspec knows them, whichever tier counted them
    pub fn exact(&self) -> Option<BfsTotals> {
        match self {
            Self::Tier0(t) | Self::Compiled(t) => Some(*t),
            Self::Interrupted(stop) => Some(stop.totals),
            Self::Unknown(_) => None,
        }
    }

    /// Tier 0's totals at the failure, when these are they
    pub fn tier0(&self) -> Option<BfsTotals> {
        match self {
            Self::Tier0(t) => Some(*t),
            Self::Interrupted(stop) if stop.counter == Counter::Tier0 => Some(stop.totals),
            Self::Compiled(_) | Self::Interrupted(_) | Self::Unknown(_) => None,
        }
    }

    /// A compiled search's totals, when these are they
    pub fn compiled(&self) -> Option<BfsTotals> {
        match self {
            Self::Compiled(t) => Some(*t),
            Self::Interrupted(stop) if stop.counter == Counter::Compiled => Some(stop.totals),
            Self::Tier0(_) | Self::Interrupted(_) | Self::Unknown(_) => None,
        }
    }
}

/// Which search counted a breadth-first search's totals, which the JSON report keeps apart
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Counter {
    /// The interpreter's
    Tier0,
    /// A compiled runner's
    Compiled,
}

/// Where TLC's `-continue` stops a continued search past Init's states, as one worker's
/// ordered search placed it. The stop's verdict and its verified trace are the report's own;
/// [`StoppedAt`] hands all of them over together
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinueStop {
    /// TLC's totals at the stop
    pub totals: BfsTotals,
    pub counter: Counter,
    /// The false invariants TLC reported before it stopped, in the order it reports them.
    /// One with a single-state trace failed in an initial state ([`Found::in_init`])
    pub before: Vec<Found>,
    /// The error computing the deadlocked state's first successor that TLC printed before the
    /// deadlock it stops at: with `-continue` and deadlock checking, an error before Next
    /// generates any successor is followed by TLC's deadlock check on the same state, and
    /// both print the trace to that state
    pub raised: Option<EvalError>,
}

impl ContinueStop {
    /// The names of the false invariants TLC reported before it stopped
    pub fn before_names(&self) -> Vec<&str> {
        self.before
            .iter()
            .filter_map(|f| f.failure.name())
            .collect()
    }
}

/// What a continued search comes to where TLC's `-continue` stops past Init's states: the
/// verdict there, its verified trace, and the totals and earlier failures of [`ContinueStop`],
/// which `check`, `tlc` and the POSTCONDITION all read. A stop warpspec cannot place or verify
/// is a refusal, with the stop where the order was known
#[derive(Clone, Debug)]
pub struct StoppedAt {
    pub verdict: Verdict,
    pub trace: Option<Value>,
    pub trace_text: Option<String>,
    pub stop: Option<ContinueStop>,
}

/// What a continued search's failures come to
#[derive(Clone, Debug)]
pub enum Settled {
    /// The search ran past its violations to its end, or stopped inside Init, where its own
    /// totals stand
    Ran(Violations),
    /// TLC's `-continue` stops at a failure past Init's states
    Stopped(Box<StoppedAt>),
}

/// A breadth-first search's counts at one point
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BfsTotals {
    /// The depth TLC reports
    pub depth: u64,
    pub generated: u64,
    pub distinct: u64,
    /// States left to expand
    pub queue: u64,
    /// What Init gave, once it was done
    pub init: Option<InitTotals>,
}

/// The totals, with `init` null while Init was not done. Once it was, `init_generated` is
/// written beside `init` even where they agree, as the compiled runner writes them, so a
/// stop reads the same whichever tier counted it
impl Serialize for BfsTotals {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut m = s.serialize_map(None)?;
        m.serialize_entry("depth", &self.depth)?;
        m.serialize_entry("generated", &self.generated)?;
        m.serialize_entry("distinct", &self.distinct)?;
        m.serialize_entry("queue", &self.queue)?;
        match &self.init {
            Some(i) => {
                m.serialize_entry("init", &i.distinct)?;
                m.serialize_entry("init_generated", &i.generated)?;
            }
            None => m.serialize_entry("init", &None::<u64>)?,
        }
        m.end()
    }
}

impl BfsTotals {
    /// TLC's totals after an error inside Init, at depth 1 with the distinct states on the
    /// queue and no count of initial states, as Init never finished
    pub fn of_init_cutoff(c: warpspec_lir::meta::InitCutoff) -> Self {
        BfsTotals {
            depth: 1,
            generated: c.generated,
            distinct: c.distinct,
            queue: c.distinct,
            init: None,
        }
    }

    /// TLC's totals when a GPU search's `stop` ended it inside Init with an error TLC reports
    /// them after ([`warpspec_lir::meta::ModelMeta::init_totals`]): none after a false
    /// invariant there, whose Init phase still picks the one-state trace
    pub fn of_stop(
        meta: &warpspec_lir::meta::ModelMeta,
        stop: &warpspec_lir::meta::Stop,
    ) -> Option<Self> {
        meta.init_totals(stop).map(Self::of_init_cutoff)
    }
}

impl BfsTotals {
    /// The runner's `stopped_bfs` object
    fn of(v: &Value) -> Option<Self> {
        let init = match (v.get("init"), v.get("init_generated")) {
            (None | Some(Value::Null), None | Some(Value::Null)) => None,
            (None, Some(_)) => return None,
            (Some(n), generated) => {
                let distinct = n.as_u64()?;
                Some(InitTotals {
                    distinct,
                    generated: match generated {
                        None => distinct,
                        Some(g) => g.as_u64()?,
                    },
                })
            }
        };
        let u = |k: &str| v.get(k).and_then(Value::as_u64);
        Some(Self {
            depth: u("depth")?,
            generated: u("generated")?,
            distinct: u("distinct")?,
            queue: u("queue")?,
            init,
        })
    }
}

/// The lines Print and PrintT printed, which the runner writes to stdout after `print: `
/// (host/src/rt.rs)
pub fn runner_prints(stdout: &str) -> Vec<String> {
    stdout
        .lines()
        .filter_map(|l| l.strip_prefix("print: "))
        .map(str::to_string)
        .collect()
}

// Compile-time lock keeping unowned GPU crate search error masks synchronized with warpspec-abi
// until warpspec-gpu consumes warpspec-abi directly
const _: () = {
    assert!(warpspec_cuda::search::ERR_INVARIANT == warpspec_abi::ERR_INVARIANT);
    assert!(warpspec_cuda::search::ERR_FRONTIER_FULL == warpspec_abi::ERR_FRONTIER_FULL);
    assert!(warpspec_cuda::search::ERR_ENCODING == warpspec_abi::ERR_ENCODING);
    assert!(warpspec_cuda::search::ERR_TABLE_FULL == warpspec_abi::ERR_TABLE_FULL);
    assert!(warpspec_cuda::search::ERR_DEADLOCK == warpspec_abi::ERR_DEADLOCK);
    assert!(warpspec_cuda::search::ERR_SET_FULL == warpspec_abi::ERR_SET_FULL);
};

#[cfg(all(target_os = "macos", feature = "metal"))]
const _: () = {
    assert!(warpspec_metal::bfs::ERR_INVARIANT == warpspec_abi::ERR_INVARIANT);
    assert!(warpspec_metal::bfs::ERR_FRONTIER_FULL == warpspec_abi::ERR_FRONTIER_FULL);
    assert!(warpspec_metal::bfs::ERR_ENCODING == warpspec_abi::ERR_ENCODING);
    assert!(warpspec_metal::bfs::ERR_TABLE_FULL == warpspec_abi::ERR_TABLE_FULL);
    assert!(warpspec_metal::bfs::ERR_DEADLOCK == warpspec_abi::ERR_DEADLOCK);
    assert!(warpspec_metal::bfs::ERR_SET_FULL == warpspec_abi::ERR_SET_FULL);
};

/// Classifies a typed `runner_stop` JSON record emitted by `warpspec-host` using
/// `warpspec-abi`'s [`warpspec_abi::StopReason`] without inspecting stderr.
/// Returns `(verdict, level_overflow)`.
fn classify_runner_stop(stop: &Value, raw: Option<&Value>) -> (Verdict, bool) {
    use warpspec_abi::{
        CapacityKind, CheckerCauseKind, ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL,
        ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL, InvFailureKind, RaisedOn, StopReason,
    };

    let Some(kind) = stop
        .get("kind")
        .and_then(Value::as_str)
        .and_then(StopReason::from_wire)
    else {
        return (
            Stop::new(
                StopKind::Runner,
                format!("unrecognized runner_stop: {stop}"),
            )
            .into(),
            false,
        );
    };
    let msg = || {
        stop.get("message")
            .and_then(Value::as_str)
            .unwrap_or("runner stopped")
            .to_string()
    };
    let declared_level_overflow = match stop.get("level_overflow") {
        None => None,
        Some(v) => match v.as_bool() {
            Some(b) => Some(b),
            None => {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop non-boolean level_overflow: {stop}"),
                    )
                    .into(),
                    false,
                );
            }
        },
    };

    const KNOWN_ERRORS: u64 = ERR_INVARIANT
        | ERR_FRONTIER_FULL
        | ERR_ENCODING
        | ERR_TABLE_FULL
        | ERR_DEADLOCK
        | ERR_SET_FULL;

    match kind {
        StopReason::CheckerStop => {
            let Some(other_errors) = stop.get("other_errors").and_then(Value::as_u64) else {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_stop missing other_errors: {stop}"),
                    )
                    .into(),
                    false,
                );
            };
            if other_errors & !KNOWN_ERRORS != 0 {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_stop unknown other_errors bits: {stop}"),
                    )
                    .into(),
                    false,
                );
            }
            let level_overflow = (other_errors & ERR_ENCODING) != 0;
            if declared_level_overflow.is_some_and(|b| b != level_overflow) {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_stop level_overflow disagrees with other_errors: {stop}"),
                    )
                    .into(),
                    false,
                );
            }
            let Some(cause) = stop.get("cause") else {
                return (
                    Stop::new(StopKind::Runner, "runner_stop checker_stop missing cause").into(),
                    level_overflow,
                );
            };
            let Some(cause_kind) = cause
                .get("kind")
                .and_then(Value::as_str)
                .and_then(CheckerCauseKind::from_wire)
            else {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("invalid checker_stop cause: {cause}"),
                    )
                    .into(),
                    level_overflow,
                );
            };
            let allowed_other = (KNOWN_ERRORS & !warpspec_abi::SPEC_ERRORS)
                | if cause_kind == CheckerCauseKind::Invariant {
                    ERR_ENCODING
                } else {
                    0
                };
            if other_errors & !allowed_other != 0 {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_stop contradictory other_errors for {cause_kind:?}: {stop}"),
                    )
                    .into(),
                    false,
                );
            }
            let verdict = match cause_kind {
                CheckerCauseKind::Deadlock => Verdict::Deadlock,
                CheckerCauseKind::EncodingOverflow => next_failure(raw),
                CheckerCauseKind::Invariant => {
                    let Some(name) = cause
                        .get("name")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(str::to_string)
                    else {
                        return (
                            Stop::new(
                                StopKind::Runner,
                                format!("runner_stop invariant missing name: {cause}"),
                            )
                            .into(),
                            level_overflow,
                        );
                    };
                    match cause
                        .get("invariant_kind")
                        .and_then(Value::as_str)
                        .and_then(InvFailureKind::from_wire)
                    {
                        Some(InvFailureKind::Violated) => Verdict::Violated { property: name },
                        Some(InvFailureKind::Overflow) => {
                            Verdict::EncodingLimit(OverflowSite::Invariant(name))
                        }
                        Some(InvFailureKind::EvalError) => {
                            let Some(raised_on) = cause
                                .get("raised_on")
                                .and_then(Value::as_str)
                                .and_then(RaisedOn::from_wire)
                            else {
                                return (
                                    Stop::new(
                                        StopKind::Runner,
                                        format!("runner_stop invariant invalid raised_on: {cause}"),
                                    )
                                    .into(),
                                    level_overflow,
                                );
                            };
                            match raised_on {
                                RaisedOn::Initial => Verdict::Error(EvalError::InitInvariant(name)),
                                RaisedOn::Pruned => match keep_call_stack_of(raw) {
                                    Ok(keep_call_stack) => {
                                        Verdict::Error(EvalError::PrunedInvariant {
                                            name,
                                            cause: PrunedCause::Eval,
                                            keep_call_stack,
                                        })
                                    }
                                    Err(stop) => stop.into(),
                                },
                                RaisedOn::Kept | RaisedOn::Unknown => match keep_call_stack_of(raw)
                                {
                                    Ok(KeepCallStack::Cleared) => {
                                        Verdict::Error(EvalError::Invariant {
                                            name,
                                            replay: InvariantReplay::Skipped,
                                        })
                                    }
                                    Ok(KeepCallStack::Kept) => match InvariantReplay::of_runner(
                                        raw.and_then(|r| r.get("replay")),
                                    ) {
                                        Ok(replay) => {
                                            Verdict::Error(EvalError::Invariant { name, replay })
                                        }
                                        Err(stop) => stop.into(),
                                    },
                                    Err(stop) => stop.into(),
                                },
                            }
                        }
                        None => Stop::new(
                            StopKind::Runner,
                            format!("invalid invariant cause: {cause}"),
                        )
                        .into(),
                    }
                }
            };
            (verdict, level_overflow)
        }
        StopReason::CheckerBits => {
            let Some(err) = stop.get("errors").and_then(Value::as_u64) else {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_bits missing errors: {stop}"),
                    )
                    .into(),
                    false,
                );
            };
            if err & !KNOWN_ERRORS != 0 {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_bits unknown error bits: {stop}"),
                    )
                    .into(),
                    false,
                );
            }
            let level_overflow = (err & ERR_ENCODING) != 0;
            if declared_level_overflow.is_some_and(|b| b != level_overflow) {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!(
                            "runner_stop checker_bits level_overflow disagrees with errors: {stop}"
                        ),
                    )
                    .into(),
                    false,
                );
            }
            let cap_full = err & (ERR_FRONTIER_FULL | ERR_TABLE_FULL | ERR_SET_FULL) != 0;
            let capacity_stop = || {
                if err & ERR_FRONTIER_FULL != 0 {
                    Stop::new(StopKind::Capacity, "frontier full")
                        .with_hint(FRONTIER_HINT)
                        .into()
                } else if err & ERR_TABLE_FULL != 0 {
                    Stop::new(StopKind::Capacity, "table full")
                        .with_hint(TABLE_FULL_HINT)
                        .into()
                } else {
                    Stop::new(StopKind::Capacity, "compact set full")
                        .with_hint(TABLE_FULL_HINT)
                        .into()
                }
            };
            let verdict = if cap_full && (err & (ERR_DEADLOCK | ERR_ENCODING) != 0) {
                capacity_stop()
            } else if err & ERR_DEADLOCK != 0 {
                Verdict::Deadlock
            } else if err & ERR_INVARIANT != 0 {
                match stop
                    .get("invariant")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    Some(inv) => Verdict::Violated {
                        property: inv.to_string(),
                    },
                    None => Stop::new(
                        StopKind::Runner,
                        format!("runner_stop checker_bits invariant missing name: {stop}"),
                    )
                    .into(),
                }
            } else if err & ERR_ENCODING != 0 {
                next_failure(raw)
            } else if cap_full {
                capacity_stop()
            } else {
                Stop::new(StopKind::Runner, msg()).into()
            };
            (verdict, level_overflow)
        }
        StopReason::InitViewError => (Verdict::Error(EvalError::InitView), false),
        StopReason::InitEvalError => match stop
            .get("message")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            Some(m) => (Verdict::Error(EvalError::Init(m.to_string())), false),
            None => (
                Stop::new(
                    StopKind::Runner,
                    format!("runner_stop init_eval_error missing message: {stop}"),
                )
                .into(),
                false,
            ),
        },
        StopReason::LivenessAtomError => {
            let Some(atom) = stop
                .get("atom")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_string)
            else {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop liveness_atom_error missing atom: {stop}"),
                    )
                    .into(),
                    false,
                );
            };
            let Some(initial) = stop.get("initial").and_then(Value::as_bool) else {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop liveness_atom_error missing initial: {stop}"),
                    )
                    .into(),
                    false,
                );
            };
            let verdict = if initial {
                Verdict::Error(EvalError::InitAtom(atom))
            } else {
                Verdict::Error(EvalError::LivenessAtom { atom, raised: None })
            };
            (verdict, false)
        }
        StopReason::LivenessAtomOverflow => {
            let Some(atom) = stop
                .get("atom")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_string)
            else {
                return (
                    Stop::new(
                        StopKind::Runner,
                        format!("runner_stop liveness_atom_overflow missing atom: {stop}"),
                    )
                    .into(),
                    false,
                );
            };
            (
                Verdict::EncodingLimit(OverflowSite::LivenessAtom(atom)),
                false,
            )
        }
        StopReason::RecountLimit => (Stop::new(StopKind::RecountLimit, msg()).into(), false),
        StopReason::Capacity(cap) => {
            let hint = match cap {
                CapacityKind::TableFull => TABLE_FULL_HINT,
                CapacityKind::CompactSetFull => "raise --compact",
                CapacityKind::FrontierFull
                | CapacityKind::FrontierOverflow
                | CapacityKind::CandidateOverflow => FRONTIER_HINT,
            };
            (
                Stop::new(StopKind::Capacity, msg()).with_hint(hint).into(),
                false,
            )
        }
        StopReason::Usage => {
            let s = Stop::new(StopKind::Usage, msg());
            let s = match stop.get("hint").and_then(Value::as_str) {
                Some(h) => s.with_hint(h),
                None => s,
            };
            (s.into(), false)
        }
        StopReason::NeedSkipLiveness => (
            Stop::new(StopKind::Runner, msg())
                .with_hint("rerun with --skip-liveness to check safety only")
                .into(),
            false,
        ),
        StopReason::Unsettled => (Stop::new(StopKind::Unsettled, msg()).into(), false),
        // the generated model cannot settle this check, so auto can run the interpreter
        StopReason::TraceRecovery => (Stop::new(StopKind::Generation, msg()).into(), false),
        StopReason::RunnerError => (Stop::new(StopKind::Runner, msg()).into(), false),
    }
}

/// Whether a GPU level stop's capacity overflow (`ERR_TABLE_FULL`, `ERR_FRONTIER_FULL`, or
/// `ERR_SET_FULL`) leaves the level's spec verdict incomplete: dropped successors skip
/// `invariants_hold` (and under `SYMMETRY` or `VIEW` can also alias a dropped representative),
/// so a deadlock, encoding overflow, or unsettled invariant failure from that level cannot be
/// reported as final without settling in TLC's order.
pub(crate) fn gpu_capacity_invalidates_verdict(
    meta: &warpspec_lir::meta::ModelMeta,
    stop: &warpspec_lir::meta::Stop,
) -> bool {
    level_evidence(meta, Some(stop)).incomplete()
}

pub(crate) fn level_evidence(
    meta: &warpspec_lir::meta::ModelMeta,
    stop: Option<&warpspec_lir::meta::Stop>,
) -> warpspec_abi::check_order::LevelEvidence {
    warpspec_abi::check_order::LevelEvidence {
        errors: stop.map_or(0, |s| s.err),
        initial: stop.is_some_and(|s| s.init.is_some()),
        reduced: meta.symmetry || meta.view,
        ambiguous_invariant: warpspec_abi::check_order::invariant_needs_order(
            meta.inv_one_code,
            meta.pruned.codes().is_some(),
        ),
    }
}

/// Builds the typed `runner_stop` JSON value for a GPU search/simulation stop from `(meta, stop)`.
pub fn gpu_stop_value(
    meta: &warpspec_lir::meta::ModelMeta,
    stop: &warpspec_lir::meta::Stop,
) -> Value {
    use warpspec_abi::{
        CheckerCauseKind, ERR_ENCODING, ERR_INVARIANT, InvFailureKind, RaisedOn, SPEC_ERRORS,
        StopReason,
    };
    use warpspec_lir::meta::{ERR_INIT_VIEW, InvFailure};

    if stop.err & ERR_INIT_VIEW != 0 {
        return serde_json::json!({ "kind": StopReason::InitViewError.as_wire() });
    }
    let inv = if stop.err & ERR_INVARIANT != 0 {
        let Some(inv) = meta.inv_failure(stop.inv) else {
            return serde_json::json!({
                "kind": StopReason::RunnerError.as_wire(),
                "message": format!("undecodable GPU invariant failure code {:#x}", stop.inv),
            });
        };
        Some(inv)
    } else {
        None
    };
    let capacity = stop.err & !SPEC_ERRORS;
    if gpu_capacity_invalidates_verdict(meta, stop) {
        return serde_json::json!({
            "kind": StopReason::CheckerBits.as_wire(),
            "errors": capacity,
            "level_overflow": false,
        });
    }
    if warpspec_abi::check_order::level_cause(stop.err) == Some(CheckerCauseKind::Deadlock) {
        return serde_json::json!({
            "kind": StopReason::CheckerStop.as_wire(),
            "cause": { "kind": CheckerCauseKind::Deadlock.as_wire() },
            "other_errors": capacity,
            "level_overflow": false,
        });
    }
    if let Some(inv) = inv {
        let level_overflow = (stop.err & ERR_ENCODING) != 0;
        let other_errors = capacity | (stop.err & ERR_ENCODING);
        let cause = match inv {
            InvFailure::Violated(name) => serde_json::json!({
                "kind": CheckerCauseKind::Invariant.as_wire(),
                "invariant_kind": InvFailureKind::Violated.as_wire(),
                "name": name,
            }),
            InvFailure::EvalError(name) => serde_json::json!({
                "kind": CheckerCauseKind::Invariant.as_wire(),
                "invariant_kind": InvFailureKind::EvalError.as_wire(),
                "name": name,
                "raised_on": if stop.init.is_some() {
                    RaisedOn::Initial.as_wire()
                } else {
                    RaisedOn::Kept.as_wire()
                },
            }),
            InvFailure::Overflow(name) => serde_json::json!({
                "kind": CheckerCauseKind::Invariant.as_wire(),
                "invariant_kind": InvFailureKind::Overflow.as_wire(),
                "name": name,
            }),
        };
        return serde_json::json!({
            "kind": StopReason::CheckerStop.as_wire(),
            "cause": cause,
            "other_errors": other_errors,
            "level_overflow": level_overflow,
        });
    }
    if stop.err & ERR_ENCODING != 0 {
        return serde_json::json!({
            "kind": StopReason::CheckerStop.as_wire(),
            "cause": { "kind": CheckerCauseKind::EncodingOverflow.as_wire() },
            "other_errors": capacity,
            "level_overflow": false,
        });
    }
    serde_json::json!({
        "kind": StopReason::CheckerBits.as_wire(),
        "errors": stop.err,
        "level_overflow": false,
    })
}

/// Wraps [`gpu_stop_value`] in a standalone stdout JSON record (`{"runner_stop": ...}`).
pub fn gpu_stop_record(
    meta: &warpspec_lir::meta::ModelMeta,
    stop: &warpspec_lir::meta::Stop,
) -> Value {
    serde_json::json!({ "runner_stop": gpu_stop_value(meta, stop) })
}

/// Builds a standalone typed `runner_stop` JSON record for a GPU capacity stop.
pub fn gpu_capacity_stop_record(kind: warpspec_abi::CapacityKind, message: &str) -> Value {
    serde_json::json!({
        "runner_stop": {
            "kind": warpspec_abi::StopReason::Capacity(kind).as_wire(),
            "message": message,
        }
    })
}

/// Builds a standalone typed `runner_stop` JSON record for a GPU liveness atom error.
pub fn liveness_atom_error_record(e: &warpspec_lir::meta::AtomError) -> Value {
    serde_json::json!({
        "runner_stop": {
            "kind": warpspec_abi::StopReason::LivenessAtomError.as_wire(),
            "atom": e.atom,
            "initial": matches!(e.phase, warpspec_lir::meta::AtomPhase::Init(_)),
        }
    })
}

/// Every failure verdict a GPU search's failing level raised, decoded directly from
/// `(meta, stop)` without parsing stderr.
pub fn gpu_level_failures(
    meta: &warpspec_lir::meta::ModelMeta,
    stop: &warpspec_lir::meta::Stop,
) -> Vec<Verdict> {
    use warpspec_abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
    use warpspec_lir::meta::{ERR_INIT_VIEW, InvFailure};

    let mut out = Vec::new();
    if stop.err & ERR_INVARIANT != 0
        && let Some(inv) = meta.inv_failure(stop.inv)
    {
        match inv {
            InvFailure::Violated(property) => out.push(Verdict::Violated { property }),
            InvFailure::EvalError(name) => out.push(Verdict::Error(if stop.init.is_some() {
                EvalError::InitInvariant(name)
            } else {
                EvalError::Invariant {
                    name,
                    replay: InvariantReplay::unreplayed(),
                }
            })),
            InvFailure::Overflow(name) => {
                out.push(Verdict::EncodingLimit(OverflowSite::Invariant(name)))
            }
        }
    }
    if stop.err & ERR_ENCODING != 0 {
        out.push(Verdict::EncodingLimit(OverflowSite::Next {
            action: None,
            site: None,
        }));
    }
    if stop.err & ERR_DEADLOCK != 0 {
        out.push(Verdict::Deadlock);
    }
    if stop.err & ERR_INIT_VIEW != 0 {
        out.push(Verdict::Error(EvalError::InitView));
    }
    out
}

/// A runner sends one terminal record. Build-only never launches a runner. A process
/// failure or malformed record is a Stop, never a partially decoded success
enum RunnerEnding {
    Checked(Stats),
    Simulated,
    Paused(Stats, String),
    Continued(Stats, Vec<Found>),
    Property {
        kind: String,
        property: String,
    },
    Temporal {
        property: String,
        lasso: Lasso,
    },
    Evaluation(EvalError),
    Checker {
        verdict: Verdict,
        level_overflow: bool,
    },
}

fn protocol_error(detail: &str) -> Stop {
    Stop::new(StopKind::Runner, format!("invalid runner output: {detail}"))
}

fn required_name(v: &Value, field: &str) -> Result<String, Stop> {
    v.get(field)
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .map(str::to_owned)
        .ok_or_else(|| protocol_error(field))
}

impl RunnerEnding {
    fn decode(
        success: bool,
        v: &Value,
        stop: Option<&Value>,
        stats: Option<Stats>,
        simulation: Option<&SimRun>,
    ) -> Result<Self, Stop> {
        let bad = || protocol_error("inconsistent status, counts or exit");
        let status = v
            .get("status")
            .map(|s| s.as_str().ok_or_else(bad))
            .transpose()?;
        if let Some(stop) = stop {
            if success
                || status.is_some()
                || [
                    "violations",
                    "property",
                    "atom",
                    "kind",
                    "lasso",
                    "counterexample",
                    "init_error",
                    "raised",
                ]
                .iter()
                .any(|k| v.get(k).is_some())
            {
                return Err(bad());
            }
            let (verdict, level_overflow) = classify_runner_stop(stop, Some(v));
            if v.get("replay").is_some()
                && !matches!(verdict, Verdict::Error(EvalError::Invariant { .. }))
            {
                return Err(bad());
            }
            return Ok(Self::Checker {
                verdict,
                level_overflow,
            });
        }
        if success {
            // ordinary BFS and simulation summaries have no status tag
            if !matches!(status, None | Some("ok"))
                || [
                    "violation",
                    "trace",
                    "property",
                    "kind",
                    "lasso",
                    "counterexample",
                    "raised",
                    "init_error",
                    "stopped_bfs",
                    "stopped_bfs_unknown",
                    "replay",
                    "trace_rebuild",
                    "keep_call_stack",
                    "atom",
                ]
                .iter()
                .any(|k| v.get(k).is_some())
                || v.get("violations")
                    .is_some_and(|a| !a.as_array().is_some_and(Vec::is_empty))
            {
                return Err(bad());
            }
            return match (stats, simulation) {
                (Some(s), None) => Ok(Self::Checked(s)),
                (None, Some(s)) if s.failing_trace.is_none() => Ok(Self::Simulated),
                _ => Err(bad()),
            };
        }
        if stats.is_none() && simulation.is_none()
            || v.get("replay").is_some()
            || v.get("trace_rebuild").is_some()
            || (status != Some("init_atom_error") && v.get("atom").is_some())
            || (status != Some("property_error") && v.get("keep_call_stack").is_some())
        {
            return Err(bad());
        }
        let kind = v
            .get("kind")
            .map(|k| k.as_str().ok_or_else(bad))
            .transpose()?;
        if status != Some("liveness_violated")
            && (v.get("lasso").is_some() || v.get("counterexample").is_some())
            || status != Some("violations")
                && (v.get("violations").is_some() || v.get("init_error").is_some())
            || !matches!(status, Some("property_error" | "init_atom_error"))
                && v.get("raised").is_some()
        {
            return Err(bad());
        }
        let property = || required_name(v, "property");
        match (status, kind) {
            (Some("paused"), None)
                if v.get("property").is_none() && v.get("violation").is_none() =>
            {
                Ok(Self::Paused(
                    stats.ok_or_else(bad)?,
                    required_name(&v["checkpoint"], "dir")?,
                ))
            }
            (Some("violations"), None) => Ok(Self::Continued(
                stats.ok_or_else(bad)?,
                continued(v).ok_or_else(bad)?,
            )),
            (Some("liveness_violated"), Some("temporal")) => {
                let lasso = &v["lasso"];
                Ok(Self::Temporal {
                    property: property()?,
                    lasso: Lasso {
                        stem: lasso["stem"].as_u64().ok_or_else(bad)?,
                        cycle: lasso["cycle"].as_u64().ok_or_else(bad)?,
                    },
                })
            }
            (Some("safety_temporal_violated"), Some(k @ "safety_temporal"))
            | (Some("property_violated"), Some(k @ ("initial" | "action"))) => Ok(Self::Property {
                kind: k.to_owned(),
                property: property()?,
            }),
            (Some("init_atom_error"), k) => Ok(Self::Evaluation(EvalError::InitTemporal {
                atom: required_name(v, "atom")?,
                reported: match k {
                    Some("invariant") => Some(InitReported::Invariant(property()?)),
                    Some("initial") => Some(InitReported::Property(property()?)),
                    None if v.get("property").is_none() => None,
                    _ => return Err(bad()),
                },
                raised: Raised::optional_field(v, "init_atom_error")?,
            })),
            (Some("property_error"), Some("atom")) => {
                Ok(Self::Evaluation(EvalError::LivenessAtom {
                    atom: property()?,
                    raised: Some(Raised::required_field(v, "property_error")?),
                }))
            }
            (Some("property_error"), Some("action")) => {
                Ok(Self::Evaluation(EvalError::ActionProperty {
                    property: property()?,
                    raised: Raised::required_field(v, "property_error")?,
                    keep_call_stack: keep_call_stack_of(Some(v))?,
                }))
            }
            _ => Err(bad()),
        }
    }
}

/// Decode one protocol record. Stderr supplies diagnostics and trace text, never a verdict
pub fn parse_runner(success: bool, stdout: &str, stderr: &str) -> RunnerOutcome {
    parse_for_model(success, stdout, stderr, &[])
}

/// Parses the runner's summary against the sites of the model it ran
pub(crate) fn parse_for_model(
    success: bool,
    stdout: &str,
    stderr: &str,
    sites: &[Site],
) -> RunnerOutcome {
    let mut records = stdout
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with("print: "));
    let mut raw = records
        .next()
        .and_then(|l| serde_json::from_str::<Value>(l).ok());
    let verification_trace = raw
        .as_mut()
        .and_then(Value::as_object_mut)
        .and_then(|o| o.remove("verification_trace"));
    // Always extract internal `runner_stop` before evaluating success or status so it can
    // never leak into public JSON or be bypassed by a contradictory exit 0 / status payload.
    let runner_stop = raw
        .as_mut()
        .and_then(Value::as_object_mut)
        .and_then(|o| o.remove("runner_stop"));
    let regs = raw
        .as_mut()
        .and_then(Value::as_object_mut)
        .and_then(|o| o.remove("recovery_regs"));
    let stack_prints = raw
        .as_mut()
        .and_then(Value::as_object_mut)
        .and_then(|o| o.remove("stack_prints"));
    let parsed = match raw.as_ref() {
        Some(v) if v.is_object() && records.next().is_none() => {
            decode_record(success, v, runner_stop.as_ref(), stderr, sites).and_then(|mut record| {
                let (DecodedRecord::Whole(out) | DecodedRecord::Interrupted(out)) = &mut record;
                out.stack_prints = stack_prints
                    .map(serde_json::from_value::<Vec<String>>)
                    .transpose()
                    .map_err(|_| protocol_error("invalid diagnostic prints"))?
                    .unwrap_or_default()
                    .iter()
                    .flat_map(|s| s.lines().map(str::to_owned))
                    .collect();
                out.recovery_regs = regs
                    .map(serde_json::from_value)
                    .transpose()
                    .map_err(|_| protocol_error("invalid recovery registers"))?;
                Ok(record)
            })
        }
        None if !success => Err(Stop::new(
            StopKind::Runner,
            EyreReport::parse(stderr).message(),
        )),
        _ => Err(protocol_error("expected one summary")),
    };
    let summary = raw.filter(|v| !v.as_object().is_some_and(serde_json::Map::is_empty));
    let mut out = match parsed {
        Ok(DecodedRecord::Interrupted(out)) => out,
        Ok(DecodedRecord::Whole(mut out)) => {
            out.raw = summary;
            out.verification_trace = verification_trace;
            out
        }
        Err(stop) => RunnerOutcome {
            verdict: stop.into(),
            raw: summary,
            verification_trace: None,
            recovery_regs: None,
            stack_prints: Vec::new(),
            then_deadlocked: false,
            trace: None,
            lasso_trace: None,
            trace_text: None,
            log: EyreReport::parse(stderr).before,
            simulation: None,
            stopped_dfid: None,
            stopped_bfs: None,
            prints: Vec::new(),
            trace_rebuild: None,
            level_overflow: false,
        },
    };
    out.prints = runner_prints(stdout);
    out
}

/// Only a whole search owns the runner summary and its private verification trace
enum DecodedRecord {
    Whole(RunnerOutcome),
    Interrupted(RunnerOutcome),
}

fn decode_record(
    success: bool,
    v: &Value,
    stop: Option<&Value>,
    stderr: &str,
    sites: &[Site],
) -> Result<DecodedRecord, Stop> {
    let bad = || protocol_error("malformed runner counts or trace");
    if v.get("init_generated").is_some_and(|n| !n.is_u64()) {
        return Err(bad());
    }
    let simulation = v
        .get("simulation")
        .map(|_| simulation_of(v).ok_or_else(bad))
        .transpose()?;
    let stats = ["generated_all", "distinct", "depth", "dfid"]
        .iter()
        .any(|k| v.get(k).is_some())
        .then(|| stats_of(v).ok_or_else(bad))
        .transpose()?;
    if simulation.is_some() && stats.is_some()
        || v.get("mode").is_some_and(|m| !m.is_string())
        || v.get("violation").is_some_and(|v| !v.is_object())
        || v.get("mode").and_then(Value::as_str) == Some("simulate") && simulation.is_none()
        || v.get("trace").is_some_and(|t| !t.is_array())
        || v.get("counterexample")
            .is_some_and(|c| !c["stem"].is_array() || !c["cycle"].is_array())
        || v.get("checkpoint")
            .is_some_and(|c| required_name(c, "dir").is_err())
    {
        return Err(bad());
    }
    let mut stopped_bfs = match (v.get("stopped_bfs"), v.get("stopped_bfs_unknown")) {
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => Some(StopTotals::of(v).ok_or_else(bad)?),
        _ => return Err(bad()),
    };
    let ending = RunnerEnding::decode(success, v, stop, stats.clone(), simulation.as_ref())?;
    if [
        v.get("trace"),
        v.pointer("/counterexample/stem"),
        v.pointer("/counterexample/cycle"),
    ]
    .into_iter()
    .flatten()
    .chain(
        v.get("violations")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|f| f.get("trace")),
    )
    .filter_map(Value::as_array)
    .flatten()
    .any(warpspec_gen::ambiguous_powerset)
    {
        return Err(Stop::new(
            StopKind::Generation,
            "a packed trace cannot recover the original SUBSET expression",
        ));
    }
    let mut trace = v.get("trace").cloned();
    let mut stopped_dfid = None;
    let mut level_overflow = false;
    let mut trace_rebuild = None;
    let lines = || {
        strip_ansi(stderr)
            .lines()
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let (log, mut trace_text) = match &ending {
        RunnerEnding::Checked(_) | RunnerEnding::Simulated => (lines(), None),
        RunnerEnding::Continued(_, _) => (
            lines()
                .into_iter()
                .take_while(|l| {
                    !l.starts_with("Error: ") && !l.starts_with("no counterexample trace for ")
                })
                .collect(),
            None,
        ),
        RunnerEnding::Checker { .. } => split_trace_text(EyreReport::parse(stderr).before),
        _ => split_trace_text(lines()),
    };
    let verdict = match ending {
        RunnerEnding::Checked(s) => Verdict::Passed(s),
        RunnerEnding::Simulated => Verdict::Simulated,
        RunnerEnding::Paused(stats, checkpoint) => Verdict::Paused { stats, checkpoint },
        RunnerEnding::Continued(stats, failures) => {
            let list = v["violations"].as_array().ok_or_else(bad)?;
            if let Some(prefix) = interrupted(v, list, &failures, &stats, sites) {
                return Ok(stopped_at(prefix.at, prefix.pruned));
            }
            let found = match Violations::new(failures)
                .ok_or_else(bad)?
                .settle(Counter::Compiled)
            {
                Settled::Ran(found) => found,
                Settled::Stopped(at) => return Ok(stopped_at(*at, None)),
            };
            trace = found.primary().trace.clone();
            Verdict::continued(found, stats)
        }
        RunnerEnding::Property { kind, property } => {
            let mut stats = stats;
            if let (Some(stats), Some(StopTotals::Compiled(stop))) = (&mut stats, &stopped_bfs) {
                stats.search.queue = stop.queue;
            }
            Verdict::PropertyViolated {
                kind,
                property,
                stats: stats.map(Box::new),
            }
        }
        RunnerEnding::Temporal { property, lasso } => Verdict::LivenessViolated {
            property,
            lasso: Some(lasso),
            stats: stats.map(Box::new),
        },
        RunnerEnding::Evaluation(e) => {
            if stopped_bfs.is_none()
                && let Some(s) = stats
            {
                let steps = trace.as_ref().and_then(Value::as_array).map_or(0, Vec::len) as u64;
                stopped_bfs = Some(StopTotals::Compiled(BfsTotals {
                    depth: s.depth.max(steps),
                    generated: s.generated,
                    distinct: s.distinct,
                    queue: 0,
                    init: Some(s.search.init),
                }));
            }
            Verdict::Error(e)
        }
        RunnerEnding::Checker {
            verdict,
            level_overflow: overflow,
        } => {
            level_overflow = overflow;
            stopped_dfid = stats.filter(|s| s.dfid.is_some());
            trace_rebuild = trace_rebuild_of(Some(v))?;
            if matches!(verdict, Verdict::Error(_) | Verdict::EncodingLimit(_))
                && !traces_error(Some(v), &verdict)
            {
                trace = None;
                trace_text = None;
            }
            verdict
        }
    };
    let then_deadlocked = (matches!(&verdict, Verdict::Error(e) if e.raised_before_deadlock())
        || matches!(&verdict, Verdict::EncodingLimit(OverflowSite::Next { .. })))
        && v.get("then_deadlocked") == Some(&Value::Bool(true));
    Ok(DecodedRecord::Whole(RunnerOutcome {
        verdict,
        raw: None,
        verification_trace: None,
        recovery_regs: None,
        stack_prints: Vec::new(),
        trace,
        lasso_trace: v.get("counterexample").cloned(),
        trace_text,
        log,
        simulation,
        stopped_dfid,
        stopped_bfs,
        prints: Vec::new(),
        trace_rebuild,
        then_deadlocked,
        level_overflow,
    }))
}

/// Whether TLC's liveness step on the stopped state left its replay to run, as the runner's
/// `keep_call_stack` field in `raw` says: absent means kept (`KeepCallStack::Kept`), `"cleared"`
/// means cleared, and any non-string or unrecognized value is a clean runner stop
fn keep_call_stack_of(raw: Option<&Value>) -> Result<KeepCallStack, Stop> {
    let Some(field) = raw.and_then(|v| v.get("keep_call_stack")) else {
        return Ok(KeepCallStack::Kept);
    };
    let Some(s) = field.as_str() else {
        return Err(Stop::new(
            StopKind::Runner,
            format!("runner output has non-string `keep_call_stack`: {field}"),
        ));
    };
    KeepCallStack::from_wire(Some(s)).ok_or_else(|| {
        Stop::new(
            StopKind::Runner,
            format!("runner output has unrecognized `keep_call_stack` value `{s}`"),
        )
    })
}

/// Parses an optional `trace_rebuild` field on `raw`: absent yields `Ok(None)`, whereas a
/// present non-string or unrecognized value is a clean runner stop
fn trace_rebuild_of(raw: Option<&Value>) -> Result<Option<TraceRebuild>, Stop> {
    if let Some(detail) = raw.and_then(|v| v.get("trace_rebuild_detail")) {
        return match (
            raw.and_then(|v| v.get("trace_rebuild"))
                .and_then(Value::as_str),
            detail.as_str(),
        ) {
            (Some("error"), Some("recovered_null")) => Ok(Some(TraceRebuild::RecoveredNull)),
            (Some("error"), Some("null_successor")) => Ok(Some(TraceRebuild::NullSuccessor)),
            _ => Err(Stop::new(StopKind::Runner, "invalid trace rebuild detail")),
        };
    }
    let Some(field) = raw.and_then(|v| v.get("trace_rebuild")) else {
        return Ok(None);
    };
    let Some(s) = field.as_str() else {
        return Err(Stop::new(
            StopKind::Runner,
            format!("runner output has non-string `trace_rebuild`: {field}"),
        ));
    };
    TraceRebuild::parse(s).map(Some).ok_or_else(|| {
        Stop::new(
            StopKind::Runner,
            format!("runner output has unrecognized `trace_rebuild` value `{s}`"),
        )
    })
}

/// Parses the required `stage` field of a `violation` object, returning a clean runner stop on
/// missing, non-string, or unrecognized values
fn stage_of(violation: &Value) -> Result<CheckStage, Stop> {
    let Some(field) = violation.get("stage") else {
        return Err(Stop::new(
            StopKind::Runner,
            format!("runner violation missing required `stage` field: {violation}"),
        ));
    };
    let Some(s) = field.as_str() else {
        return Err(Stop::new(
            StopKind::Runner,
            format!("runner violation has non-string `stage` field: {violation}"),
        ));
    };
    CheckStage::parse(s).ok_or_else(|| {
        Stop::new(
            StopKind::Runner,
            format!("runner violation has unrecognized `stage` value `{s}`: {violation}"),
        )
    })
}

/// The error computing a successor that the trace the runner printed with `raw` names: its
/// action, and an Assert or another error TLC raises apart from an encoding overflow, which
/// names the site of its failed check. Any missing or malformed wire field on a raised
/// violation stops the check cleanly rather than guessing an exit code
pub(crate) fn next_failure(raw: Option<&Value>) -> Verdict {
    let Some(violation) = raw
        .and_then(|v| v.get("violation"))
        .filter(|v| !v.is_null())
    else {
        return Verdict::EncodingLimit(OverflowSite::Next {
            action: None,
            site: None,
        });
    };
    let kind = violation.get("kind").and_then(Value::as_str);
    let action = || {
        violation
            .get("name")
            .and_then(Value::as_str)
            .map(str::to_string)
    };
    let site = violation.get("site").and_then(Value::as_u64);
    const EVAL_KIND: &str = warpspec_abi::FaultCause::EvalError.violation_kind();
    const OVF_KIND: &str = warpspec_abi::FaultCause::EncodingLimit.violation_kind();
    const ASSERT_KIND: &str = warpspec_abi::FaultCause::AssertFalse.violation_kind();
    let error = match (kind, site) {
        // the model's sites for errors TLC words apart from the rest of Next's, which no
        // layout flag widens
        (Some(k), Some(COMPOSED_SITE)) if k == EVAL_KIND => {
            EvalError::Composed { action: action() }
        }
        (Some(k), Some(INCOMPLETE_SITE)) if k == OVF_KIND => {
            EvalError::Incomplete { action: action() }
        }
        (Some(k), _) if k == ASSERT_KIND => {
            match Raised::optional_field(violation, "assert violation") {
                Ok(Some(r)) if r != Raised::Assert => {
                    return Stop::new(
                        StopKind::Runner,
                        format!("assert violation has contradictory `raised` value: {violation}"),
                    )
                    .into();
                }
                Err(stop) => return stop.into(),
                Ok(_) => {}
            }
            let stage = match stage_of(violation) {
                Ok(s) => s,
                Err(stop) => return stop.into(),
            };
            let keep_call_stack = match keep_call_stack_of(raw) {
                Ok(k) => k,
                Err(stop) => return stop.into(),
            };
            EvalError::Next {
                action: action(),
                raised: Raised::Assert,
                stage,
                keep_call_stack,
            }
        }
        (Some(k), _) if k == EVAL_KIND => {
            let raised = match Raised::required_field(violation, "evaluation error violation") {
                Ok(Raised::Assert) => {
                    return Stop::new(
                        StopKind::Runner,
                        format!(
                            "evaluation error violation has contradictory `raised: assert`: {violation}"
                        ),
                    )
                    .into();
                }
                Ok(r) => r,
                Err(stop) => return stop.into(),
            };
            let stage = match stage_of(violation) {
                Ok(s) => s,
                Err(stop) => return stop.into(),
            };
            let keep_call_stack = match keep_call_stack_of(raw) {
                Ok(k) => k,
                Err(stop) => return stop.into(),
            };
            EvalError::Next {
                action: action(),
                raised,
                stage,
                keep_call_stack,
            }
        }
        (Some(k), site) if k == OVF_KIND => {
            return Verdict::EncodingLimit(OverflowSite::Next {
                action: action(),
                site,
            });
        }
        _ => {
            return Stop::new(
                StopKind::Runner,
                format!("unrecognized runner violation payload: {violation}"),
            )
            .into();
        }
    };
    Verdict::Error(error)
}

/// Whether the trace the runner printed with `raw` leads to the evaluation error or the
/// encoding limit `verdict` reports
fn traces_error(raw: Option<&Value>, verdict: &Verdict) -> bool {
    const EVAL_KIND: &str = warpspec_abi::FaultCause::EvalError.violation_kind();
    const OVF_KIND: &str = warpspec_abi::FaultCause::EncodingLimit.violation_kind();
    const ASSERT_KIND: &str = warpspec_abi::FaultCause::AssertFalse.violation_kind();
    let violation = raw.and_then(|v| v.get("violation"));
    let field = |k: &str| violation.and_then(|v| v.get(k)).and_then(Value::as_str);
    let e = match verdict {
        Verdict::EncodingLimit(OverflowSite::Invariant(n)) => {
            return field("kind") == Some("invariant encoding overflow")
                && field("name") == Some(n.as_str());
        }
        Verdict::EncodingLimit(OverflowSite::Next { .. }) => {
            return field("kind") == Some(OVF_KIND);
        }
        // the liveness checks stop on it with no behavior
        Verdict::EncodingLimit(OverflowSite::LivenessAtom(_)) => return false,
        Verdict::Error(e) => e,
        _ => return true,
    };
    match e {
        EvalError::Invariant { name: n, .. }
        | EvalError::ContinuedInvariant { name: n, .. }
        | EvalError::InitInvariant(n)
        | EvalError::SimInitInvariant(n)
        | EvalError::PrunedInvariant { name: n, .. } => {
            field("kind") == Some("invariant evaluation error") && field("name") == Some(n.as_str())
        }
        EvalError::Incomplete { .. } => field("kind") == Some(OVF_KIND),
        EvalError::Composed { .. } => field("kind") == Some(EVAL_KIND),
        EvalError::Next { raised, .. } => {
            field("kind")
                == Some(match raised {
                    Raised::Assert => ASSERT_KIND,
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown => {
                        EVAL_KIND
                    }
                })
        }
        EvalError::ActionProperty { property, .. } => {
            field("kind") == Some("action property error") && field("name") == Some(property)
        }
        EvalError::LivenessAtom {
            atom,
            raised: Some(_),
        } => field("kind") == Some("liveness atom error") && field("name") == Some(atom.as_str()),
        EvalError::Assumption(_)
        | EvalError::Init(_)
        | EvalError::InitIncomplete(_)
        | EvalError::InitUnexpected(_)
        | EvalError::InitPossible { .. }
        | EvalError::InitView
        | EvalError::NoNextAction
        | EvalError::InitAtom(_)
        | EvalError::InitTemporal { .. }
        | EvalError::Int { .. }
        | EvalError::NumberTooBig { .. }
        | EvalError::LivenessAtom { raised: None, .. }
        | EvalError::InvariantLevel(_)
        | EvalError::Tautology
        | EvalError::Temporal { .. }
        | EvalError::Spec(_) => false,
    }
}

struct Interrupted<'a> {
    at: StoppedAt,
    pruned: Option<&'a Value>,
}

/// Where TLC's `-continue` stops a compiled continued search, as the runner's ordered replay
/// placed it, or a refusal where a possible runtime effect leaves the order unknown. A
/// continued search that crossed an unsupported effect can report only the prefix
/// established by Init or by ordered replay. The representative of a group of failed builds
/// is not necessarily the first one, even when its trace is shortest. None where the replay
/// placed no stop and no effect was possible, which [`Violations::settle`] decides
fn interrupted<'a>(
    summary: &Value,
    list: &'a [Value],
    failures: &'a [Found],
    stats: &Stats,
    sites: &[Site],
) -> Option<Interrupted<'a>> {
    let invariant = |name: &str| {
        sites
            .iter()
            .find(|s| s.kind == SiteKind::InvariantEffect && s.at == name)
    };
    let action = |id: u64| {
        sites
            .iter()
            .find(|s| s.kind == SiteKind::RuntimeEffect && s.id == id)
    };
    let stopped_in_init = summary.get("stopped_in_init").and_then(Value::as_bool) == Some(true);
    let ordered = failures.iter().zip(list).find_map(|(f, entry)| {
        let Some(Placed::Stop(totals)) = f.placed else {
            return None;
        };
        let stop = match &f.failure {
            Failure::Next { .. }
            | Failure::Incomplete { .. }
            | Failure::Composed { .. }
            | Failure::EncodingOverflow(None) => next_failure(Some(entry.get("stop_build")?)),
            Failure::Evaluation { name, .. } if entry.get("stop_pruned").is_some() => {
                Failure::PrunedEvaluation {
                    name: name.clone(),
                    cause: PrunedCause::Eval,
                }
                .verdict()
            }
            _ => f.failure.verdict(),
        };
        Some((stop, totals, Some((f, entry))))
    });
    let effect_invariant = failures.iter().find_map(|f| match &f.failure {
        Failure::EncodingOverflow(Some(n)) => invariant(n),
        _ => None,
    });
    let successor_sites = summary.get("successor_sites").and_then(Value::as_array);
    let effect_build = successor_sites
        .is_some_and(|ids| ids.iter().any(|id| id.as_u64().and_then(action).is_some()));
    let unknown_build = successor_sites.is_some_and(|ids| ids.iter().any(Value::is_null))
        && sites.iter().any(|s| s.kind == SiteKind::RuntimeEffect);
    let ordered_effect = matches!(&ordered, Some((Verdict::EncodingLimit(OverflowSite::Next { site: Some(id), .. }), ..)) if action(*id).is_some());
    let effect = effect_invariant.is_some() || effect_build || ordered_effect || unknown_build;
    if !effect && ordered.is_none() {
        return None;
    }

    let refuse = |why: &str| {
        Verdict::Stopped(Stop::new(
            StopKind::Unsettled,
            format!("{why} The search stopped without a verdict."),
        ))
    };
    let (stop, totals, source) = if let Some(pair) = ordered {
        pair
    } else if stopped_in_init && let Some(site) = effect_invariant {
        (
            Verdict::EncodingLimit(OverflowSite::Invariant(site.at.clone())),
            BfsTotals {
                generated: stats.generated,
                distinct: stats.distinct,
                depth: stats.depth,
                queue: stats.distinct,
                init: None,
            },
            None,
        )
    } else {
        return Some(Interrupted {
            at: StoppedAt {
                verdict: refuse(
                    "The search could not establish the order of failures at a possible runtime effect.",
                ),
                trace: None,
                trace_text: None,
                stop: None,
            },
            pruned: None,
        });
    };
    let mut verdict = match &stop {
        Verdict::EncodingLimit(OverflowSite::Invariant(name)) if let Some(s) = invariant(name) => {
            refuse(&format!(
                "Invariant {} reached an unsupported runtime effect.",
                s.detail
            ))
        }
        Verdict::EncodingLimit(OverflowSite::Next { site: Some(id), .. })
            if let Some(s) = action(*id) =>
        {
            refuse(&format!("{}.", s.detail))
        }
        // where a real error or ordinary overflow was first, keep its classification
        // and let the caller widen or explain that failure as usual
        _ => stop,
    };
    // with deadlock checking, TLC's -continue checks a state whose expansion raised before
    // Next generated any successor for a deadlock too, which it stops at after printing the
    // error, both with the trace to that state
    let mut raised = None;
    if source.is_some_and(|(_, entry)| entry.get("stop_deadlock") == Some(&Value::Bool(true)))
        && let Verdict::Error(e) = &verdict
        && e.raised_before_deadlock()
    {
        raised = Some(e.clone());
        verdict = Verdict::Deadlock;
    }
    let before = failures
        .iter()
        .zip(list)
        .filter(|(f, _)| {
            matches!(f.failure, Failure::Invariant(_))
                && (stopped_in_init || f.placed == Some(Placed::Before))
        })
        .map(|(f, entry)| {
            // past a possible runtime effect a trace is known to be TLC's only for an initial
            // state, or where the ordered replay walked it in TLC's order
            let mut f = f.clone();
            if effect && !f.in_init() && entry.get("before_trace") != Some(&Value::Bool(true)) {
                (f.trace, f.trace_text, f.trace_error) = (None, None, None);
            }
            f
        })
        .collect();
    let mut verified = None;
    let mut pruned = None;
    // TLC's verdict at the stop keeps its trace only where the ordered search verified it;
    // warpspec's own limit or refusal has no trace of TLC's to keep
    let traced = match &verdict {
        Verdict::Error(error) => {
            if matches!(error, EvalError::PrunedInvariant { .. }) {
                pruned = source.and_then(|(_, entry)| entry.get("stop_pruned"));
            }
            true
        }
        Verdict::Deadlock => true,
        Verdict::EncodingLimit(_) | Verdict::Stopped(_) => false,
        // the ordered prefix ends at one stop of TLC's, never at a finished search
        Verdict::Passed(_)
        | Verdict::Simulated
        | Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::PostconditionFailed { .. }
        | Verdict::Violations { .. }
        | Verdict::Built
        | Verdict::Paused { .. } => false,
    };
    if traced && let Some((f, entry)) = source {
        match entry.get("stop_trace") {
            None => {} // no trace requested
            Some(Value::Bool(true)) if f.trace.is_some() && f.trace_text.is_some() => {
                verified = Some(f);
            }
            // a trace TLC recovers, ending at a value warpspec cannot print, which the check
            // reports without --continue too: the ordered replay placed the stop and its
            // totals, and with no trace there is none to mistake for TLC's, while a
            // POSTCONDITION that reads one stops on its own. Any other trace the search could
            // not find or check stops the run
            Some(Value::Bool(false))
                if f.trace.is_none()
                    && f.trace_text.is_none()
                    && matches!(f.trace_error, Some(TraceGap::Unprintable(_))) => {}
            // a requested trace the ordered search could not confirm leads to TLC's stop may
            // end at another state of the stop's kind, which the POSTCONDITION would read too
            _ => {
                pruned = None;
                raised = None;
                // the interpreter rebuilds the trace through TLC's own actions
                verdict = refuse(&format!(
                    "The ordered search could not verify the requested trace for the earlier {}.",
                    if matches!(verdict, Verdict::Deadlock) {
                        "deadlock"
                    } else {
                        "error"
                    }
                ));
            }
        }
    }
    // the trace the search kept leads to the error, which TLC prints first, then the
    // deadlock it stops at over the same behavior
    let trace_text = verified
        .and_then(|f| f.trace_text.as_deref())
        .and_then(|t| match raised {
            Some(_) => deadlock_text(t),
            None => Some(t.to_string()),
        });
    Some(Interrupted {
        at: StoppedAt {
            verdict,
            trace: verified.and_then(|f| f.trace.clone()),
            trace_text,
            stop: Some(ContinueStop {
                totals,
                counter: Counter::Compiled,
                before,
                raised,
            }),
        },
        pruned,
    })
}

/// `text`, a counterexample the runner headed with its own message, under TLC's deadlock
/// message instead; `None` where it heads no behavior
fn deadlock_text(text: &str) -> Option<String> {
    const BEHAVIOR: &str = "Error: The behavior up to this point is:\n";
    let at = text.find(BEHAVIOR)?;
    Some(format!("Error: Deadlock reached.\n{}", &text[at..]))
}

/// The outcome of a continued search that TLC's `-continue` stops at `at`: its verdict,
/// trace and totals, never the whole search's
fn stopped_at(at: StoppedAt, pruned: Option<&Value>) -> DecodedRecord {
    DecodedRecord::Interrupted(RunnerOutcome {
        verdict: at.verdict,
        raw: pruned.map(|state| serde_json::json!({ "pruned_state": state })),
        verification_trace: None,
        recovery_regs: None,
        stack_prints: Vec::new(),
        trace: at.trace,
        lasso_trace: None,
        trace_text: at.trace_text,
        log: Vec::new(),
        simulation: None,
        stopped_dfid: None,
        stopped_bfs: at.stop.map(StopTotals::Interrupted),
        prints: Vec::new(),
        trace_rebuild: None,
        then_deadlocked: false,
        level_overflow: false,
    })
}

/// All failures must parse, with either a single placed stop or no placement at all
fn continued(v: &Value) -> Option<Vec<Found>> {
    let list = v.get("violations")?.as_array()?;
    let mut found = list.iter().map(found_of).collect::<Option<Vec<_>>>()?;
    if found.iter().any(|f| f.placed.is_some())
        && (found.iter().any(|f| f.placed.is_none())
            || found
                .iter()
                .filter(|f| matches!(f.placed, Some(Placed::Stop(_))))
                .count()
                != 1
            || v.get("init_error").is_some())
    {
        return None;
    }
    if let Some(message) = v.get("init_error") {
        found.push(Found {
            failure: Failure::Init(message.as_str()?.to_owned()),
            states: 0,
            depth: 0,
            trace: None,
            trace_text: None,
            trace_error: None,
            first: Some((0, u64::MAX, 0)),
            pruned_state: None,
            placed: None,
        });
    }
    (!found.is_empty()).then_some(found)
}

/// One failure of a `--continue` summary
fn found_of(v: &Value) -> Option<Found> {
    let placed = match v.get("tlc_cutoff") {
        Some(_) => Some(Placed::of(v)?),
        None => None,
    };
    if matches!(placed, Some(Placed::Stop(_))) != v.get("stopped_bfs").is_some()
        || v.get("name")
            .is_some_and(|n| !n.is_null() && n.as_str().is_none_or(|s| s.trim().is_empty()))
        || v.get("raised_on")
            .is_some_and(|r| r != "pruned" || v["kind"] != "evaluation")
        || v.get("trace")
            .is_some_and(|t| !t.is_null() && !t.is_array())
        || ["text", "trace_error"]
            .iter()
            .any(|k| v.get(k).is_some_and(|t| !t.is_null() && !t.is_string()))
        || ["pruned_state", "stop_state"]
            .iter()
            .any(|k| v.get(k).is_some_and(|s| !s.is_object()))
    {
        return None;
    }
    let first = match v.get("first") {
        None => None,
        Some(place) => {
            let [level, parent, slot] = place.as_array()?.as_slice() else {
                return None;
            };
            Some((level.as_u64()?, parent.as_u64()?, slot.as_u64()?))
        }
    };
    let depth = v.get("depth")?.as_u64()?;
    let name = v.get("name").and_then(Value::as_str).map(str::to_string);
    let failure = match (v.get("kind")?.as_str()?, name) {
        ("invariant", Some(n)) => Failure::Invariant(n),
        ("evaluation", Some(n)) if v.get("raised_on").and_then(Value::as_str) == Some("pruned") => {
            Failure::PrunedEvaluation {
                name: n,
                cause: PrunedCause::Eval,
            }
        }
        ("evaluation", Some(n)) if depth == 1 => Failure::Evaluation {
            name: n,
            on: EvaluatedOn::Initial,
        },
        // the class of the error the generator tells over the state TLC stops at, which only
        // the failure it stops at names
        ("evaluation", Some(n)) => Failure::Evaluation {
            name: n,
            on: EvaluatedOn::Later(ContinuedRaise {
                own: None,
                state: v.get("stop_state").filter(|s| s.is_object()).cloned(),
                replay: InvariantReplay::of_runner(v.get("replay")).ok()?,
            }),
        },
        // the trace of a failure computing a successor tells an error TLC raises from an
        // overflow; a malformed violation stops the run cleanly via `None`
        ("encoding_overflow", None) => match next_failure(Some(v)) {
            Verdict::Error(EvalError::Next {
                action,
                raised,
                stage,
                ..
            }) => Failure::Next {
                action,
                raised,
                stage,
            },
            Verdict::Error(EvalError::Composed { action }) => Failure::Composed { action },
            Verdict::Error(EvalError::Incomplete { action }) => Failure::Incomplete { action },
            Verdict::EncodingLimit(_) => Failure::EncodingOverflow(None),
            Verdict::Stopped(_) => return None,
            _ => return None,
        },
        ("encoding_overflow", n) => Failure::EncodingOverflow(n),
        ("deadlock", None) => Failure::Deadlock,
        _ => return None,
    };
    let text = |k: &str| v.get(k).and_then(Value::as_str).map(str::to_string);
    Some(Found {
        failure,
        states: v.get("states")?.as_u64()?,
        depth,
        trace: v.get("trace").filter(|t| t.is_array()).cloned(),
        trace_text: text("text").map(|t| t.trim_end().to_string()),
        trace_error: TraceGap::of(v),
        first,
        pruned_state: v.get("pruned_state").filter(|p| p.is_object()).cloned(),
        placed,
    })
}

/// Splits a TLC counterexample block printed by `host/src/trace.rs` out of the pre-error stderr
/// lines so human output renders the trace cleanly once
fn split_trace_text(before: Vec<String>) -> (Vec<String>, Option<String>) {
    let start = before.iter().position(|l| {
        l.starts_with("Error: Invariant ")
            || l.starts_with("Error: Evaluating invariant ")
            || l.starts_with("Error: Encoding overflow")
            || l.starts_with("Error: Deadlock reached.")
            || l.starts_with("Error: Encoding overflow ")
            || l.starts_with("Error: Evaluating invariant ")
            || l.starts_with("Error: The behavior up to this point is:")
            || l.starts_with("Error: Temporal property ")
            || l.starts_with("Error: Action property ")
            || l.starts_with("Error: Evaluating action ")
            || l.starts_with("Error: The first argument of Assert evaluated to FALSE")
            || (l.starts_with("Error: Property ") && l.ends_with(" by the initial state:"))
    });
    match start {
        Some(idx) => {
            let trace = before[idx..].join("\n").trim_end().to_string();
            let log = before[..idx].to_vec();
            (log, (!trace.is_empty()).then_some(trace))
        }
        None => (before, None),
    }
}

fn stats_of(v: &Value) -> Option<Stats> {
    if v.get("widest_level").is_some_and(|n| !n.is_u64())
        || ["distinct_per_s", "generated_per_s"]
            .iter()
            .any(|k| v.get(k).is_some_and(|n| !n.is_number()))
    {
        return None;
    }
    let u = |k: &str| v.get(k).and_then(Value::as_u64);
    let f = |k: &str| v.get(k).and_then(Value::as_f64);
    let generated = u("generated_all")?;
    let init = u("init")?;
    Some(Stats {
        distinct: u("distinct")?,
        generated,
        // TLC's depth counts the level of the initial states Init generated even when the
        // CONSTRAINT pruned them all, which no search expands: only Init generates states
        // before the first level, so states generated at depth 0 are those (issue #35)
        depth: match u("depth")? {
            0 if generated > 0 => 1,
            d => d,
        },
        search: SearchStats {
            queue: match v.get("queue") {
                Some(queue) => queue.as_u64()?,
                None => 0,
            },
            init: InitTotals {
                distinct: init,
                generated: u("init_generated")?,
            },
            widest_level: u("widest_level").unwrap_or(0),
            seconds: f("seconds")?,
            distinct_per_s: f("distinct_per_s").unwrap_or(0.0),
            generated_per_s: f("generated_per_s").unwrap_or(0.0),
        },
        dfid: match v.get("dfid") {
            None => None,
            Some(d) => Some(DepthBound {
                max_depth: u32::try_from(d.get("max_depth")?.as_u64()?).ok()?,
                complete: d.get("complete")?.as_bool()?,
                deadlock: d.get("deadlock")?.as_bool()?,
            }),
        },
    })
}

/// A simulation's counts from the runner's JSON, which only a simulation writes
fn simulation_of(v: &Value) -> Option<SimRun> {
    let s = v.get("simulation")?;
    if s.get("failing_trace")
        .is_some_and(|n| !n.is_null() && !n.is_u64())
        || s.get("states_per_s").is_some_and(|n| !n.is_number())
    {
        return None;
    }

    let u = |k: &str| s.get(k).and_then(Value::as_u64);
    let f = |k: &str| s.get(k).and_then(Value::as_f64);
    Some(SimRun {
        temporal_checks: u("temporal_checks")?,
        initial: Some(InitTotals {
            generated: u("init_generated")?,
            distinct: v.get("init")?.as_u64()?,
        }),
        traces_completed: u("traces_completed")?,
        states_generated: u("states_generated")?,
        max_depth_reached: u("max_depth_reached")?,
        mean_depth: f("mean_depth")?,
        failing_trace: u("failing_trace"),
        seconds: v.get("seconds").and_then(Value::as_f64)?,
        states_per_s: f("states_per_s").unwrap_or(0.0),
    })
}

/// One row of `--coverage`: Init or an action, summed over its instances
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ActionCoverage {
    pub action: String,
    /// New distinct states the action found
    pub distinct: u64,
    /// Successors the action generated that the CONSTRAINT kept, for Init every initial
    /// state TLC generates
    pub generated: u64,
}

/// What `--coverage` reported
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub struct Coverage {
    /// Init, then each action in the order Next names it
    pub actions: Vec<ActionCoverage>,
    /// Successors the CONSTRAINT pruned, which no action is credited with
    pub constraint_pruned: u64,
}

impl Coverage {
    /// Adds a 0:0 row for each of Next's `actions`, in TLC's order, that no slot counted, as
    /// the generator proved it can never be taken: after the row of the action before it
    pub fn list_untaken(&mut self, actions: &[String]) {
        for (i, a) in actions.iter().enumerate() {
            if self.actions.iter().skip(1).any(|r| r.action == *a) {
                continue;
            }
            // Init's row stays first
            let at = actions[..i]
                .iter()
                .rev()
                .find_map(|b| self.actions.iter().position(|r| r.action == *b))
                .map_or(1, |p| p + 1)
                .min(self.actions.len());
            self.actions.insert(
                at,
                ActionCoverage {
                    action: a.clone(),
                    distinct: 0,
                    generated: 0,
                },
            );
        }
    }
}

/// The state graph `--dump-dot` wrote
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct DumpDot {
    pub path: PathBuf,
    pub nodes: u64,
    pub edges: u64,
}

/// The states `--dump-states` wrote
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct DumpStates {
    pub path: PathBuf,
    pub states: u64,
}

/// What `--coverage`, `--dump-dot` and `--dump-states` reported, from the runner's JSON object
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Diagnostics {
    pub coverage: Option<Coverage>,
    pub dump_dot: Option<DumpDot>,
    pub dump_states: Option<DumpStates>,
}

impl Diagnostics {
    pub fn parse(raw: Option<&Value>) -> Self {
        let field = |k: &str| raw.and_then(|v| v.get(k)).cloned();
        Self {
            coverage: field("coverage").and_then(|v| serde_json::from_value(v).ok()),
            dump_dot: field("dump_dot").and_then(|v| serde_json::from_value(v).ok()),
            dump_states: field("dump_states").and_then(|v| serde_json::from_value(v).ok()),
        }
    }
}

/// What to do when a GPU level outgrows its frontier buffers, or under --compact its candidate
/// buffer, which --frontier also sizes
/// The hint of a fixed fingerprint table that filled, the compiled checker's or tier 0's
pub const TABLE_FULL_HINT: &str =
    "raise --slots or use --compact; on the CPU, leave out --slots to let the table grow";

pub(crate) const FRONTIER_HINT: &str = "a GPU frontier or candidate buffer filled: raise --frontier (states per buffer; under --compact it sizes the candidate buffer too), or rerun on the CPU with --cpu in place of --gpu and without --frontier";

#[cfg(test)]
mod tests {
    #[test]
    fn missing_runner_counts_never_become_a_verdict() {
        let bfs =
            serde_json::json!({"init":1,"distinct":2,"generated_all":4,"depth":2,"seconds":0.1});
        let sim = serde_json::json!({"init":1,"seconds":0.1,"mode":"simulate","simulation":{"init_generated":2,"temporal_checks":1,"traces_completed":3,"states_generated":9,"max_depth_reached":2,"mean_depth":1.5}});
        let decode = |v: &Value| parse_runner(true, &v.to_string(), "");
        assert!(matches!(
            decode(&bfs).verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));
        let run = decode(&sim).simulation.unwrap();
        assert_eq!(
            run.initial,
            Some(InitTotals {
                distinct: 1,
                generated: 2
            })
        );
        assert_eq!(run.temporal_checks, 1);
        for field in ["init_generated", "temporal_checks"] {
            let mut bad = sim.clone();
            bad["simulation"].as_object_mut().unwrap().remove(field);
            assert!(matches!(
                decode(&bad).verdict,
                Verdict::Stopped(Stop {
                    kind: StopKind::Runner,
                    ..
                })
            ));
        }
    }
    use super::*;

    #[test]
    fn only_consistent_terminal_records_can_give_a_verdict() {
        use serde_json::json;
        let counts = json!({"init":1,"init_generated":1, "generated_all":2, "distinct":1, "depth":1, "seconds":0.1});
        let decode = |success, fields: Value| {
            let mut v = counts.clone();
            v.as_object_mut()
                .unwrap()
                .extend(fields.as_object().unwrap().clone());
            parse_runner(success, &v.to_string(), "").verdict
        };
        assert!(matches!(
            decode(true, json!({})),
            Verdict::Passed(Stats { generated: 2, .. })
        ));
        assert!(
            matches!(decode(false, json!({"status":"paused","checkpoint":{"dir":"save"}})), Verdict::Paused { checkpoint, .. } if checkpoint == "save")
        );
        for (success, fields) in [
            (true, json!({"status":"paused","checkpoint":{"dir":"save"}})),
            (
                true,
                json!({"status":"property_violated","property":"P","kind":"action"}),
            ),
            (true, json!({"status":null})),
            (true, json!({"status":"ok","violations":[{}]})),
            (true, json!({"simulation":{}})),
            (true, json!({"init_generated":false})),
            (false, json!({"status":"ok"})),
            (
                false,
                json!({"status":"property_violated","kind":"initial"}),
            ),
            (
                false,
                json!({"status":"property_error","kind":"other","property":"P","raised":"module"}),
            ),
            (
                false,
                json!({"status":"init_atom_error","kind":"initial","atom":"A"}),
            ),
            (
                false,
                json!({"status":"liveness_violated","kind":"temporal","property":"P","lasso":{"stem":0}}),
            ),
            (false, json!({"status":"paused","checkpoint":{"dir":""}})),
            (
                false,
                json!({"status":"violations","violations":[{"kind":"deadlock","states":1,"depth":1,"tlc_cutoff":"stop"}]}),
            ),
            (
                false,
                json!({"runner_stop":{"kind":"init_view_error"},"stopped_bfs":{}}),
            ),
        ] {
            let verdict = decode(success, fields.clone());
            assert!(
                matches!(
                    verdict,
                    Verdict::Stopped(Stop {
                        kind: StopKind::Runner,
                        ..
                    })
                ),
                "{fields}: {verdict:?}"
            );
        }
        let duplicate = format!("{counts}\n{counts}");
        assert!(matches!(
            parse_runner(true, &duplicate, "").verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));
    }

    #[test]
    fn stop_totals_write_init_generated_once_init_is_done() {
        let initial = serde_json::json!({"depth": 1, "generated": 1, "distinct": 1, "queue": 1, "init": null});
        assert_eq!(
            BfsTotals::of(&initial),
            Some(BfsTotals {
                depth: 1,
                generated: 1,
                distinct: 1,
                queue: 1,
                init: None
            })
        );
        let at = |init| BfsTotals {
            depth: 1,
            generated: 3,
            distinct: 1,
            queue: 0,
            init,
        };
        assert_eq!(
            serde_json::to_value(at(Some(InitTotals::counted_once(1)))).unwrap(),
            serde_json::json!({"depth": 1, "generated": 3, "distinct": 1, "queue": 0, "init": 1, "init_generated": 1})
        );
        assert_eq!(
            serde_json::to_value(at(None)).unwrap(),
            serde_json::json!({"depth": 1, "generated": 3, "distinct": 1, "queue": 0, "init": null})
        );
    }

    #[test]
    fn typed_runner_stops_classify_without_stderr_parsing() {
        // Hostile stderr claiming deadlock/frontier overflow/recount limit never overrides
        // the typed runner_stop record
        let hostile =
            "Error: \n   0: checker error: deadlock, frontier overflow, -state replay limit\n";
        let inv_stop = r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"violated","name":"NotSolved"},"other_errors":4,"level_overflow":true}}"#;
        let out = parse_runner(false, inv_stop, hostile);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved"),
            "{:?}",
            out.verdict
        );
        assert!(out.level_overflow);
        // Protocol-only runner_stop objects are stripped and never leaked into `--json`'s `runner`
        assert_eq!(out.raw, None);

        // When runner_stop appears alongside trace/violation fields, only runner_stop is stripped
        let with_trace = r#"{"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1}],"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"violated","name":"NotSolved"},"other_errors":0,"level_overflow":false}}"#;
        let out = parse_runner(false, with_trace, "");
        assert!(
            out.raw
                .as_ref()
                .is_some_and(|v| v.get("runner_stop").is_none() && v.get("trace").is_some())
        );

        // Without runner_stop, parse_runner never parses stderr strings into verdicts
        let crashed = parse_runner(false, "", hostile);
        assert!(matches!(
            crashed.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));
        assert!(!crashed.level_overflow);

        // RecountLimit
        let recount = r#"{"runner_stop":{"kind":"recount_limit","message":"past replay limit","ambiguous":false}}"#;
        let out = parse_runner(false, recount, "");
        assert!(matches!(
            out.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::RecountLimit,
                ..
            })
        ));

        // Capacity stops
        for (wire, want_hint) in [
            ("capacity_table_full", TABLE_FULL_HINT),
            ("capacity_compact_set_full", "raise --compact"),
            ("capacity_frontier_full", FRONTIER_HINT),
            ("capacity_frontier_overflow", FRONTIER_HINT),
            ("capacity_candidate_overflow", FRONTIER_HINT),
        ] {
            let stdout = format!(r#"{{"runner_stop":{{"kind":"{wire}","message":"full"}}}}"#);
            let out = parse_runner(false, &stdout, "");
            let Verdict::Stopped(stop) = out.verdict else {
                panic!("{wire}: {:?}", out.verdict);
            };
            assert_eq!(stop.kind, StopKind::Capacity);
            assert_eq!(stop.hint.as_deref(), Some(want_hint));
        }

        // Liveness atom error (initial vs search) & overflow
        let init_atom =
            r#"{"runner_stop":{"kind":"liveness_atom_error","atom":"P: init","initial":true}}"#;
        assert!(matches!(
            parse_runner(false, init_atom, "").verdict,
            Verdict::Error(EvalError::InitAtom(ref a)) if a == "P: init"
        ));
        let search_atom =
            r#"{"runner_stop":{"kind":"liveness_atom_error","atom":"P: step","initial":false}}"#;
        assert!(matches!(
            parse_runner(false, search_atom, "").verdict,
            Verdict::Error(EvalError::LivenessAtom { ref atom, raised: None }) if atom == "P: step"
        ));
        let atom_ovf = r#"{"runner_stop":{"kind":"liveness_atom_overflow","atom":"P: [A]_v"}}"#;
        assert!(matches!(
            parse_runner(false, atom_ovf, "").verdict,
            Verdict::EncodingLimit(OverflowSite::LivenessAtom(ref a)) if a == "P: [A]_v"
        ));

        // InitViewError & InitEvalError
        assert!(matches!(
            parse_runner(false, r#"{"runner_stop":{"kind":"init_view_error"}}"#, "").verdict,
            Verdict::Error(EvalError::InitView)
        ));
        assert!(matches!(
            parse_runner(
                false,
                r#"{"runner_stop":{"kind":"init_eval_error","message":"Evaluating Init failed: boom"}}"#,
                ""
            )
            .verdict,
            Verdict::Error(EvalError::Init(ref m)) if m == "Evaluating Init failed: boom"
        ));

        // Pruned invariant evaluation error
        let pruned_inv = r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"eval_error","name":"Inv","raised_on":"pruned"},"other_errors":0,"level_overflow":false}}"#;
        assert!(matches!(
            parse_runner(false, pruned_inv, "").verdict,
            Verdict::Error(EvalError::PrunedInvariant { ref name, cause: PrunedCause::Eval, .. }) if name == "Inv"
        ));

        // Malformed invariant/liveness stop records are rejected as Runner errors, never coerced
        for bad in [
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"violated"}}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"eval_error","name":"Inv"}}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"eval_error","name":"Inv","raised_on":"bogus"}}}"#,
            r#"{"runner_stop":{"kind":"liveness_atom_error","initial":true}}"#,
            r#"{"runner_stop":{"kind":"liveness_atom_error","atom":"P"}}"#,
            r#"{"runner_stop":{"kind":"liveness_atom_overflow"}}"#,
            r#"{"runner_stop":{"kind":"checker_bits","errors":1}}"#,
            r#"{"runner_stop":{"kind":"checker_bits","errors":1,"invariant":""}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"deadlock"}}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"deadlock"},"other_errors":4,"level_overflow":false}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"deadlock"},"other_errors":0,"level_overflow":"yes"}}"#,
            r#"{"runner_stop":{"kind":"checker_bits","errors":4,"level_overflow":false}}"#,
            r#"{"runner_stop":{"kind":"checker_bits","errors":9223372036854775824}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"deadlock"},"other_errors":128}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"deadlock"},"other_errors":1}}"#,
            r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"deadlock"},"other_errors":4,"level_overflow":true}}"#,
            r#"{"runner_stop":{"kind":"init_eval_error"}}"#,
            r#"{"runner_stop":{"kind":"init_eval_error","message":""}}"#,
        ] {
            assert!(
                matches!(
                    parse_runner(false, bad, "").verdict,
                    Verdict::Stopped(Stop {
                        kind: StopKind::Runner,
                        ..
                    })
                ),
                "expected Runner stop for {bad}"
            );
        }

        // Contradictory runner_stop alongside success=true or non-ok status fails closed as Runner
        let mixed_ok = r#"{"init":1,"init_generated":1,"distinct":1,"generated_all":1,"depth":1,"seconds":0.01,"runner_stop":{"kind":"init_view_error"}}"#;
        let out = parse_runner(true, mixed_ok, "");
        assert!(matches!(
            out.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));
        assert!(
            out.raw
                .as_ref()
                .is_some_and(|v| v.get("runner_stop").is_none())
        );

        let mixed_status = r#"{"status":"liveness_violated","property":"P","runner_stop":{"kind":"init_view_error"}}"#;
        let out = parse_runner(false, mixed_status, "");
        assert!(matches!(
            out.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));
        assert!(
            out.raw
                .as_ref()
                .is_some_and(|v| v.get("runner_stop").is_none())
        );

        let mixed_ok_status = r#"{"status":"ok","runner_stop":{"kind":"init_view_error"}}"#;
        let out = parse_runner(false, mixed_ok_status, "");
        assert!(matches!(
            out.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));

        // CheckerBits treats a capacity overflow beside deadlock/encoding as a capacity stop,
        // since dropped successors skipped invariant checks; level_overflow still reflects bit 4.
        let bits = format!(
            r#"{{"runner_stop":{{"kind":"checker_bits","errors":{},"invariant":"Inv","level_overflow":true}}}}"#,
            warpspec_abi::ERR_DEADLOCK | warpspec_abi::ERR_ENCODING | warpspec_abi::ERR_TABLE_FULL
        );
        let out = parse_runner(false, &bits, "");
        assert!(matches!(
            out.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert!(out.level_overflow);
    }

    #[test]
    fn a_failure_past_the_replay_limit_is_a_recount_limit_stop() {
        let msg = "the run failed in a level past the 4194304-state replay limit, so warpspec cannot recount TLC's totals at the failure; rerun with --threads 1 and without --compact or --spill";
        let stdout = format!(
            r#"{{"runner_stop":{{"kind":"recount_limit","message":"{msg}","ambiguous":false}}}}"#
        );
        let out = parse_runner(false, &stdout, "");
        let Verdict::Stopped(stop) = out.verdict else {
            panic!("a stop: {:?}", out.verdict)
        };
        assert_eq!(stop, Stop::new(StopKind::RecountLimit, msg));
        assert_eq!(out.stopped_bfs, None);
    }

    #[test]
    fn continue_stops_on_an_unordered_tie_rather_than_guess() {
        // ContinueKinds: Boom's Assert expanding x = 1 (depth 2), and Inv's error on x = 3, a
        // successor of x = 2 (depth 3), both met expanding level 2
        let found = |failure, depth, first| Found {
            failure,
            states: 1,
            depth,
            trace: None,
            trace_text: None,
            trace_error: None,
            first,
            pruned_state: None,
            placed: None,
        };
        let assert = |first| {
            found(
                Failure::Next {
                    action: Some("Boom".into()),
                    raised: Raised::Assert,
                    stage: CheckStage::Next,
                },
                2,
                first,
            )
        };
        let eval = |first| {
            found(
                Failure::Evaluation {
                    name: "Inv".into(),
                    on: EvaluatedOn::Later(ContinuedRaise {
                        own: Some(RaisedKind::Core),
                        state: None,
                        replay: InvariantReplay::Quiet,
                    }),
                },
                3,
                first,
            )
        };

        let placed = Violations::new(vec![eval(Some((2, 1, 0))), assert(Some((2, 0, 0)))]).unwrap();
        assert_eq!(placed.unordered(), None);
        let stop = placed.tlc_stop().unwrap();
        assert_eq!(stop.failure.kind(), "assert");
        assert_eq!(stop.failure.verdict().exit_code(Mode::Exhaustive), 14);

        // the spill tier keeps no place, and ranking alone would stop on the evaluation (76)
        let spilled = Violations::new(vec![eval(None), assert(None)]).unwrap();
        let why = spilled.unordered().unwrap();
        assert!(why.contains("depth 2"), "{why}");
        assert!(
            why.contains("assert") && why.contains("evaluation Inv"),
            "{why}"
        );

        // a failure a level later than the stop needs no order
        let later = found(
            Failure::Evaluation {
                name: "Inv".into(),
                on: EvaluatedOn::Later(ContinuedRaise {
                    own: None,
                    state: None,
                    replay: InvariantReplay::unreplayed(),
                }),
            },
            4,
            None,
        );
        let lone = Violations::new(vec![later, assert(None)]).unwrap();
        assert_eq!(lone.unordered(), None);
        assert_eq!(lone.tlc_stop().unwrap().failure.kind(), "assert");
    }

    #[test]
    fn same_depth_invariants_order_by_discovery_position() {
        let inv = |name: &str, depth: u64, first: Option<(u64, u64, u64)>| Found {
            failure: Failure::Invariant(name.into()),
            states: 1,
            depth,
            trace: None,
            trace_text: None,
            trace_error: None,
            first,
            pruned_state: None,
            placed: None,
        };
        let ordered = Violations::new(vec![
            inv("Late", 1, Some((0, 1, 0))),
            inv("Early", 1, Some((0, 0, 0))),
            inv("Unplaced", 1, None),
            inv("Deeper", 2, Some((1, 0, 0))),
        ])
        .unwrap();
        let names: Vec<_> = ordered
            .all()
            .iter()
            .filter_map(|f| f.failure.name())
            .collect();
        assert_eq!(names, vec!["Early", "Late", "Unplaced", "Deeper"]);

        // Equal discovery positions preserve config order
        let tied = Violations::new(vec![
            inv("FirstInCfg", 1, Some((0, 0, 0))),
            inv("SecondInCfg", 1, Some((0, 0, 0))),
        ])
        .unwrap();
        let tied_names: Vec<_> = tied.all().iter().filter_map(|f| f.failure.name()).collect();
        assert_eq!(tied_names, vec!["FirstInCfg", "SecondInCfg"]);
        assert!(tied.unordered().is_none());
        assert!(matches!(tied.settle(Counter::Compiled), Settled::Ran(_)));

        // Unplaced same-depth invariants (after spilling to disk) refuse cleanly instead of
        // guessing configuration order
        let spilled_tie =
            Violations::new(vec![inv("Late", 2, None), inv("Early", 2, None)]).unwrap();
        assert!(spilled_tie.unordered().is_some());
        assert!(matches!(
            spilled_tie.settle(Counter::Compiled),
            Settled::Stopped(at) if matches!(at.verdict, Verdict::Stopped(ref s) if s.kind == StopKind::Runner)
        ));

        // Unplaced invariants at distinct depths have a unique order and still settle cleanly
        let spilled_distinct =
            Violations::new(vec![inv("Shallow", 2, None), inv("Deep", 3, None)]).unwrap();
        assert!(spilled_distinct.unordered().is_none());
        assert!(matches!(
            spilled_distinct.settle(Counter::Compiled),
            Settled::Ran(_)
        ));
    }

    /// TLC 2026.11.28, `-workers 1`: x = 0 steps to x = 1, whose invariant raises, then to
    /// x = 2, whose invariant TLC's replay of the step meets first
    #[test]
    fn an_invariant_error_on_a_successor_exits_as_tlcs_replay_says() {
        let runner =
            |replay: Value| InvariantReplay::of_runner(Some(&replay)).expect("valid replay");
        let raised = |kind: RaisedKind| InvariantReplay::Raised {
            check: ReplayCheck::Invariant,
            kind,
        };
        let bfs = |replay: InvariantReplay| {
            Verdict::Error(EvalError::Invariant {
                name: "Inv".into(),
                replay,
            })
            .exit_code(Mode::Exhaustive)
        };
        assert_eq!(bfs(raised(RaisedKind::Core)), 75);
        assert_eq!(bfs(raised(RaisedKind::Module)), 255);
        assert_eq!(bfs(raised(RaisedKind::Assert)), 14);
        assert_eq!(bfs(InvariantReplay::Quiet), 76);
        // never TLC's 76 for a replay no pass told, and the check stops before it reports
        assert_eq!(bfs(InvariantReplay::unreplayed()), 1);
        assert_eq!(bfs(raised(RaisedKind::Undefined)), 1);
        assert!(
            raised(RaisedKind::Undefined)
                .unsettled(CheckMode::Bfs)
                .is_some()
        );
        assert_eq!(raised(RaisedKind::Module).unsettled(CheckMode::Bfs), None);
        // a false check ends the breadth-first replay with no exit of its own
        assert_eq!(bfs(InvariantReplay::Violated(ViolatedCheck::Invariant)), 76);
        // TLC 2026.11.28 `-dfid 3`: the replay's first failed check records its own code,
        // whatever the class of an error, and `-dfid 2` stops in its last level, with none
        let dfid = |replay: InvariantReplay| {
            Verdict::Error(EvalError::Invariant {
                name: "Inv".into(),
                replay,
            })
            .exit_code(Mode::Dfid)
        };
        assert_eq!(dfid(raised(RaisedKind::Module)), 76);
        assert_eq!(dfid(InvariantReplay::Quiet), 76);
        assert_eq!(dfid(InvariantReplay::Skipped), 76);
        assert_eq!(
            dfid(InvariantReplay::Violated(ViolatedCheck::Invariant)),
            12
        );
        let next =
            runner(serde_json::json!({"outcome": "raised", "check": "next", "kind": "error"}));
        assert_eq!(dfid(next.clone()), 255);
        assert_eq!(next.unsettled(CheckMode::Dfid), None);
        // the breadth-first replay reads the class, which the compiled model does not tell
        assert_eq!(bfs(next.clone()), 1);
        assert!(next.unsettled(CheckMode::Bfs).is_some());
        let unnamed =
            runner(serde_json::json!({"outcome": "raised", "check": "invariant", "name": "Inv"}));
        assert_eq!(dfid(unnamed.clone()), 76);
        assert_eq!(bfs(unnamed), 1);
        // a replay the run could not follow is refused in either
        assert_eq!(dfid(InvariantReplay::unreplayed()), 1);
        assert!(
            InvariantReplay::unreplayed()
                .unsettled(CheckMode::Dfid)
                .is_some()
        );

        // the runner names the class, or the successor whose class the generator tells
        assert_eq!(
            runner(
                serde_json::json!({"outcome": "raised", "check": "invariant", "kind": "module"})
            ),
            raised(RaisedKind::Module)
        );
        let state = serde_json::json!({"tla": {"x": "2"}, "level": 2});
        assert_eq!(
            runner(
                serde_json::json!({"outcome": "raised", "check": "invariant", "kind": null, "name": "Inv", "state": state})
            ),
            InvariantReplay::Unclassified {
                check: ReplayCheck::Invariant,
                invariant: "Inv".into(),
                state: Box::new(state),
            }
        );
        assert_eq!(
            runner(serde_json::json!({"outcome": "quiet"})),
            InvariantReplay::Quiet
        );
        assert_eq!(
            runner(serde_json::json!({"outcome": "skipped"})),
            InvariantReplay::Skipped
        );
        assert_eq!(
            runner(serde_json::json!({"outcome": "violated", "check": "action_property"})),
            InvariantReplay::Violated(ViolatedCheck::ActionProperty)
        );
        for malformed in [
            serde_json::json!({"outcome":"violated","check":"next"}),
            serde_json::json!({"outcome":"raised","check":"next","kind":"bogus"}),
            serde_json::json!({"outcome":"quiet","check":"invariant"}),
        ] {
            assert_eq!(
                InvariantReplay::of_runner(Some(&malformed))
                    .unwrap_err()
                    .kind,
                StopKind::Runner
            );
        }
        // a compiled model's evaluation error computing a successor may be a module's
        assert!(matches!(
            runner(serde_json::json!({"outcome": "raised", "check": "next", "kind": "error"})),
            InvariantReplay::Unclassed {
                check: ReplayCheck::Next,
                ..
            }
        ));
        assert!(matches!(
            runner(serde_json::json!({"outcome": "unknown", "why": "w"})),
            InvariantReplay::Unknown(w) if w == "w"
        ));

        // `-continue` exits with the error's own class unless the replay raised first, and
        // `warpspec check --continue` with EC 2111's code where it ranks the error first
        let continued = |own, replay| Failure::Evaluation {
            name: "Inv".into(),
            on: EvaluatedOn::Later(ContinuedRaise {
                own,
                state: None,
                replay,
            }),
        };
        let exit = |f: &Failure| f.verdict().exit_code(Mode::Exhaustive);
        let assert_quiet = continued(Some(RaisedKind::Assert), InvariantReplay::Quiet);
        assert_eq!(exit(&assert_quiet), 14);
        assert_eq!(assert_quiet.ranked_exit(Mode::Exhaustive), 76);
        assert_eq!(assert_quiet.unsettled_exit(), None);
        assert_eq!(
            exit(&continued(Some(RaisedKind::Core), InvariantReplay::Quiet)),
            255
        );
        assert_eq!(exit(&continued(None, raised(RaisedKind::Core))), 75);
        let unknown = continued(None, InvariantReplay::Quiet);
        assert_eq!(exit(&unknown), 1);
        assert!(unknown.unsettled_exit().is_some());
    }

    #[test]
    fn a_level_lists_each_of_its_failures() {
        let meta = warpspec_lir::meta::ModelMeta::parse(serde_json::json!({
            "name": "M", "words": 1, "init": [0], "init_generated": 1,
            "check_deadlock": true, "invariant_names": ["Inv"],
            "inv_eval_error": 1u32 << 30, "inv_overflow": 1u32 << 29, "liveness": null,
            "symmetry": false,
        }))
        .unwrap();
        let stop = warpspec_lir::meta::Stop::new(
            warpspec_abi::ERR_INVARIANT
                | warpspec_abi::ERR_ENCODING
                | warpspec_abi::ERR_TABLE_FULL
                | warpspec_abi::ERR_DEADLOCK,
            1,
        );
        let got: Vec<String> = gpu_level_failures(&meta, &stop)
            .iter()
            .map(|v| format!("{v:?}"))
            .collect();
        let want: Vec<String> = [
            Verdict::Violated {
                property: "Inv".into(),
            },
            Verdict::EncodingLimit(OverflowSite::Next {
                action: None,
                site: None,
            }),
            Verdict::Deadlock,
        ]
        .iter()
        .map(|v| format!("{v:?}"))
        .collect();
        assert_eq!(got, want);
        assert!(gpu_level_failures(&meta, &warpspec_lir::meta::Stop::new(0, 0)).is_empty());
        // Undecodable GPU invariant codes fail closed as Runner errors (including mixed masks)
        for bad_code in [0u32, 99] {
            for mask in [
                warpspec_abi::ERR_INVARIANT,
                warpspec_abi::ERR_DEADLOCK | warpspec_abi::ERR_INVARIANT,
            ] {
                let bad = warpspec_lir::meta::Stop::new(mask, bad_code);
                let parsed = parse_runner(false, &gpu_stop_record(&meta, &bad).to_string(), "");
                assert!(matches!(
                    parsed.verdict,
                    Verdict::Stopped(Stop {
                        kind: StopKind::Runner,
                        ..
                    })
                ));
            }
            let bad = warpspec_lir::meta::Stop::new(warpspec_abi::ERR_INVARIANT, bad_code);
            assert!(gpu_level_failures(&meta, &bad).is_empty());
        }
    }

    #[test]
    fn parses_color_eyre_reports() {
        let stderr = "level 1\nError: \n   0: \u{1b}[91mchecker error: invariant violated: NotSolved, table full\u{1b}[0m\n\nLocation:\n   host/src/main.rs:239\n";
        let stdout = r#"{"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"violated","name":"NotSolved"},"other_errors":8,"level_overflow":false}}"#;
        let out = parse_runner(false, stdout, stderr);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        assert_eq!(out.log, vec!["level 1".to_string()]);
    }

    /// The failure a generator's record names decides the verdict, whatever its stderr says,
    /// so a spec string spelling an error report cannot change it
    #[test]
    fn generator_failures_come_from_the_record() {
        let forged =
            "Error: \n   0: Assumption line 3, col 8 to line 3, col 12 of module M is false\n";
        let failed = |f: GenFailure| GenMeta {
            failure: Some(f),
            finished: true,
            ..GenMeta::started()
        };
        let other = generator_failure(
            &failed(GenFailure::Other("unsupported: x".into())),
            forged.as_bytes(),
            Some(1),
        );
        assert!(
            matches!(other, Verdict::Stopped(ref s) if s.kind == StopKind::Generation && s.message == "unsupported: x"),
            "{other:?}"
        );
        let assumed = generator_failure(
            &failed(GenFailure::Assumption("Assumption a is false".into())),
            b"",
            Some(1),
        );
        assert!(
            matches!(assumed, Verdict::Error(EvalError::Assumption(ref m)) if m == "Assumption a is false")
        );
        let level = generator_failure(
            &failed(GenFailure::InvariantLevel {
                invariant: "Inv".into(),
            }),
            b"",
            Some(76),
        );
        assert_eq!(level.exit_code(Mode::Exhaustive), 76);
        assert!(matches!(level, Verdict::Error(EvalError::InvariantLevel(ref n)) if n == "Inv"));
        let temporal = generator_failure(
            &failed(GenFailure::Temporal {
                property: "P".into(),
                failure: TemporalFailure::DivisionByZero,
            }),
            b"",
            Some(255),
        );
        assert!(
            matches!(temporal, Verdict::Error(EvalError::Temporal { ref property, failure: TemporalFailure::DivisionByZero }) if property == "P"),
            "{temporal:?}"
        );
        // typed hints come strictly from GenMeta.hint, never from scanning failure strings
        let hostile_msg = generator_failure(
            &failed(GenFailure::Other(
                "not found module liveness fairness PROPERTY".into(),
            )),
            b"",
            Some(1),
        );
        assert!(
            matches!(hostile_msg, Verdict::Stopped(ref s) if s.hint.is_none()),
            "{hostile_msg:?}"
        );
        let hinted = generator_failure(
            &GenMeta {
                failure: Some(GenFailure::Other("module Foo not found".into())),
                hint: Some(GenHint::MissingModule),
                finished: true,
                ..GenMeta::started()
            },
            b"",
            Some(1),
        );
        assert!(
            matches!(hinted, Verdict::Stopped(ref s) if s.hint.as_deref().is_some_and(|h| h.contains("--lib"))),
            "{hinted:?}"
        );
        // a crash names no failure, so its stderr is only the message
        let crashed = generator_failure(&GenMeta::started(), forged.as_bytes(), None);
        assert!(
            matches!(crashed, Verdict::Stopped(ref s) if s.kind == StopKind::Generation && s.message.starts_with("the generator was killed by a signal")),
            "{crashed:?}"
        );
    }

    /// TLC 1.8's exits, checked against its jar: a breadth-first check exits with the error's
    /// own code, while `-simulate` and `-dfid` raise any error computing a successor as their
    /// generic error and file a `[][A]_v` conjunct's with liveness. When the breadth-first
    /// search's liveness step on the stopped state raised, TLC skips its replay and exits with
    /// the code it recorded at the stop
    #[test]
    fn exit_codes_follow_tlcs_search_mode() {
        let next = |raised, keep_call_stack| EvalError::Next {
            action: None,
            raised,
            stage: CheckStage::Next,
            keep_call_stack,
        };
        let prop = |raised, keep_call_stack| EvalError::ActionProperty {
            property: "P".into(),
            raised,
            keep_call_stack,
        };
        let pruned = |cause| EvalError::PrunedInvariant {
            name: "Inv".into(),
            cause,
            keep_call_stack: KeepCallStack::Cleared,
        };
        use KeepCallStack::{Cleared, Kept};
        let cases = [
            (next(Raised::Error, Kept), [75, 255, 255]),
            (next(Raised::Module, Kept), [255, 255, 255]),
            (next(Raised::Assert, Kept), [14, 255, 255]),
            (prop(Raised::Error, Kept), [75, 13, 13]),
            (prop(Raised::Module, Kept), [255, 13, 13]),
            (next(Raised::Error, Cleared), [255, 255, 255]),
            (next(Raised::Undefined, Cleared), [255, 255, 255]),
            (next(Raised::Assert, Cleared), [14, 255, 255]),
            (prop(Raised::Error, Cleared), [13, 13, 13]),
            (prop(Raised::Assert, Cleared), [13, 13, 13]),
            (pruned(PrunedCause::Eval), [76, 76, 76]),
            (pruned(PrunedCause::Assert), [76, 76, 76]),
            (EvalError::Init("f[3]".into()), [75, 255, 75]),
        ];
        for (e, want) in cases {
            let got = [Mode::Exhaustive, Mode::Simulate, Mode::Dfid].map(|m| e.exit_code(m));
            assert_eq!(got, want, "{e:?}");
        }
    }

    #[test]
    fn gpu_liveness_atom_errors_keep_their_phase() {
        use warpspec_lir::meta::{AtomError, AtomPhase, InitCutoff};
        let parsed = |phase| {
            let e = AtomError {
                atom: "P: initial predicate".to_string(),
                phase,
            };
            parse_runner(false, &liveness_atom_error_record(&e).to_string(), "").verdict
        };
        // an initial predicate's error stops TLC inside Init, exit 75
        let init = parsed(AtomPhase::Init(InitCutoff {
            generated: 2,
            distinct: 2,
        }));
        assert!(
            matches!(&init, Verdict::Error(EvalError::InitAtom(n)) if n == "P: initial predicate"),
            "{init:?}"
        );
        assert_eq!(init.exit_code(Mode::Exhaustive), 75);
        // any other atom's is raised as TLC's search adds a state to the liveness graph, its
        // general error (exit 255), with no behavior where the GPU pass cannot tell what it raised
        let search = parsed(AtomPhase::Search);
        assert!(
            matches!(&search, Verdict::Error(EvalError::LivenessAtom { atom, raised: None }) if atom == "P: initial predicate"),
            "{search:?}"
        );
        assert_eq!(search.exit_code(Mode::Exhaustive), 255);
    }

    #[test]
    fn unplaced_effect_discards_the_whole_search_even_without_totals() {
        let summary = serde_json::json!({
            "init":1,"init_generated":1,"distinct":600,"generated_all":601,"depth":600,"seconds":0.01,
            "verification_trace":[{"state":1}],
            "status":"violations","violations":[
                {"kind":"encoding_overflow","name":"Quit","states":1,"depth":511},
                {"kind":"invariant","name":"Late","states":1,"depth":551}
            ]
        });
        let site = Site {
            id: 1,
            kind: SiteKind::InvariantEffect,
            at: "Quit".into(),
            detail: "Quit".into(),
        };
        let out = parse_for_model(false, &summary.to_string(), "", &[site]);
        assert!(matches!(
            out.verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Unsettled,
                ..
            })
        ));
        assert!(out.stopped_bfs.is_none());
        assert!(out.raw.is_none() && out.verification_trace.is_none());
    }

    #[test]
    fn continued_effect_rejects_an_unverified_error_trace() {
        let summary = serde_json::json!({
            "init":1,"init_generated":1,"distinct":8,"generated_all":9,"depth":8,"seconds":0.01,
            "status":"violations","violations":[
                {"kind":"encoding_overflow","name":"Quit","states":1,"depth":4,"tlc_cutoff":"after"},
                {"kind":"evaluation","name":"Real","states":2,"depth":2,
                 "trace":[{"state":1},{"state":2}],"text":"a different error",
                 "tlc_cutoff":"stop","stop_trace":false,
                 "stopped_bfs":{"generated":2,"distinct":2,"depth":2,"queue":0}}
            ]
        });
        let site = Site {
            id: 1,
            kind: SiteKind::InvariantEffect,
            at: "Quit".into(),
            detail: "Quit".into(),
        };
        let out = parse_for_model(false, &summary.to_string(), "a different error", &[site]);
        let Verdict::Stopped(stop) = out.verdict else {
            panic!("unverified error trace")
        };
        assert!(
            stop.message
                .contains("could not verify the requested trace")
        );
        assert_eq!(
            out.stopped_bfs
                .as_ref()
                .and_then(StopTotals::exact)
                .unwrap()
                .generated,
            2
        );
        assert!(
            out.raw.is_none()
                && out.trace.is_none()
                && out.trace_text.is_none()
                && out.log.is_empty()
        );
    }

    #[test]
    fn continued_stop_rejects_an_unverified_trace_without_an_effect() {
        // the ordered replay could not confirm the deadlock's trace leads to TLC's stop, so
        // neither the report nor a POSTCONDITION may read it, runtime effect or not
        let summary = serde_json::json!({
            "init":1,"init_generated":1,"distinct":3,"generated_all":3,"depth":2,"seconds":0.01,
            "status":"violations","violations":[
                {"kind":"deadlock","name":null,"states":2,"depth":2,
                 "trace":[{"state":1},{"state":2}],"text":"another deadlock",
                 "tlc_cutoff":"stop","stop_trace":false,
                 "stopped_bfs":{"generated":3,"distinct":3,"depth":2,"queue":1}}
            ]
        });
        let out = parse_for_model(false, &summary.to_string(), "another deadlock", &[]);
        let Verdict::Stopped(stop) = out.verdict else {
            panic!("unverified deadlock trace: {:?}", out.verdict)
        };
        // the default check hands it to tier 0, which rebuilds the trace through TLC's actions
        assert_eq!(stop.kind, StopKind::Unsettled);
        assert_eq!(stop.kind.exit_code(), 1);
        assert!(
            stop.message
                .contains("could not verify the requested trace for the earlier deadlock"),
            "{}",
            stop.message
        );
        assert!(out.trace.is_none() && out.trace_text.is_none());
    }

    /// A stop the ordered replay placed, whose trace ends at a pruned successor holding a value
    /// warpspec cannot print (`trace_unprintable`), keeps its verdict and totals, traceless;
    /// any other trace the search could not find, such as past `--trace-limit`, stops the run
    #[test]
    fn continued_stop_keeps_its_verdict_only_with_an_unprintable_trace() {
        let summary = |gap: &str| {
            serde_json::json!({
                "init":1,"init_generated":1,"distinct":1,"generated_all":2,"depth":1,"seconds":0.01,
                "status":"violations","violations":[
                    serde_json::from_str::<Value>(&format!(
                        r#"{{"kind":"deadlock","name":null,"states":1,"depth":1,
                            "trace":null,"text":null,{gap}
                            "tlc_cutoff":"stop","stop_trace":false,
                            "stopped_bfs":{{"generated":2,"distinct":1,"depth":1,"queue":0}}}}"#
                    ))
                    .expect("a violation")
                ]
            })
            .to_string()
        };
        let out = parse_for_model(
            false,
            &summary(
                r#""trace_error":"the pruned successor's y cannot be printed","trace_unprintable":true,"#,
            ),
            "",
            &[],
        );
        assert!(
            matches!(out.verdict, Verdict::Deadlock),
            "{:?}",
            out.verdict
        );
        assert_eq!(out.verdict.exit_code(Mode::Exhaustive), 11);
        assert!(out.trace.is_none() && out.trace_text.is_none());
        let Some(StopTotals::Interrupted(ref stop)) = out.stopped_bfs else {
            panic!("the stop's totals: {:?}", out.stopped_bfs)
        };
        assert_eq!(
            (
                stop.totals.generated,
                stop.totals.distinct,
                stop.totals.queue
            ),
            (2, 1, 0)
        );
        for gap in [
            r#""trace_error":"the trace search passed --trace-limit (2 states)","#,
            r#""trace_error":"the trace search passed --trace-limit (2 states)","trace_unprintable":false,"#,
        ] {
            let out = parse_for_model(false, &summary(gap), "", &[]);
            assert!(
                matches!(out.verdict, Verdict::Stopped(_)),
                "{gap}: {:?}",
                out.verdict
            );
            assert_eq!(out.verdict.exit_code(Mode::Exhaustive), 1, "{gap}");
            assert!(out.trace.is_none() && out.trace_text.is_none());
        }
    }

    #[test]
    fn continued_failures_rank_for_the_exit_code() {
        let summary = |violations: &str| {
            format!(
                r#"{{"init":1,"init_generated":1,"distinct":8,"generated_all":8,"depth":6,"seconds":0.01,"status":"violations","violations":{violations}}}"#
            )
        };
        let dead = r#"{"kind":"deadlock","name":null,"states":2,"depth":2,"trace":[{"state":1}],"text":"Error: Deadlock reached.\n"}"#;
        let inv = r#"{"kind":"invariant","name":"NotTwo","states":1,"depth":3,"trace":[{"state":1},{"state":2},{"state":3}],"text":null}"#;
        let over = r#"{"kind":"encoding_overflow","name":null,"states":5,"depth":4,"trace":null,"text":null,"trace_error":"the trace search passed --trace-limit (1 states)"}"#;

        // with no replay to place where TLC's -continue stops, neither the failures past the
        // stop nor its totals are known, so the run stops without a verdict
        for list in [
            format!("[{dead},{inv}]"),
            format!("[{dead},{over}]"),
            format!("[{dead}]"),
        ] {
            let out = parse_runner(false, &summary(&list), "");
            let Verdict::Stopped(ref stop) = out.verdict else {
                panic!("an unplaced stop: {:?}", out.verdict)
            };
            assert_eq!(stop.kind, StopKind::Runner, "{list}");
            assert!(
                stop.message.starts_with("the --continue search "),
                "{}",
                stop.message
            );
            assert_eq!(stop.hint.as_deref(), Some(CONTINUE_PLACE_HINT), "{list}");
            assert_eq!(out.verdict.exit_code(Mode::Exhaustive), 1);
            assert!(out.trace.is_none() && out.stopped_bfs.is_none(), "{list}");
        }

        // the replay placed the deadlock first: TLC stops there with its totals and the
        // deadlock's verified trace, and the invariant it never reached is gone
        let placed = |inv_cut: &str| {
            let dead = r#"{"kind":"deadlock","name":null,"states":2,"depth":2,"trace":[{"state":1},{"state":2}],"text":"State 1","tlc_cutoff":"stop","stop_trace":true,"stopped_bfs":{"generated":3,"distinct":3,"depth":2,"queue":1,"init":1,"init_generated":1}}"#;
            let inv = format!(
                r#"{{"kind":"invariant","name":"NotTwo","states":1,"depth":3,"trace":[{{"state":1}},{{"state":2}},{{"state":3}}],"text":"State 1","tlc_cutoff":"{inv_cut}"}}"#
            );
            parse_runner(false, &summary(&format!("[{inv},{dead}]")), "")
        };
        for (cut, before) in [("after", &[][..]), ("before", &["NotTwo"][..])] {
            let out = placed(cut);
            assert!(
                matches!(out.verdict, Verdict::Deadlock),
                "{:?}",
                out.verdict
            );
            assert_eq!(out.verdict.exit_code(Mode::Exhaustive), 11);
            assert_eq!(
                out.trace.as_ref().and_then(Value::as_array).map(Vec::len),
                Some(2)
            );
            let Some(StopTotals::Interrupted(ref stop)) = out.stopped_bfs else {
                panic!("the stop's totals: {:?}", out.stopped_bfs)
            };
            assert_eq!(
                (
                    stop.totals.generated,
                    stop.totals.distinct,
                    stop.totals.queue
                ),
                (3, 3, 1)
            );
            assert_eq!(stop.counter, Counter::Compiled);
            assert_eq!(stop.before_names(), before);
            assert!(stop.raised.is_none());
        }

        // an empty or malformed list is the runner's fault, not a pass
        for bad in [
            "[]",
            r#"[{"kind":"invariant","name":null,"states":1,"depth":1}]"#,
        ] {
            assert!(matches!(
                parse_runner(false, &summary(bad), "").verdict,
                Verdict::Stopped(Stop {
                    kind: StopKind::Runner,
                    ..
                })
            ));
        }
    }

    #[test]
    fn frontier_overflow_hints_at_the_flag() {
        let stdout = r#"{"runner_stop":{"kind":"capacity_frontier_overflow","message":"frontier overflow: 20000000 > 16777216"}}"#;
        let Verdict::Stopped(stop) = parse_runner(false, stdout, "").verdict else {
            panic!("a stop")
        };
        assert_eq!(stop.kind, StopKind::Capacity);
        assert_eq!(stop.message, "frontier overflow: 20000000 > 16777216");
        assert!(
            stop.hint
                .as_deref()
                .is_some_and(|h| h.contains("raise --frontier"))
        );
        let full_out =
            r#"{"runner_stop":{"kind":"capacity_frontier_full","message":"frontier full"}}"#;
        let Verdict::Stopped(full) = parse_runner(false, full_out, "").verdict else {
            panic!("a stop")
        };
        assert!(
            full.hint
                .as_deref()
                .is_some_and(|h| h.contains("raise --frontier"))
        );
        let cand = r#"{"runner_stop":{"kind":"capacity_candidate_overflow","message":"candidate overflow: 9 > 8"}}"#;
        assert!(matches!(
            parse_runner(false, cand, "").verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
    }

    #[test]
    fn ranks_errors_of_one_level() {
        let bits = |err: u64, inv: &str| {
            let stdout = format!(
                r#"{{"runner_stop":{{"kind":"checker_bits","errors":{err},"invariant":"{inv}","level_overflow":{}}}}}"#,
                err & warpspec_abi::ERR_ENCODING != 0
            );
            parse_runner(false, &stdout, "").verdict
        };
        assert!(matches!(
            bits(warpspec_abi::ERR_DEADLOCK | warpspec_abi::ERR_ENCODING, ""),
            Verdict::Deadlock
        ));
        assert!(matches!(
            bits(
                warpspec_abi::ERR_INVARIANT | warpspec_abi::ERR_DEADLOCK,
                "Inv"
            ),
            Verdict::Deadlock
        ));
        assert!(
            matches!(bits(warpspec_abi::ERR_ENCODING | warpspec_abi::ERR_INVARIANT, "Inv"), Verdict::Violated { ref property } if property == "Inv")
        );
        // Capacity overflow alongside deadlock or encoding overflow means dropped successors
        // skipped invariant checks, so raw CheckerBits must stop with Capacity instead of
        // claiming Deadlock or EncodingLimit.
        assert!(matches!(
            bits(
                warpspec_abi::ERR_ENCODING | warpspec_abi::ERR_TABLE_FULL,
                ""
            ),
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert!(matches!(
            bits(warpspec_abi::ERR_DEADLOCK, ""),
            Verdict::Deadlock
        ));
        assert!(matches!(
            bits(
                warpspec_abi::ERR_TABLE_FULL | warpspec_abi::ERR_DEADLOCK,
                ""
            ),
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert!(matches!(
            bits(
                warpspec_abi::ERR_FRONTIER_FULL | warpspec_abi::ERR_DEADLOCK,
                ""
            ),
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert!(
            matches!(bits(warpspec_abi::ERR_INVARIANT | warpspec_abi::ERR_TABLE_FULL, "NonZero"), Verdict::Violated { ref property } if property == "NonZero")
        );
        let full = parse_runner(
            false,
            r#"{"runner_stop":{"kind":"capacity_compact_set_full","message":"compact set full at depth 3"}}"#,
            "",
        )
        .verdict;
        assert!(matches!(
            full,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert_eq!(full.exit_code(Mode::Exhaustive), 1);
    }

    #[test]
    fn gpu_stop_value_invalidates_incomplete_verdicts_on_capacity_overflow() {
        use warpspec_abi::{
            ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL,
            ERR_TABLE_FULL,
        };
        use warpspec_lir::meta::{InitCutoff, ModelMeta, Pruned, Stop as KernelStop};

        let base_meta = || {
            let mut m = ModelMeta::parse(serde_json::json!({
                "name": "M", "words": 1, "init": [0], "init_generated": 1,
                "check_deadlock": true, "invariant_names": ["Inv"],
                "inv_eval_error": 1u32 << 30, "inv_overflow": 1u32 << 29, "liveness": null,
                "symmetry": false,
            }))
            .unwrap();
            m.inv_one_code = true;
            m
        };
        let parse_gpu = |meta: &ModelMeta, stop: &KernelStop| {
            parse_runner(false, &gpu_stop_record(meta, stop).to_string(), "").verdict
        };

        let m = base_meta();
        // Deadlock or encoding overflow beside any capacity overflow must never claim a spec
        // verdict directly; fail closed to Capacity.
        for cap in [ERR_TABLE_FULL, ERR_FRONTIER_FULL, ERR_SET_FULL] {
            for spec in [ERR_DEADLOCK, ERR_ENCODING, ERR_DEADLOCK | ERR_INVARIANT] {
                let stop =
                    KernelStop::new(cap | spec, if spec & ERR_INVARIANT != 0 { 1 } else { 0 });
                assert!(gpu_capacity_invalidates_verdict(&m, &stop), "{stop:?}");
                assert!(
                    matches!(
                        parse_gpu(&m, &stop),
                        Verdict::Stopped(Stop {
                            kind: StopKind::Capacity,
                            ..
                        })
                    ),
                    "{stop:?}"
                );
            }
        }

        // Single-code invariant alone without SYMMETRY, VIEW, or pruned checks stays sound.
        let one_inv = KernelStop::new(ERR_TABLE_FULL | ERR_INVARIANT, 1);
        assert!(!gpu_capacity_invalidates_verdict(&m, &one_inv));
        assert!(matches!(
            parse_gpu(&m, &one_inv),
            Verdict::Violated { ref property } if property == "Inv"
        ));

        // Under SYMMETRY, VIEW, multiple invariant codes, or pruned checks, an invariant beside
        // a capacity overflow is unsettled and must fail closed to Capacity.
        for mutating in [
            |x: &mut ModelMeta| x.symmetry = true,
            |x: &mut ModelMeta| x.view = true,
            |x: &mut ModelMeta| x.inv_one_code = false,
            |x: &mut ModelMeta| x.pruned = Pruned::Checked(Default::default()),
        ] {
            let mut mm = base_meta();
            mutating(&mut mm);
            assert!(gpu_capacity_invalidates_verdict(&mm, &one_inv));
            assert!(matches!(
                parse_gpu(&mm, &one_inv),
                Verdict::Stopped(Stop {
                    kind: StopKind::Capacity,
                    ..
                })
            ));
        }

        // A seed-level stop already resolved across all of Init stays a violation.
        let init_stop = KernelStop::in_init(
            ERR_SET_FULL | ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 1,
            },
        );
        assert!(!gpu_capacity_invalidates_verdict(&m, &init_stop));
        assert!(matches!(
            parse_gpu(&m, &init_stop),
            Verdict::Violated { ref property } if property == "Inv"
        ));

        // An undecodable invariant code still fails closed as Runner even beside capacity bits.
        let bad_inv = KernelStop::new(ERR_TABLE_FULL | ERR_INVARIANT, 99);
        assert!(matches!(
            parse_gpu(&m, &bad_inv),
            Verdict::Stopped(Stop {
                kind: StopKind::Runner,
                ..
            })
        ));
    }

    #[test]
    fn parses_counterexample_trace_and_liveness_violations() {
        let trace_stderr = concat!(
            "Error: Invariant NotSolved is violated.\n",
            "Error: The behavior up to this point is:\n",
            "State 1: <Initial predicate>\n",
            "/\\ big = 0\n",
            "/\\ small = 0\n\n",
            "Error: \n",
            "   0: \u{1b}[91mchecker error: invariant violated: NotSolved\u{1b}[0m\n",
        );
        let trace_stdout = r#"{"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1,"action":"Initial predicate","vars":{"big":0,"small":0}}],"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"violated","name":"NotSolved"},"other_errors":0,"level_overflow":false}}"#;
        let out = parse_runner(false, trace_stdout, trace_stderr);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        assert_eq!(out.verdict.exit_code(Mode::Exhaustive), 12);
        assert!(out.log.is_empty());
        assert!(
            out.trace_text
                .as_deref()
                .is_some_and(|t| t.contains("State 1: <Initial predicate>"))
        );
        assert_eq!(
            out.trace.as_ref().and_then(Value::as_array).map(Vec::len),
            Some(1)
        );

        let live_stdout = r#"{"init":1,"init_generated":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"distinct_per_s":400.0,"generated_per_s":500.0,"status":"liveness_violated","kind":"temporal","property":"ReachesN","lasso":{"stem":1,"cycle":1}}"#;
        let live = parse_runner(false, live_stdout, "");
        assert_eq!(live.verdict.exit_code(Mode::Exhaustive), 13);
        assert!(matches!(
            live.verdict,
            Verdict::LivenessViolated {
                ref property,
                lasso: Some(Lasso { stem: 1, cycle: 1 }),
                stats: Some(_),
            } if property == "ReachesN"
        ));

        // a decoded lasso: TLC's text on stderr and the states in the summary's counterexample
        let lasso_stderr = concat!(
            "Error: Temporal property StaysLow was violated.\n\n",
            "Error: The following behavior constitutes a counter-example:\n\n",
            "State 1: <Initial predicate>\nx = 0\n\n",
            "Back to state 1: <Reset>\n\n",
        );
        let lasso_stdout = r#"{"init":1,"init_generated":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"status":"liveness_violated","kind":"temporal","property":"StaysLow","lasso":{"stem":0,"cycle":1},"counterexample":{"stem":[],"cycle":[{"state":1,"action":"Initial predicate","vars":{"x":0},"tla":{"x":"0"}}],"back_to":{"state":1,"action":"Reset","slot":1}}}"#;
        let lasso = parse_runner(false, lasso_stdout, lasso_stderr);
        assert!(lasso.log.is_empty(), "{:?}", lasso.log);
        let text = lasso.trace_text.expect("the lasso's text");
        assert!(text.starts_with("Error: Temporal property StaysLow was violated."));
        assert!(text.ends_with("Back to state 1: <Reset>"));
        let ce = lasso.lasso_trace.expect("the lasso's states");
        assert_eq!(ce["cycle"][0]["vars"]["x"], 0);
        assert_eq!(ce["back_to"]["action"], "Reset");
        assert!(lasso.trace.is_none());

        let sim_stderr = "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n\nError: \n   0: checker error: invariant violated: NotSolved\n";
        let sim_stdout = r#"{"mode":"simulate","seconds":0.5,"init":1,"simulation":{"init_generated":1,"temporal_checks":0,"seed":5,"traces":1000,"depth":20,"traces_completed":239,"states_generated":28765,"max_depth_reached":20,"mean_depth":20.0,"states_per_s":1.0,"failing_trace":239},"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1,"action":"Initial predicate","vars":{"big":0}}],"runner_stop":{"kind":"checker_stop","cause":{"kind":"invariant","invariant_kind":"violated","name":"NotSolved"},"other_errors":0,"level_overflow":false}}"#;
        let sim = parse_runner(false, sim_stdout, sim_stderr);
        assert!(
            matches!(sim.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        let run = sim.simulation.expect("the simulation's counts");
        assert_eq!(
            (run.traces_completed, run.failing_trace, run.seconds),
            (239, Some(239), 0.5)
        );
        assert_eq!(
            sim.trace.as_ref().and_then(Value::as_array).map(Vec::len),
            Some(1)
        );
        let passed = parse_runner(
            true,
            r#"{"seconds":0.1,"init":1,"simulation":{"init_generated":1,"temporal_checks":0,"traces_completed":3,"states_generated":9,"max_depth_reached":2,"mean_depth":1.5,"failing_trace":null}}"#,
            "",
        );
        assert!(matches!(passed.verdict, Verdict::Simulated));
        assert_eq!(passed.verdict.exit_code(Mode::Exhaustive), 0);
        assert_eq!(passed.simulation.map(|s| s.failing_trace), Some(None));
        let act_stdout = r#"{"init":1,"init_generated":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"distinct_per_s":400.0,"generated_per_s":500.0,"status":"property_violated","kind":"action","property":"OnlyInc"}"#;
        let act = parse_runner(false, act_stdout, "");
        assert_eq!(act.verdict.exit_code(Mode::Exhaustive), 13);
        assert!(matches!(
            act.verdict,
            Verdict::PropertyViolated {
                ref kind,
                ref property,
                stats: Some(_),
            } if kind == "action" && property == "OnlyInc"
        ));
    }

    #[test]
    fn malformed_runner_wire_fields_stop_cleanly() {
        let is_runner_stop = |v: &Verdict| {
            matches!(
                v,
                Verdict::Stopped(Stop {
                    kind: StopKind::Runner,
                    ..
                })
            )
        };
        let eval_stop = serde_json::json!({
            "kind": "checker_stop",
            "cause": {"kind": "encoding_overflow"},
            "other_errors": 0,
            "level_overflow": false,
        });

        // valid explicit evaluation error and assert payloads parse cleanly
        let ok_eval = serde_json::json!({
            "violation": {"kind": "evaluation error", "name": "Step", "raised": "module", "stage": "next"},
            "runner_stop": eval_stop,
        });
        let parsed = parse_runner(false, &ok_eval.to_string(), "");
        assert!(matches!(
            parsed.verdict,
            Verdict::Error(EvalError::Next {
                raised: Raised::Module,
                stage: CheckStage::Next,
                keep_call_stack: KeepCallStack::Kept,
                ..
            })
        ));
        let ok_unknown = serde_json::json!({
            "violation": {"kind": "evaluation error", "name": "Step", "raised": "unknown", "stage": "constraint"},
            "keep_call_stack": "cleared",
            "runner_stop": eval_stop,
        });
        let parsed = parse_runner(false, &ok_unknown.to_string(), "");
        assert!(matches!(
            parsed.verdict,
            Verdict::Error(EvalError::Next {
                raised: Raised::Unknown,
                stage: CheckStage::Constraint,
                keep_call_stack: KeepCallStack::Cleared,
                ..
            })
        ));

        // missing or malformed `raised`, `stage`, `keep_call_stack`, `trace_rebuild`, or `kind`
        // must fail closed with StopKind::Runner instead of guessing an exit code
        for (label, payload) in [
            (
                "missing raised on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "stage": "next"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "unknown raised on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "bogus", "stage": "next"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "non-string raised on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": 75, "stage": "next"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "contradictory assert raised on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "assert", "stage": "next"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "contradictory module raised on assert",
                serde_json::json!({
                    "violation": {"kind": "assert", "name": "Step", "raised": "module", "stage": "next"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "missing stage on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "error"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "unknown stage on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "error", "stage": "bogus"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "non-string stage on assert",
                serde_json::json!({
                    "violation": {"kind": "assert", "name": "Step", "stage": 0},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "unknown keep_call_stack on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "error", "stage": "next"},
                    "keep_call_stack": "kept",
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "non-string keep_call_stack on eval",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "error", "stage": "next"},
                    "keep_call_stack": false,
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "unknown keep_call_stack on invariant",
                serde_json::json!({
                    "keep_call_stack": "bogus",
                    "runner_stop": {
                        "kind": "checker_stop",
                        "cause": {"kind": "invariant", "invariant_kind": "eval_error", "name": "Inv", "raised_on": "kept"},
                        "other_errors": 0,
                        "level_overflow": false,
                    },
                }),
            ),
            (
                "unknown trace_rebuild",
                serde_json::json!({
                    "violation": {"kind": "evaluation error", "name": "Step", "raised": "error", "stage": "next"},
                    "trace_rebuild": "bogus",
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "unknown violation kind",
                serde_json::json!({
                    "violation": {"kind": "bogus", "name": "Step"},
                    "runner_stop": eval_stop,
                }),
            ),
            (
                "property_error missing raised",
                serde_json::json!({
                    "status": "property_error",
                    "kind": "action",
                    "property": "P",
                }),
            ),
            (
                "property_error unknown raised",
                serde_json::json!({
                    "status": "property_error",
                    "kind": "action",
                    "property": "P",
                    "raised": "bogus",
                }),
            ),
            (
                "property_error unknown keep_call_stack",
                serde_json::json!({
                    "status": "property_error",
                    "kind": "action",
                    "property": "P",
                    "raised": "error",
                    "keep_call_stack": "bogus",
                }),
            ),
            (
                "init_atom_error unknown raised",
                serde_json::json!({
                    "status": "init_atom_error",
                    "atom": "A",
                    "raised": "bogus",
                }),
            ),
            (
                "continue malformed next violation",
                serde_json::json!({
                    "status": "violations",
                    "init": 1, "init_generated": 1,
                    "distinct": 1,
                    "generated_all": 1,
                    "depth": 1,
                    "widest_level": 1,
                    "seconds": 0.01,
                    "violations": [{
                        "kind": "encoding_overflow",
                        "states": 1,
                        "depth": 1,
                        "violation": {"kind": "evaluation error", "name": "Step", "stage": "next"}
                    }]
                }),
            ),
        ] {
            let out = parse_runner(false, &payload.to_string(), "");
            assert!(
                is_runner_stop(&out.verdict),
                "{label}: expected StopKind::Runner, got {:?}",
                out.verdict
            );
        }
    }
}
