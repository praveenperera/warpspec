//! How a check ended, parsed once from the generator's and the runner's output into types
//! that the report and the exit code read

use std::path::PathBuf;

use serde::{Deserialize, Serialize};
use serde_json::Value;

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
    /// How far a `--dfid` search went; `None` for the breadth-first search, which always
    /// runs out of states
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dfid: Option<DepthBound>,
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
    pub init: u64,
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
        stats: Option<Stats>,
    },
    /// A temporal/liveness `PROPERTY` was violated
    LivenessViolated {
        property: String,
        lasso: Option<Lasso>,
        stats: Option<Stats>,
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
        stats: Option<Stats>,
    },
    /// `--continue` searched every reachable state and found these failures, then checked
    /// the POSTCONDITIONs and `_POSSIBLE` predicates as `after` says
    Violations {
        found: Violations,
        stats: Stats,
        after: AfterContinue,
    },
    /// TLC would stop with an error here too
    Error(EvalError),
    /// The check could not run to an answer
    Stopped(Stop),
    /// `--build-only`: the runner is compiled and cached, and no search ran
    Built,
    /// Ctrl-C, SIGTERM or the checkpoint testing hook paused the search at a level boundary,
    /// whose checkpoint `--recover` resumes; the stats count the search so far
    Paused { stats: Stats, checkpoint: String },
}

/// Where the check that stopped a successor ran (`Next`, `CONSTRAINT`, or `ACTION_CONSTRAINT`)
pub use tla_gpu_host::generated::Stage as CheckStage;

#[derive(Clone, Debug)]
pub enum EvalError {
    /// An ASSUME is false, or cannot be evaluated where TLC requires it
    Assumption(String),
    /// Evaluating the named invariant raised an error, such as a failed Assert
    Invariant(String),
    /// Evaluating the named invariant raised an error on an initial state, which TLC raises
    /// while it still computes the initial states (TLC's exit 75), as the one-state trace
    /// to it shows
    InitInvariant(String),
    /// A value fell outside the state encoding, or, where no CPU trace tells them apart, an
    /// action's evaluation failed
    EncodingOverflow(OverflowSite),
    /// Computing a successor raised an error TLC raises too, with the action the
    /// counterexample trace names and the check stage where it ran
    Next {
        action: Option<String>,
        raised: Raised,
        stage: CheckStage,
    },
    /// Evaluating a PROPERTY's `[][A]_v` conjunct on a step raised an error
    ActionProperty { property: String, raised: Raised },
    /// Evaluating the cfg's VIEW on an initial state failed (TLC's exit 75)
    InitView,
    /// Computing the initial states raised an error TLC raises there too, such as
    /// `Tail(<<>>)` or a false Assert in Init, before any initial state (TLC's exit 75)
    Init(String),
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
}

/// Which of the `_POSSIBLE` predicates' evaluations TLC made before it raised an error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PossibleBefore {
    /// None that can be replayed: it raised the error before any state (an ASSUME, a
    /// numeral), on a predicate itself, or the error is warpspec's encoding limit on an
    /// invariant, which TLC does not have
    Nothing,
    /// Those on the initial states it computed before the error, which it raised computing
    /// them or checking one, in an order warpspec does not know
    InitialStates,
    /// Those on every initial state and on each successor its search met before the state or
    /// step the error was raised on
    Search,
}

impl EvalError {
    /// Which `_POSSIBLE` evaluations TLC made before it raised this error
    pub fn possible_before(&self) -> PossibleBefore {
        match self {
            Self::Next { .. }
            | Self::ActionProperty { .. }
            | Self::Invariant(_)
            | Self::EncodingOverflow(OverflowSite::Next { .. }) => PossibleBefore::Search,
            Self::Int { at, .. } => match at {
                OverflowAt::Next { .. } | OverflowAt::Invariant { initial: false, .. } => {
                    PossibleBefore::Search
                }
                OverflowAt::Init | OverflowAt::Invariant { initial: true, .. } => {
                    PossibleBefore::InitialStates
                }
            },
            Self::InitInvariant(_) | Self::InitView | Self::Init(_) => {
                PossibleBefore::InitialStates
            }
            Self::Assumption(_)
            | Self::EncodingOverflow(OverflowSite::Invariant(_))
            | Self::InitPossible { .. }
            | Self::NumberTooBig { .. } => PossibleBefore::Nothing,
        }
    }
}

/// One of TLC's errors in its 32-bit integer arithmetic, each with TLC's message
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntError {
    /// A result outside TLC's integers, `Overflow when computing <computing>`
    /// (`EC.TLC_MODULE_OVERFLOW`)
    Overflow { computing: String },
    /// `0^0 is undefined.` (`EC.TLC_MODULE_NULL_POWER_NULL`)
    ZeroPowZero,
    /// A negative exponent (`EC.TLC_MODULE_ARGUMENT_ERROR`)
    NegativeExponent(String),
}

impl IntError {
    const OVERFLOW: &str = "Overflow when computing ";
    const ZERO_POW: &str = "0^0 is undefined.";
    const NEG_EXPONENT: &str =
        "The second argument of ^ should be a natural number, but instead it is:";

    /// The error TLC's message `m` reports, as the generator words it (gen/src/stage.rs's
    /// `is_int_error`), if it is one
    pub fn parse(m: &str) -> Option<Self> {
        if let Some(computing) = m.strip_prefix(Self::OVERFLOW) {
            let computing = computing.lines().next().unwrap_or_default().trim();
            return Some(Self::Overflow {
                computing: computing.to_string(),
            });
        }
        if m.trim() == Self::ZERO_POW {
            return Some(Self::ZeroPowZero);
        }
        m.strip_prefix(Self::NEG_EXPONENT)
            .map(|e| Self::NegativeExponent(e.trim().to_string()))
    }

    /// TLC's message
    pub fn message(&self) -> String {
        match self {
            Self::Overflow { computing } => format!("{}{computing}", Self::OVERFLOW),
            Self::ZeroPowZero => Self::ZERO_POW.to_string(),
            Self::NegativeExponent(e) => format!("{}\n{e}", Self::NEG_EXPONENT),
        }
    }

    /// TLC's code for it under `-tool`
    pub fn code(&self) -> u16 {
        match self {
            Self::Overflow { .. } => 2178,
            Self::ZeroPowZero => 2180,
            Self::NegativeExponent(_) => 2169,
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
    /// states (exit 75), and on any other it reports the invariant (exit 76)
    Invariant { name: String, initial: bool },
}

/// Which error an evaluation raised, which TLC gives exit codes apart
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Raised {
    /// An Assert whose first argument is FALSE
    Assert,
    /// Any other error TLC raises, such as a function applied outside its domain
    Error,
}

impl Raised {
    /// The runner's name for it
    fn parse(name: &str) -> Option<Self> {
        match name {
            "assert" => Some(Self::Assert),
            "error" => Some(Self::Error),
            _ => None,
        }
    }
}

/// Why TLC fails (or may fail) rebuilding the counterexample trace's last step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceRebuild {
    /// A later successor in the stop's action raises an error TLC raises too
    Raised(Raised),
    /// An action reached rebuilding the trace's last step passes TLC's `StateVec` cap
    TooManyNextStates,
    /// Whether TLC can rebuild the trace's last step cleanly is not known
    Unknown,
    /// Whether TLC recovers an earlier state of the trace by its fingerprint is not known
    RecoverUnknown,
}

impl TraceRebuild {
    /// Whether warpspec cannot tell what TLC meets, so the check stops with no verdict
    pub fn unknown(self) -> bool {
        matches!(self, Self::Unknown | Self::RecoverUnknown)
    }
}

impl TraceRebuild {
    /// Parses the runner's `trace_rebuild` JSON string
    fn parse(name: &str) -> Option<Self> {
        match name {
            "too_many_next_states" => Some(Self::TooManyNextStates),
            "unknown" => Some(Self::Unknown),
            "recover_unknown" => Some(Self::RecoverUnknown),
            other => Raised::parse(other).map(Self::Raised),
        }
    }
}

/// Where an encoding overflow happened
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverflowSite {
    /// Evaluating the named invariant (TLC's exit 76)
    Invariant(String),
    /// Computing a successor (TLC's exit 75), with the action that overflowed and the
    /// overflow site its failed check left when the counterexample trace names them: 0 for
    /// an error TLC raises too, else an entry of the generator's site table, from 1
    Next {
        action: Option<String>,
        site: Option<u64>,
    },
}

/// One kind of failure a `--continue` search counts and traces apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The named invariant is false
    Invariant(String),
    /// Evaluating the named invariant raised an error
    Evaluation(String),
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
    Deadlock,
    /// A branch of Init raised TLC's error after the initial states before it, worded as
    /// [`EvalError::Init`]
    Init(String),
}

impl Failure {
    /// The verdict a search that stops at the first failure gives for this one
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Invariant(n) => Verdict::Violated {
                property: n.clone(),
            },
            Self::Evaluation(n) => Verdict::Error(EvalError::Invariant(n.clone())),
            Self::EncodingOverflow(n) => Verdict::Error(EvalError::EncodingOverflow(match n {
                Some(n) => OverflowSite::Invariant(n.clone()),
                None => OverflowSite::Next {
                    action: None,
                    site: None,
                },
            })),
            Self::Next {
                action,
                raised,
                stage,
            } => Verdict::Error(EvalError::Next {
                action: action.clone(),
                raised: *raised,
                stage: *stage,
            }),
            Self::Deadlock => Verdict::Deadlock,
            Self::Init(m) => Verdict::Error(EvalError::Init(m.clone())),
        }
    }

    /// Whether the state the trace ends at fails an invariant, rather than its successor or
    /// its lack of one failing
    pub fn on_a_state(&self) -> bool {
        matches!(
            self,
            Self::Invariant(_) | Self::Evaluation(_) | Self::EncodingOverflow(Some(_))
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
            Self::Evaluation(_) => "evaluation",
            Self::EncodingOverflow(_) => "encoding_overflow",
            Self::Next {
                raised: Raised::Assert,
                ..
            } => "assert",
            Self::Next {
                raised: Raised::Error,
                ..
            } => "next_evaluation",
            Self::Deadlock => "deadlock",
            Self::Init(_) => "init_evaluation",
        }
    }

    /// The invariant it names, if any
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Invariant(n) | Self::Evaluation(n) => Some(n),
            Self::EncodingOverflow(n) => n.as_deref(),
            Self::Next { action, .. } => action.as_deref(),
            Self::Deadlock | Self::Init(_) => None,
        }
    }

    /// Which failure outranks which for the exit code, as one level's errors rank when the
    /// search stops at the first: lower first
    fn rank(&self) -> u8 {
        match self {
            Self::Invariant(_) => 0,
            Self::Evaluation(_) => 1,
            Self::EncodingOverflow(_) | Self::Next { .. } | Self::Init(_) => 2,
            Self::Deadlock => 3,
        }
    }
}

/// A failure a `--continue` search found, how often, and a trace to its first state
#[derive(Clone, Debug)]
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
    /// Why the trace search found no trace
    pub trace_error: Option<String>,
    /// Where the search first met one: the level it expanded and the place in that level of
    /// the state it expanded
    pub first: Option<(u64, u64)>,
}

impl Found {
    /// Whether the search met this failure before `other`: by the level it expanded, then by
    /// the state it expanded in it; a runner that gives no place leaves a level's failures equal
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
/// first and the rest in the runner's order (an invariant's in the cfg's)
#[derive(Clone, Debug)]
pub struct Violations(Vec<Found>);

impl Violations {
    /// `None` when `found` is empty
    pub fn new(mut found: Vec<Found>) -> Option<Self> {
        found.sort_by_key(|f| f.failure.rank());
        (!found.is_empty()).then_some(Self(found))
    }

    /// The failure that sets the exit code
    pub fn primary(&self) -> &Found {
        &self.0[0]
    }

    /// The failure TLC's `-continue` stops at: it searches past a state that fails an
    /// invariant, but stops at the first deadlock or error. TLC checks a state's invariants as
    /// it generates the state, expanding the state before, and finds a deadlock or an error
    /// computing a successor as it expands the trace's last state, so the earliest level
    /// expanded decides, then the state the search expanded first in it; from one state, a
    /// deadlock before an invariant's error before a successor's
    pub fn tlc_stop(&self) -> Option<&Found> {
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

    /// The failures TLC's `-continue` reports: the false invariants found up to the level
    /// it stops at, and what it stops at
    pub fn tlc_reported(&self) -> Vec<&Found> {
        let stop = self.tlc_stop();
        self.0
            .iter()
            .filter(|f| match (stop, &f.failure) {
                (None, _) => true,
                (Some(s), Failure::Invariant(_)) => f.met_before(s).is_le(),
                (Some(s), _) => std::ptr::eq(*f, s),
            })
            .collect()
    }

    pub fn all(&self) -> &[Found] {
        &self.0
    }

    pub fn all_mut(&mut self) -> &mut [Found] {
        &mut self.0
    }
}

/// Why a check stopped without a verdict
#[derive(Clone, Debug)]
pub struct Stop {
    pub kind: StopKind,
    pub message: String,
    pub hint: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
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
    /// The runner failed in a way the CLI does not recognise
    Runner,
}

impl StopKind {
    /// The exit code of a check that stopped for this reason: TLC's for a spec or cfg TLC
    /// rejects too, and 1 for the rest, which TLC has no code for
    pub fn exit_code(self) -> u8 {
        match self {
            Self::Spec => 150,
            Self::Config => 151,
            Self::Usage
            | Self::Generation
            | Self::Build
            | Self::GpuUnavailable
            | Self::Capacity
            | Self::Runner => 1,
        }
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
    /// TLC's exit code for this result (`EC.ExitStatus`), and 1 when the check stopped for a
    /// reason TLC has no code for
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Passed(_) | Self::Simulated | Self::Built => 0,
            Self::Error(EvalError::Assumption(_)) => 10,
            Self::PostconditionFailed { constant: true, .. } => 255,
            Self::PostconditionFailed { .. } => 10,
            Self::Deadlock => 11,
            Self::Violated { .. } => 12,
            // TLC files a violated initial-state or action property with liveness
            Self::PropertyViolated { .. } | Self::LivenessViolated { .. } => 13,
            // TLC's "Evaluating invariant X failed"
            Self::Error(
                EvalError::Invariant(_) | EvalError::EncodingOverflow(OverflowSite::Invariant(_)),
            ) => 76,
            // TLC's exit for a failed Assert, in Next or a [][A]_v conjunct
            Self::Error(
                EvalError::Next {
                    raised: Raised::Assert,
                    ..
                }
                | EvalError::ActionProperty {
                    raised: Raised::Assert,
                    ..
                },
            ) => 14,
            // TLC's exit for an error raised while computing an initial state, a successor or
            // its fingerprint
            Self::Error(
                EvalError::EncodingOverflow(OverflowSite::Next { .. })
                | EvalError::Next {
                    raised: Raised::Error,
                    ..
                }
                | EvalError::Init(_)
                | EvalError::InitPossible { .. }
                | EvalError::InitInvariant(_)
                | EvalError::InitView,
            ) => 75,
            Self::Error(EvalError::Int { at, .. }) => match at {
                OverflowAt::Init | OverflowAt::Invariant { initial: true, .. } => 75,
                OverflowAt::Invariant { initial: false, .. } => 76,
                // TLC raises it as a general error while it computes a successor
                OverflowAt::Next { .. } => 255,
            },
            Self::Error(EvalError::NumberTooBig { .. }) => 255,
            // TLC's generic error exit, for any other error evaluating a [][A]_v conjunct
            Self::Error(EvalError::ActionProperty {
                raised: Raised::Error,
                ..
            }) => 255,
            Self::Stopped(s) => s.kind.exit_code(),
            Self::Violations { found, .. } => found.primary().failure.verdict().exit_code(),
            Self::Paused { .. } => 3,
        }
    }

    /// TLC's exit code under `-continue`, which searches past a violated invariant and exits
    /// 0 when nothing else failed, a POSTCONDITION after the search included; any other
    /// failure stops TLC's search with its own code
    pub fn continued_exit_code(&self) -> u8 {
        match self {
            // a search TLC stopped exits as that failure, and one that ran to its end as the
            // POSTCONDITIONs checked after it
            Self::Violations { found, after, .. } => match (found.tlc_stop(), after) {
                (Some(f), _) => f.failure.verdict().exit_code(),
                (None, AfterContinue::Held) => 0,
                (None, AfterContinue::Failed) => 10,
                (None, AfterContinue::Constant) => 255,
                (None, AfterContinue::Refused) => StopKind::Generation.exit_code(),
            },
            v => v.exit_code(),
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
            Self::Stopped(_) => "stopped",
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
            *stats = Some(s.clone());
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
            | Self::PostconditionFailed { stats, .. } => stats.as_ref(),
            _ => None,
        }
    }
}

impl From<Stop> for Verdict {
    fn from(s: Stop) -> Self {
        Self::Stopped(s)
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

/// The generator's exit code for a spec SANY rejects, TLC's
pub const GEN_SPEC_REJECTED: i32 = 150;
/// The generator's exit code for a cfg TLC rejects, TLC's
pub const GEN_CONFIG_REJECTED: i32 = 151;
/// The generator's exit code for a numeral outside TLC's integers under `--tlc-ints`, TLC's
pub const GEN_TOO_BIG: i32 = 255;
/// How the generator words that rejection (`Rejected::TooBig` in gen/src/main.rs)
const TOO_BIG: &str = "TLC can't handle a number this big";
/// The generator's exit code for an Init whose evaluation raises an error, TLC's
pub const GEN_INIT_ERROR: i32 = 75;

/// The verdict of a failed generator run that exited with `status`
pub fn parse_generator_failure(stderr: &str, status: Option<i32>) -> Verdict {
    let report = EyreReport::parse(stderr);
    let msg = report.message();
    match status {
        Some(GEN_SPEC_REJECTED) => return Stop::new(StopKind::Spec, msg).into(),
        Some(GEN_CONFIG_REJECTED) => return Stop::new(StopKind::Config, msg).into(),
        Some(GEN_TOO_BIG) => {
            if let Some(rest) = msg.strip_prefix(TOO_BIG) {
                let (in_cfg, numeral) = match rest.strip_prefix(" in the cfg: ") {
                    Some(n) => (true, n),
                    None => (false, rest.trim_start_matches(": ")),
                };
                return Verdict::Error(EvalError::NumberTooBig {
                    numeral: numeral.trim().to_string(),
                    in_cfg,
                });
            }
        }
        Some(GEN_INIT_ERROR) => return Verdict::Error(EvalError::Init(msg)),
        _ => {}
    }
    // check_assumes in gen/src/main.rs: TLC's `Assumption <where> is false`, or
    // `ASSUME at <where>: why` when TLC requires every ASSUME to evaluate
    if msg.starts_with("Assumption ") || msg.starts_with("ASSUME ") {
        return Verdict::Error(EvalError::Assumption(msg));
    }

    let hint = if msg.contains("not found") && msg.contains("module") {
        Some("pass the directory holding it with --lib, such as CommunityModules/modules")
    } else if msg.contains("liveness") || msg.contains("fairness") || msg.contains("PROPERTY") {
        Some("rerun with --skip-liveness to check safety only")
    } else {
        None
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
}

/// TLC's totals where a failure stopped a breadth-first search, as the runner gives them
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StopTotals {
    /// One-worker TLC's, counted where it stops
    Exact(StoppedBfs),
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
                .and_then(StoppedBfs::of)
                .map(Self::Exact),
        }
    }

    /// The totals, when warpspec knows them
    pub fn exact(&self) -> Option<StoppedBfs> {
        match self {
            Self::Exact(at) => Some(*at),
            Self::Unknown(_) => None,
        }
    }
}

/// A breadth-first search's counts where a failure stopped it, as one-worker TLC reports
/// them after the failure
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoppedBfs {
    /// The level being expanded
    pub depth: u64,
    pub generated: u64,
    pub distinct: u64,
    /// States left to expand
    pub queue: u64,
    /// Distinct initial states, once level 1 started
    pub init: Option<u64>,
}

impl StoppedBfs {
    /// The runner's `stopped_bfs` object
    fn of(v: &Value) -> Option<Self> {
        let u = |k: &str| v.get(k).and_then(Value::as_u64);
        Some(Self {
            depth: u("depth")?,
            generated: u("generated")?,
            distinct: u("distinct")?,
            queue: u("queue")?,
            init: u("init"),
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

/// Parses the host driver's output: one JSON object on stdout on success or property violation,
/// an optional trace JSON on stdout plus TLC trace text on stderr on invariant/deadlock failure,
/// and a color-eyre report whose message is `checker error: <errors>`
pub fn parse_runner(success: bool, stdout: &str, stderr: &str) -> RunnerOutcome {
    let raw = stdout
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('{'))
        .and_then(|l| serde_json::from_str::<Value>(l).ok());
    let simulation = raw.as_ref().and_then(simulation_of);
    let prints = runner_prints(stdout);

    if success {
        let log = strip_ansi(stderr).lines().map(str::to_string).collect();
        let verdict = match (&simulation, raw.as_ref().and_then(stats_of)) {
            (Some(_), _) => Verdict::Simulated,
            (None, Some(stats)) => Verdict::Passed(stats),
            (None, None) => Stop::new(
                StopKind::Runner,
                format!("the runner printed no summary: {}", stdout.trim()),
            )
            .into(),
        };
        return RunnerOutcome {
            verdict,
            raw,
            trace: None,
            lasso_trace: None,
            trace_text: None,
            log,
            simulation,
            stopped_dfid: None,
            stopped_bfs: None,
            prints,
            trace_rebuild: None,
        };
    }

    // liveness and action/initial PROPERTY violations, and a --continue search that found
    // failures, print a structured JSON summary with a non-"ok" status and exit 1 without an
    // eyre report
    if let Some(ref v) = raw
        && let Some(status) = v.get("status").and_then(Value::as_str)
        && status != "ok"
    {
        let lines: Vec<String> = strip_ansi(stderr).lines().map(str::to_string).collect();
        if status == "violations" {
            // the runner prints each failure's trace, or why it has none, after the search;
            // the summary holds them all, so the log keeps only what came before
            let end = lines
                .iter()
                .position(|l| {
                    l.starts_with("Error: ") || l.starts_with("no counterexample trace for ")
                })
                .unwrap_or(lines.len());
            return continued(v, raw.clone(), lines[..end].to_vec(), stats_of(v), prints);
        }
        let (log, trace_text) = split_trace_text(lines);
        let prop = v
            .get("property")
            .and_then(Value::as_str)
            .unwrap_or("PROPERTY")
            .to_string();
        let stats = stats_of(v);
        let verdict = match status {
            "liveness_violated" => {
                let lasso = v.get("lasso").and_then(|l| {
                    Some(Lasso {
                        stem: l.get("stem")?.as_u64()?,
                        cycle: l.get("cycle")?.as_u64()?,
                    })
                });
                Verdict::LivenessViolated {
                    property: prop,
                    lasso,
                    stats,
                }
            }
            "paused" => match (stats, v["checkpoint"]["dir"].as_str()) {
                (Some(stats), Some(dir)) => Verdict::Paused {
                    stats,
                    checkpoint: dir.to_string(),
                },
                _ => Stop::new(
                    StopKind::Runner,
                    "the runner paused without naming its checkpoint",
                )
                .into(),
            },
            "property_violated" => Verdict::PropertyViolated {
                kind: v
                    .get("kind")
                    .and_then(Value::as_str)
                    .unwrap_or("property")
                    .to_string(),
                property: prop,
                stats,
            },
            // evaluating a [][A]_v conjunct raised an error, which TLC stops on with the
            // behavior up to the step
            "property_error" => Verdict::Error(EvalError::ActionProperty {
                property: prop,
                raised: match v.get("raised").and_then(Value::as_str) {
                    Some("assert") => Raised::Assert,
                    _ => Raised::Error,
                },
            }),
            other => Stop::new(StopKind::Runner, format!("runner status: {other}")).into(),
        };
        let lasso_trace = v.get("counterexample").cloned();
        // a [][A]_v property's trace is a safety trace through the step that violates it
        let trace = v.get("trace").cloned();
        // a search that placed the step among the level's successors gives TLC's totals at
        // it; an error verdict carries no totals otherwise, so TLC's closing ones come from
        // the search's, its depth the level of the step that failed, where the behavior ends
        let steps = trace.as_ref().and_then(Value::as_array).map_or(0, Vec::len) as u64;
        let stopped_bfs = match (&verdict, stats_of(v)) {
            _ if v.get("stopped_bfs").is_some() || v.get("stopped_bfs_unknown").is_some() => {
                StopTotals::of(v)
            }
            (Verdict::Error(_), Some(s)) => Some(StopTotals::Exact(StoppedBfs {
                depth: s.depth.max(steps),
                generated: s.generated,
                distinct: s.distinct,
                queue: 0,
                init: Some(s.search.init),
            })),
            _ => None,
        };
        return RunnerOutcome {
            verdict,
            raw,
            trace,
            lasso_trace,
            trace_text,
            log,
            simulation,
            stopped_dfid: None,
            stopped_bfs,
            prints,
            trace_rebuild: None,
        };
    }

    let report = EyreReport::parse(stderr);
    let msg = report.message();
    let verdict = match msg.split_once("checker error: ") {
        Some((_, errs)) => match checker_errors(errs) {
            // the trace of an overflow in Next names the action that overflowed and the site
            // of its failed check, or the error TLC raises too that it raised instead
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: None,
                site: None,
            })) => Verdict::Error(next_failure(raw.as_ref())),
            v => v,
        },
        // the GPU driver's own checks on its frontier buffers, outside the kernels' error bits
        None if msg.starts_with("frontier overflow")
            || msg.starts_with("candidate overflow")
            || msg.starts_with("frontier smaller than Init")
            || msg.starts_with("frontier or candidate buffer smaller than Init") =>
        {
            Stop::new(StopKind::Capacity, msg)
                .with_hint(FRONTIER_HINT)
                .into()
        }
        // the flags ask for what the model cannot give, which only the runner can tell
        None if msg.contains("--checkpoint and --recover need --skip-liveness") => {
            Stop::new(StopKind::Usage, msg)
                .with_hint("rerun with --skip-liveness to checkpoint the safety check")
                .into()
        }
        // a replay of a behavior past the run's last
        None if msg.starts_with("--replay ") => Stop::new(StopKind::Usage, msg).into(),
        None if msg.contains("--skip-liveness") => Stop::new(StopKind::Runner, msg)
            .with_hint("rerun with --skip-liveness to check safety only")
            .into(),
        None => Stop::new(StopKind::Runner, msg).into(),
    };
    let (log, trace_text) = split_trace_text(report.before);
    // a level can fail more than one way, so the error the runner reports can come with a
    // trace that leads to another failure
    let (trace, trace_text) = match &verdict {
        Verdict::Error(e) if !traces_error(raw.as_ref(), e) => (None, None),
        _ => (
            raw.as_ref().and_then(|v| v.get("trace").cloned()),
            trace_text,
        ),
    };
    let stopped_dfid = raw.as_ref().and_then(stats_of).filter(|s| s.dfid.is_some());
    let stopped_bfs = raw.as_ref().and_then(StopTotals::of);
    let trace_rebuild = raw
        .as_ref()
        .and_then(|v| v["trace_rebuild"].as_str())
        .and_then(TraceRebuild::parse);
    RunnerOutcome {
        verdict,
        raw,
        trace,
        lasso_trace: None,
        trace_text,
        log,
        simulation,
        stopped_dfid,
        stopped_bfs,
        prints,
        trace_rebuild,
    }
}

/// The error computing a successor that the trace the runner printed with `raw` names: its
/// action, and an Assert or another error TLC raises apart from an encoding overflow, which
/// names the site of its failed check
pub(crate) fn next_failure(raw: Option<&Value>) -> EvalError {
    let violation = raw.map(|v| &v["violation"]);
    let kind = violation.and_then(|v| v["kind"].as_str());
    let action = || {
        violation
            .and_then(|v| v["name"].as_str())
            .map(str::to_string)
    };
    let stage = || {
        violation
            .and_then(|v| v["stage"].as_str())
            .and_then(CheckStage::parse)
            .unwrap_or(CheckStage::Next)
    };
    match kind {
        Some("assert") => EvalError::Next {
            action: action(),
            raised: Raised::Assert,
            stage: stage(),
        },
        Some("evaluation error") => EvalError::Next {
            action: action(),
            raised: Raised::Error,
            stage: stage(),
        },
        Some("encoding overflow") => EvalError::EncodingOverflow(OverflowSite::Next {
            action: action(),
            site: violation.and_then(|v| v["site"].as_u64()),
        }),
        _ => EvalError::EncodingOverflow(OverflowSite::Next {
            action: None,
            site: None,
        }),
    }
}

/// Whether the trace the runner printed with `raw` leads to the evaluation error `e`
fn traces_error(raw: Option<&Value>, e: &EvalError) -> bool {
    let violation = raw.and_then(|v| v.get("violation"));
    let field = |k: &str| violation.and_then(|v| v.get(k)).and_then(Value::as_str);
    match e {
        EvalError::Invariant(n) | EvalError::InitInvariant(n) => {
            field("kind") == Some("invariant evaluation error") && field("name") == Some(n.as_str())
        }
        EvalError::EncodingOverflow(OverflowSite::Invariant(n)) => {
            field("kind") == Some("invariant encoding overflow")
                && field("name") == Some(n.as_str())
        }
        EvalError::EncodingOverflow(OverflowSite::Next { .. }) => {
            field("kind") == Some("encoding overflow")
        }
        EvalError::Next { raised, .. } => {
            field("kind")
                == Some(match raised {
                    Raised::Assert => "assert",
                    Raised::Error => "evaluation error",
                })
        }
        EvalError::ActionProperty { property, .. } => {
            field("kind") == Some("action property error") && field("name") == Some(property)
        }
        EvalError::Assumption(_)
        | EvalError::Init(_)
        | EvalError::InitPossible { .. }
        | EvalError::InitView
        | EvalError::Int { .. }
        | EvalError::NumberTooBig { .. } => false,
    }
}

/// The outcome of a `--continue` run whose summary `v` lists the failures it found
fn continued(
    v: &Value,
    raw: Option<Value>,
    log: Vec<String>,
    stats: Option<Stats>,
    prints: Vec<String>,
) -> RunnerOutcome {
    let bad = |m: String, prints: Vec<String>| RunnerOutcome {
        verdict: Stop::new(StopKind::Runner, m).into(),
        raw: raw.clone(),
        trace: None,
        lasso_trace: None,
        trace_text: None,
        log: log.clone(),
        simulation: None,
        stopped_dfid: None,
        stopped_bfs: None,
        prints,
        trace_rebuild: None,
    };
    let Some(stats) = stats else {
        return bad(
            "the runner's --continue summary has no totals".to_string(),
            prints,
        );
    };
    let Some(list) = v.get("violations").and_then(Value::as_array) else {
        return bad(
            "the runner's --continue summary lists no violations".to_string(),
            prints,
        );
    };
    let found: Option<Vec<Found>> = list.iter().map(found_of).collect();
    // a later branch of Init that raised once the initial states were checked, which the
    // search meets after every one of them
    let init = v.get("init_error").and_then(Value::as_str).map(|m| Found {
        failure: Failure::Init(m.to_string()),
        states: 0,
        depth: 0,
        trace: None,
        trace_text: None,
        trace_error: None,
        first: Some((0, u64::MAX)),
    });
    let found = found.map(|f| f.into_iter().chain(init).collect::<Vec<_>>());
    let Some(found) = found.and_then(Violations::new) else {
        return bad(
            format!(
                "the runner's --continue violations do not parse: {}",
                Value::Array(list.clone())
            ),
            prints,
        );
    };
    let trace = found.primary().trace.clone();
    RunnerOutcome {
        verdict: Verdict::Violations {
            found,
            stats,
            after: AfterContinue::Held,
        },
        raw,
        trace,
        lasso_trace: None,
        trace_text: None,
        log,
        simulation: None,
        stopped_dfid: None,
        stopped_bfs: None,
        prints,
        trace_rebuild: None,
    }
}

/// One failure of a `--continue` summary
fn found_of(v: &Value) -> Option<Found> {
    let name = v.get("name").and_then(Value::as_str).map(str::to_string);
    let failure = match (v.get("kind")?.as_str()?, name) {
        ("invariant", Some(n)) => Failure::Invariant(n),
        ("evaluation", Some(n)) => Failure::Evaluation(n),
        // the trace of a failure computing a successor tells an error TLC raises from an
        // overflow
        ("encoding_overflow", None) => match next_failure(Some(v)) {
            EvalError::Next {
                action,
                raised,
                stage,
            } => Failure::Next {
                action,
                raised,
                stage,
            },
            _ => Failure::EncodingOverflow(None),
        },
        ("encoding_overflow", n) => Failure::EncodingOverflow(n),
        ("deadlock", None) => Failure::Deadlock,
        _ => return None,
    };
    let text = |k: &str| v.get(k).and_then(Value::as_str).map(str::to_string);
    Some(Found {
        failure,
        states: v.get("states")?.as_u64()?,
        depth: v.get("depth")?.as_u64()?,
        trace: v.get("trace").filter(|t| t.is_array()).cloned(),
        trace_text: text("text").map(|t| t.trim_end().to_string()),
        trace_error: text("trace_error"),
        first: v
            .get("first")
            .and_then(|f| Some((f.get(0)?.as_u64()?, f.get(1)?.as_u64()?))),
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
    let u = |k: &str| v.get(k).and_then(Value::as_u64);
    let f = |k: &str| v.get(k).and_then(Value::as_f64);
    let generated = u("generated_all")?;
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
            init: u("init")?,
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
    let u = |k: &str| s.get(k).and_then(Value::as_u64);
    let f = |k: &str| s.get(k).and_then(Value::as_f64);
    Some(SimRun {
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
const FRONTIER_HINT: &str = "a GPU frontier or candidate buffer filled: raise --frontier (states per buffer; under --compact it sizes the candidate buffer too), or rerun on the CPU with --cpu in place of --gpu and without --frontier";

/// One error the drivers report in a `checker error:` list
#[derive(Debug, PartialEq)]
enum CheckerError {
    Violated(String),
    EvalError(String),
    /// An invariant's evaluation error an initial state raised
    InitEvalError(String),
    Overflow(OverflowSite),
    InitView,
    Deadlock,
    Capacity(String),
    Other(String),
}

/// The errors of a `checker error:` list, in order
fn parse_errors(errs: &str) -> Vec<CheckerError> {
    let mut parsed: Vec<CheckerError> = Vec::new();
    for part in errs.split(", ") {
        let part = part.trim();
        let e = if let Some(n) = part.strip_prefix("invariant violated: ") {
            CheckerError::Violated(n.to_string())
        } else if let Some(n) = part.strip_prefix("error evaluating invariant ") {
            match n.strip_suffix(tla_gpu_host::generated::INIT_SUFFIX) {
                Some(n) => CheckerError::InitEvalError(n.to_string()),
                None => CheckerError::EvalError(n.to_string()),
            }
        } else if let Some(n) = part.strip_prefix("error evaluating liveness atom ") {
            match n.strip_suffix(tla_gpu_host::generated::INIT_SUFFIX) {
                Some(n) => CheckerError::InitEvalError(n.to_string()),
                None => CheckerError::EvalError(n.to_string()),
            }
        } else if let Some(n) = part.strip_prefix("encoding overflow in invariant ") {
            CheckerError::Overflow(OverflowSite::Invariant(n.to_string()))
        } else if part == tla_gpu_host::generated::INIT_VIEW_ERROR {
            CheckerError::InitView
        } else if part == "encoding overflow" {
            CheckerError::Overflow(OverflowSite::Next {
                action: None,
                site: None,
            })
        } else if part == "deadlock" {
            CheckerError::Deadlock
        } else if matches!(part, "table full" | "frontier full" | "compact set full") {
            CheckerError::Capacity(part.to_string())
        } else {
            CheckerError::Other(part.to_string())
        };
        parsed.push(e);
    }
    parsed
}

/// The verdict for the comma-separated errors a level raised. The runner reports one of the
/// spec's errors a level found (host/src/generated.rs `Cause`), so this ranks them the same
/// way for robustness: a deadlock at the level's depth before a failed invariant one deeper,
/// that before an overflow computing a successor, and all of them before a capacity error
fn checker_errors(errs: &str) -> Verdict {
    // a later branch of Init that raised once the initial states were checked comes alone,
    // in words that can carry commas of their own
    if errs.starts_with(tla_gpu_host::generated::INIT_EVAL_ERROR) {
        return Verdict::Error(EvalError::Init(errs.trim().to_string()));
    }
    // the compact set's message carries commas of its own and comes alone
    if errs.starts_with("compact set full") {
        return Stop::new(StopKind::Capacity, errs.trim())
            .with_hint("raise --compact")
            .into();
    }

    let parsed = parse_errors(errs);

    let find = |f: fn(&CheckerError) -> bool| parsed.iter().find(|e| f(e));
    if find(|e| matches!(e, CheckerError::Deadlock)).is_some() {
        return Verdict::Deadlock;
    }
    if let Some(CheckerError::Violated(n)) = find(|e| matches!(e, CheckerError::Violated(_))) {
        return Verdict::Violated {
            property: n.clone(),
        };
    }
    if let Some(CheckerError::EvalError(n)) = find(|e| matches!(e, CheckerError::EvalError(_))) {
        return Verdict::Error(EvalError::Invariant(n.clone()));
    }
    if let Some(CheckerError::InitEvalError(n)) =
        find(|e| matches!(e, CheckerError::InitEvalError(_)))
    {
        return Verdict::Error(EvalError::InitInvariant(n.clone()));
    }
    // the initial states hold no deeper error, and the run stops once they are checked
    if find(|e| matches!(e, CheckerError::InitView)).is_some() {
        return Verdict::Error(EvalError::InitView);
    }
    // an overflow in an invariant comes from the invariant's check, before one in Next
    let overflow = find(|e| matches!(e, CheckerError::Overflow(OverflowSite::Invariant(_))))
        .or_else(|| find(|e| matches!(e, CheckerError::Overflow(_))));
    if let Some(CheckerError::Overflow(site)) = overflow {
        return Verdict::Error(EvalError::EncodingOverflow(site.clone()));
    }
    if let Some(CheckerError::Capacity(what)) = find(|e| matches!(e, CheckerError::Capacity(_))) {
        let hint = if what == "frontier full" {
            FRONTIER_HINT
        } else {
            "raise --slots or use --compact; on the CPU, leave out --slots to let the table grow"
        };
        return Stop::new(StopKind::Capacity, what.clone())
            .with_hint(hint)
            .into();
    }
    Stop::new(StopKind::Runner, format!("checker error: {errs}")).into()
}

/// Every failure in the `checker error:` list of a GPU search's `stderr`, each as the verdict
/// it would be alone. A level that fails more than one way reports them all, while TLC, and so
/// the CPU runner, stops at whichever its search order meets first
pub fn level_failures(stderr: &str) -> Vec<Verdict> {
    let msg = EyreReport::parse(stderr).message();
    let Some((_, errs)) = msg.split_once("checker error: ") else {
        return Vec::new();
    };
    parse_errors(errs)
        .into_iter()
        .filter_map(|e| match e {
            CheckerError::Violated(property) => Some(Verdict::Violated { property }),
            CheckerError::EvalError(n) => Some(Verdict::Error(EvalError::Invariant(n))),
            CheckerError::InitEvalError(n) => Some(Verdict::Error(EvalError::InitInvariant(n))),
            CheckerError::Overflow(n) => Some(Verdict::Error(EvalError::EncodingOverflow(n))),
            CheckerError::InitView => Some(Verdict::Error(EvalError::InitView)),
            CheckerError::Deadlock => Some(Verdict::Deadlock),
            CheckerError::Capacity(_) | CheckerError::Other(_) => None,
        })
        .collect()
}

/// Whether a stop's `checker error:` message names a successor that overflowed in Next beside
/// the invariant its level failed, which that successor may fail first in a wider layout. Every
/// backend reporting through the runner's message (the CPU runner, CUDA's settle run, Metal)
/// lists each failure of the level it stopped in
pub fn level_overflowed(stderr: &str) -> bool {
    level_failures(stderr).iter().any(|v| {
        matches!(
            v,
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { .. }))
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_level_lists_each_of_its_failures() {
        let stderr = "Error: \n   0: \u{1b}[91mchecker error: invariant violated: Inv, encoding overflow, table full, deadlock\u{1b}[0m\n";
        let got: Vec<String> = level_failures(stderr)
            .iter()
            .map(|v| format!("{v:?}"))
            .collect();
        let want: Vec<String> = [
            Verdict::Violated {
                property: "Inv".into(),
            },
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: None,
                site: None,
            })),
            Verdict::Deadlock,
        ]
        .iter()
        .map(|v| format!("{v:?}"))
        .collect();
        assert_eq!(got, want);
        assert!(level_failures("Error: no GPU\n").is_empty());
    }

    #[test]
    fn parses_color_eyre_reports() {
        let stderr = "level 1\nError: \n   0: \u{1b}[91mchecker error: invariant violated: NotSolved, table full\u{1b}[0m\n\nLocation:\n   host/src/main.rs:239\n";
        let out = parse_runner(false, "", stderr);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        assert_eq!(out.log, vec!["level 1".to_string()]);

        let stderr_gen = "Error: \n   0: \u{1b}[91mAssumption line 3, col 8 to line 3, col 12 of module M is false\u{1b}[0m\n\nLocation:\n   gen/src/main.rs:294\n";
        assert!(
            matches!(parse_generator_failure(stderr_gen, Some(1)), Verdict::Error(EvalError::Assumption(ref m)) if m == "Assumption line 3, col 8 to line 3, col 12 of module M is false")
        );
    }

    #[test]
    fn continued_failures_rank_for_the_exit_code() {
        let summary = |violations: &str| {
            format!(
                r#"{{"init":1,"distinct":8,"generated_all":8,"depth":6,"seconds":0.01,"status":"violations","violations":{violations}}}"#
            )
        };
        let dead = r#"{"kind":"deadlock","name":null,"states":2,"depth":2,"trace":[{"state":1}],"text":"Error: Deadlock reached.\n"}"#;
        let inv = r#"{"kind":"invariant","name":"NotTwo","states":1,"depth":3,"trace":[{"state":1},{"state":2},{"state":3}],"text":null}"#;
        let over = r#"{"kind":"encoding_overflow","name":null,"states":5,"depth":4,"trace":null,"text":null,"trace_error":"the trace search passed --trace-limit (1 states)"}"#;

        // the runner lists the deadlock first here, and the invariant still sets the exit code
        let out = parse_runner(false, &summary(&format!("[{dead},{inv}]")), "");
        let Verdict::Violations {
            ref found,
            ref stats,
            ..
        } = out.verdict
        else {
            panic!("violations: {:?}", out.verdict)
        };
        assert_eq!((stats.distinct, stats.generated, stats.depth), (8, 8, 6));
        let kinds: Vec<&Failure> = found.all().iter().map(|f| &f.failure).collect();
        assert_eq!(
            kinds,
            [&Failure::Invariant("NotTwo".into()), &Failure::Deadlock]
        );
        assert_eq!(out.verdict.exit_code(), 12);
        assert_eq!(out.verdict.label(), "violation");
        assert_eq!(
            found.all()[1].trace_text.as_deref(),
            Some("Error: Deadlock reached.")
        );
        assert_eq!(
            out.trace.as_ref().and_then(Value::as_array).map(Vec::len),
            Some(3)
        );

        let out = parse_runner(false, &summary(&format!("[{dead},{over}]")), "");
        assert_eq!(out.verdict.exit_code(), 75);
        let Verdict::Violations { ref found, .. } = out.verdict else {
            panic!("violations")
        };
        assert!(found.primary().trace.is_none());
        assert!(found.primary().trace_error.is_some());
        assert_eq!(
            parse_runner(false, &summary(&format!("[{dead}]")), "")
                .verdict
                .exit_code(),
            11
        );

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
        let stderr = "Error: \n   0: \u{1b}[91mfrontier overflow: 20000000 > 16777216\u{1b}[0m\n";
        let Verdict::Stopped(stop) = parse_runner(false, "", stderr).verdict else {
            panic!("a stop")
        };
        assert_eq!(stop.kind, StopKind::Capacity);
        assert_eq!(stop.message, "frontier overflow: 20000000 > 16777216");
        assert!(
            stop.hint
                .as_deref()
                .is_some_and(|h| h.contains("raise --frontier"))
        );
        let Verdict::Stopped(full) = checker_errors("frontier full") else {
            panic!("a stop")
        };
        assert!(
            full.hint
                .as_deref()
                .is_some_and(|h| h.contains("raise --frontier"))
        );
        let cand = "Error: \n   0: candidate overflow: 9 > 8\n";
        assert!(matches!(
            parse_runner(false, "", cand).verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
    }

    #[test]
    fn ranks_errors_of_one_level() {
        assert!(matches!(
            checker_errors("deadlock, encoding overflow"),
            Verdict::Deadlock
        ));
        assert!(matches!(
            checker_errors("invariant violated: Inv, deadlock"),
            Verdict::Deadlock
        ));
        assert!(
            matches!(checker_errors("encoding overflow, invariant violated: Inv"), Verdict::Violated { ref property } if property == "Inv")
        );
        assert!(matches!(
            checker_errors("encoding overflow, table full"),
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: None,
                site: None
            }))
        ));
        assert!(matches!(
            checker_errors("encoding overflow, encoding overflow in invariant Inv"),
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Invariant(ref n))) if n == "Inv"
        ));
        assert!(
            matches!(checker_errors("error evaluating invariant Inv"), Verdict::Error(EvalError::Invariant(ref n)) if n == "Inv")
        );
        assert!(matches!(checker_errors("deadlock"), Verdict::Deadlock));
        // a spilling level that filled its table and met a deadlock names both
        assert!(matches!(
            checker_errors("table full, deadlock"),
            Verdict::Deadlock
        ));
        assert!(
            matches!(checker_errors("invariant violated: NonZero, table full"), Verdict::Violated { ref property } if property == "NonZero")
        );
        let full = checker_errors(
            "compact set full at depth 3: 5 states found no entry with 10 of 12 held (load 0.8333, 1 buckets of 12)",
        );
        assert!(matches!(
            full,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert_eq!(full.exit_code(), 1);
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
        let trace_stdout = r#"{"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1,"action":"Initial predicate","vars":{"big":0,"small":0}}]}"#;
        let out = parse_runner(false, trace_stdout, trace_stderr);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        assert_eq!(out.verdict.exit_code(), 12);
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

        let live_stdout = r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"distinct_per_s":400.0,"generated_per_s":500.0,"status":"liveness_violated","kind":"temporal","property":"ReachesN","lasso":{"stem":1,"cycle":1}}"#;
        let live = parse_runner(false, live_stdout, "");
        assert_eq!(live.verdict.exit_code(), 13);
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
        let lasso_stdout = r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"status":"liveness_violated","kind":"temporal","property":"StaysLow","lasso":{"stem":0,"cycle":1},"counterexample":{"stem":[],"cycle":[{"state":1,"action":"Initial predicate","vars":{"x":0},"tla":{"x":"0"}}],"back_to":{"state":1,"action":"Reset","slot":1}}}"#;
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
        let sim_stdout = r#"{"mode":"simulate","seconds":0.5,"simulation":{"seed":5,"traces":1000,"depth":20,"traces_completed":239,"states_generated":28765,"max_depth_reached":20,"mean_depth":20.0,"states_per_s":1.0,"failing_trace":239},"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1,"action":"Initial predicate","vars":{"big":0}}]}"#;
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
            r#"{"seconds":0.1,"simulation":{"traces_completed":3,"states_generated":9,"max_depth_reached":2,"mean_depth":1.5,"failing_trace":null}}"#,
            "",
        );
        assert!(matches!(passed.verdict, Verdict::Simulated));
        assert_eq!(passed.verdict.exit_code(), 0);
        assert_eq!(passed.simulation.map(|s| s.failing_trace), Some(None));
        let act_stdout = r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"distinct_per_s":400.0,"generated_per_s":500.0,"status":"property_violated","kind":"action","property":"OnlyInc"}"#;
        let act = parse_runner(false, act_stdout, "");
        assert_eq!(act.verdict.exit_code(), 13);
        assert!(matches!(
            act.verdict,
            Verdict::PropertyViolated {
                ref kind,
                ref property,
                stats: Some(_),
            } if kind == "action" && property == "OnlyInc"
        ));
    }
}
