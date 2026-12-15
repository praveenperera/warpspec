//! The private runner protocol, shared by native and subprocess checks
use crate::check_order::{ReplayCheck, ViolatedCheck};
use crate::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
    FaultStage, RaisedKind, RaisedOn, StopReason,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};
use serde_json::{Map, Value};
use std::{string::String, vec::Vec};

// keep one spelling for the no_std tags and the JSON protocol
macro_rules! tags {
    ($($ty:ty),*) => {$(
        impl Serialize for $ty {
            fn serialize<S: Serializer>(&self, s: S)-> Result<S::Ok,S::Error> { s.serialize_str(self.as_wire()) }
        }
        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(d:D)->Result<Self,D::Error>{
                Self::from_wire(&String::deserialize(d)?).ok_or_else(|| D::Error::custom(stringify!($ty)))
            }
        }
    )*}
}
tags!(
    ViolationKind,
    RaisedKind,
    RaisedOn,
    FaultStage,
    StopReason,
    ReplayCheck,
    ViolatedCheck
);

/// A required model name, diagnostic or checkpoint directory
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "String")]
pub struct NonEmpty(String);
impl TryFrom<String> for NonEmpty {
    type Error = &'static str;
    fn try_from(s: String) -> Result<Self, Self::Error> {
        if s.trim().is_empty() {
            Err("empty runner field")
        } else {
            Ok(Self(s))
        }
    }
}
impl NonEmpty {
    /// Returns the original spelling
    pub fn as_str(&self) -> &str {
        &self.0
    }
    /// Takes the original spelling
    pub fn into_string(self) -> String {
        self.0
    }
}

/// Which failure won the search level
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Cause {
    /// No successor
    Deadlock,
    /// Successor fault, refined by the violation detail
    EncodingOverflow,
    /// First failing invariant
    Invariant(Invariant),
}
/// A failed predicate and the operation that failed
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "invariant_kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Invariant {
    /// The predicate returned false
    Violated { name: NonEmpty },
    /// TLC raised an exception
    EvalError { name: NonEmpty, raised_on: RaisedOn },
    /// The value exceeded its encoding
    Overflow { name: NonEmpty },
}

/// Result of replaying a step after an invariant error
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case", deny_unknown_fields)]
pub enum Replay {
    /// No failure
    Quiet {},
    /// TLC did not replay
    Skipped {},
    /// A false predicate
    Violated { check: ViolatedCheck },
    /// The operation and state that raised during replay
    Raised {
        check: ReplayCheck,
        kind: Option<RaisedKind>,
        name: Option<String>,
        state: Option<Map<String, Value>>,
    },
    /// Replay could not settle the outcome
    Unknown { why: NonEmpty },
}

/// Position of a continued failure in TLC order
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CutoffPlacement {
    Before,
    Stop,
    After,
}

/// Class of a continued failure
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FailureKind {
    Invariant,
    Evaluation,
    EncodingOverflow,
    Deadlock,
}

impl FailureKind {
    /// Human-readable failure class in diagnostics
    pub fn label(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::Evaluation => "evaluation",
            Self::EncodingOverflow => "encoding_overflow",
            Self::Deadlock => "deadlock",
        }
    }
}

/// A counterexample ending at one identified failure
#[derive(Debug, Serialize, Deserialize)]
pub struct FailureTrace {
    /// The failure reached by this path
    pub violation: ViolationDetail,
    /// States in transition order
    pub trace: Vec<Value>,
}

/// A step which failed during ordered replay
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BuildFailure {
    /// Fault at the ordered stop
    pub violation: ViolationDetail,
}

pub use crate::ViolationKind;

/// Fault named by a trace or the original search
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ViolationDetail {
    /// Operation or predicate class
    pub kind: ViolationKind,
    /// Action or predicate
    pub name: Option<String>,
    /// Model site
    #[serde(skip_serializing_if = "Option::is_none")]
    pub site: Option<u64>,
    /// Only evaluation faults have a TLC class
    #[serde(skip_serializing_if = "Option::is_none")]
    pub raised: Option<RaisedKind>,
    /// Operation that failed
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stage: Option<FaultStage>,
}

/// Result of a successor computation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Value outside the model layout
    Encoding(Option<u64>),
    /// TLC error in action composition
    Composed,
    /// Unassigned variable
    Incomplete,
    /// Exception during evaluation
    Raised(RaisedKind, FaultStage),
}
impl ViolationDetail {
    /// Decodes a trace produced after a device search stopped
    pub fn from_trace(raw: &Value) -> Result<Self, &'static str> {
        field(raw, "violation")?.ok_or("missing GPU trace failure")
    }
    /// Resolves the model's reserved sites before interpreting the overflow bit
    pub fn fault(&self) -> Result<Fault, &'static str> {
        match (self.kind, self.site, self.raised, self.stage) {
            (ViolationKind::Evaluation, Some(crate::COMPOSED_SITE), _, _) => Ok(Fault::Composed),
            (ViolationKind::Encoding, Some(crate::INCOMPLETE_SITE), None, _) => {
                Ok(Fault::Incomplete)
            }
            (ViolationKind::Encoding, site, None, _) => Ok(Fault::Encoding(site)),
            (ViolationKind::Assert, _, None | Some(RaisedKind::Assert), Some(s)) => {
                Ok(Fault::Raised(RaisedKind::Assert, s))
            }
            (ViolationKind::Evaluation, _, Some(k), Some(s)) if k != RaisedKind::Assert => {
                Ok(Fault::Raised(k, s))
            }
            _ => Err("invalid successor failure"),
        }
    }
}

/// Counts and rates of a completed search
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RunnerTotals {
    /// Distinct initial states
    pub init: u64,
    /// Initial states before deduplication
    pub init_generated: u64,
    /// Distinct states
    pub distinct: u64,
    /// All generated states
    pub generated_all: u64,
    /// Generated states retained by constraints
    #[serde(skip_serializing_if = "Option::is_none")]
    pub generated_in_model: Option<u64>,
    /// Last expanded depth
    pub depth: u64,
    /// Maximum frontier size
    #[serde(skip_serializing_if = "Option::is_none")]
    pub widest_level: Option<u64>,
    /// Search duration
    pub seconds: f64,
    /// Distinct states per second
    #[serde(skip_serializing_if = "Option::is_none")]
    pub distinct_per_s: Option<f64>,
    /// Generated states per second
    #[serde(skip_serializing_if = "Option::is_none")]
    pub generated_per_s: Option<f64>,
    /// States waiting for expansion
    #[serde(skip_serializing_if = "Option::is_none")]
    pub queue: Option<u64>,
    /// Iterative deepening limit
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dfid: Option<DepthBound>,
}
/// Depth first search settings
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DepthBound {
    /// Depth bound
    pub max_depth: u32,
    /// Whether the bound sufficed
    pub complete: bool,
    /// Whether deadlocks were checked
    pub deadlock: bool,
}
/// Counts for random walks
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Simulation {
    /// Initial states generated
    pub init_generated: u64,
    /// Properties checked
    pub temporal_checks: u64,
    /// Completed traces
    pub traces_completed: u64,
    /// Generated states
    pub states_generated: u64,
    /// Longest walk
    pub max_depth_reached: u64,
    /// Average length
    pub mean_depth: f64,
    /// Throughput
    #[serde(skip_serializing_if = "Option::is_none")]
    pub states_per_s: Option<f64>,
    /// First failed walk
    pub failing_trace: Option<u64>,
    /// Random seed
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seed: Option<Seed>,
    /// Number requested
    #[serde(skip_serializing_if = "Option::is_none")]
    pub traces: Option<u64>,
    /// Depth requested
    #[serde(skip_serializing_if = "Option::is_none")]
    pub depth: Option<u64>,
}
/// Partial counts at the point TLC stopped
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StoppedBfs {
    /// Depth at stop
    pub depth: u64,
    /// Generated states
    pub generated: u64,
    /// Distinct states
    pub distinct: u64,
    /// Unexpanded states
    pub queue: u64,
    /// Distinct initial states if Init finished
    pub init: Option<u64>,
    /// Initial states before deduplication
    #[serde(skip_serializing_if = "Option::is_none")]
    pub init_generated: Option<u64>,
}
impl StoppedBfs {
    fn consistent(&self) -> bool {
        self.init.is_some() || self.init_generated.is_none()
    }
}
/// Checkpoint information attached to a runner result
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CheckpointReport {
    /// Saved directory
    pub dir: NonEmpty,
    /// Checkpoints written
    #[serde(skip_serializing_if = "Option::is_none")]
    pub saves: Option<u64>,
    /// Time spent saving
    #[serde(skip_serializing_if = "Option::is_none")]
    pub save_s: Option<f64>,
    /// Last saved depth
    pub depth: Option<u64>,
    /// Storage mode
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    /// Source directory
    pub recovered_from: Option<NonEmpty>,
    /// Depth at restart
    pub recovered_depth: Option<u64>,
    /// Elapsed time including prior runs
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seconds_total: Option<f64>,
}
impl CheckpointReport {
    /// Adds the committed checkpoint and selects the paused exit at a save boundary
    pub fn attach(self, record: &mut Value, paused: bool) {
        record["checkpoint"] = serde_json::to_value(self).expect("serializable checkpoint");
        if paused {
            record["status"] = serde_json::to_value(StatusTag::Paused).expect("checkpoint status");
        }
    }
}

/// Automatic table sizing measurements
#[derive(Clone, Debug, Serialize)]
pub struct AutoSizingStats {
    /// Initial capacity
    pub start_slots: u64,
    /// Resizes
    pub grows: u64,
    /// Time spent resizing
    pub grow_s: f64,
    /// Memory budget
    pub ram_budget: u64,
    /// Whether the search moved to disk
    #[serde(flatten)]
    pub spill: SpillStatus,
    /// Peak frontier size
    #[serde(skip_serializing_if = "Option::is_none")]
    pub frontier_peak_bytes: Option<u64>,
}
/// State at the transition from memory to disk
#[derive(Clone, Copy, Debug)]
pub enum SpillStatus {
    /// Counts when the table exceeded the memory budget
    Spilled { spill_depth: u64, spill_states: u64 },
    /// The complete search fit in memory
    InMemory,
}

impl Serialize for SpillStatus {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut fields = serializer.serialize_map(None)?;
        fields.serialize_entry("spilled", &matches!(self, Self::Spilled { .. }))?;
        if let Self::Spilled {
            spill_depth,
            spill_states,
        } = self
        {
            fields.serialize_entry("spill_depth", spill_depth)?;
            fields.serialize_entry("spill_states", spill_states)?;
        }
        fields.end()
    }
}
/// Compact table measurements
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompactStats {
    /// Bucket count
    pub buckets: u64,
    /// Bits per entry
    pub entry_bits: u64,
    /// Entries per bucket
    pub per_bucket: u64,
    /// Allocated bytes
    pub bytes: u64,
    /// Average bytes per state
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bytes_per_state: Option<f64>,
    /// Fraction occupied
    #[serde(skip_serializing_if = "Option::is_none")]
    pub load: Option<f64>,
}
/// A continued failure with discovery order and ordered replay evidence
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Failure {
    /// Failure class
    pub kind: FailureKind,
    /// Invariant name
    pub name: Option<NonEmpty>,
    /// Occurrence count
    pub states: u64,
    /// First depth
    pub depth: u64,
    /// Level, parent and slot
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first: Option<(u64, u64, u64)>,
    /// Pruned state marker
    #[serde(skip_serializing_if = "Option::is_none")]
    pub raised_on: Option<RaisedOn>,
    /// States of the trace
    pub trace: Option<Vec<Value>>,
    /// Printed trace
    pub text: Option<String>,
    /// Reason for a missing trace
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trace_error: Option<String>,
    /// Whether the state cannot be printed
    #[serde(skip_serializing_if = "Option::is_none")]
    pub trace_unprintable: Option<bool>,
    /// Original successor fault
    #[serde(skip_serializing_if = "Option::is_none")]
    pub violation: Option<ViolationDetail>,
    /// Original pruned state
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pruned_state: Option<Map<String, Value>>,
    /// State at the ordered stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop_state: Option<Map<String, Value>>,
    /// Pruned state at the ordered stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop_pruned: Option<Map<String, Value>>,
    /// Ordered successor fault
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop_build: Option<BuildFailure>,
    /// Whether the trace matches the stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop_trace: Option<bool>,
    /// Whether a deadlock followed the error
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop_deadlock: Option<bool>,
    /// Whether the ordered walk verified this trace
    #[serde(skip_serializing_if = "Option::is_none")]
    pub before_trace: Option<bool>,
    /// Position relative to the stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tlc_cutoff: Option<CutoffPlacement>,
    /// Partial totals at the stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stopped_bfs: Option<StoppedBfs>,
    /// Replay of a failed step
    #[serde(skip_serializing_if = "Option::is_none")]
    pub replay: Option<Replay>,
}
/// Private checker evidence, independent of the process exit code
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunnerStop {
    /// Runner stop tag
    pub kind: StopReason,
    /// Winning failure
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<Cause>,
    /// Other errors on this level
    #[serde(skip_serializing_if = "Option::is_none")]
    pub other_errors: Option<u64>,
    /// Whether this level also overflowed
    #[serde(skip_serializing_if = "Option::is_none")]
    pub level_overflow: Option<bool>,
    /// Raw failure bits
    #[serde(skip_serializing_if = "Option::is_none")]
    pub errors: Option<u64>,
    /// Failed invariant for a bitmask stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub invariant: Option<String>,
    /// Failed liveness atom
    #[serde(skip_serializing_if = "Option::is_none")]
    pub atom: Option<NonEmpty>,
    /// Whether the atom failed during Init
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initial: Option<bool>,
    /// Diagnostic
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    /// Suggested remedy
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
    /// Whether replay order was ambiguous
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ambiguous: Option<bool>,
}

impl RunnerStop {
    /// A stop without search evidence
    pub fn new(kind: StopReason) -> Self {
        Self {
            kind,
            cause: None,
            other_errors: None,
            level_overflow: None,
            errors: None,
            invariant: None,
            atom: None,
            initial: None,
            message: None,
            hint: None,
            ambiguous: None,
        }
    }
    /// A failure selected after ranking a complete level
    pub fn checker(cause: Cause, other: u64) -> Self {
        Self {
            cause: Some(cause),
            other_errors: Some(other),
            level_overflow: Some(other & ERR_ENCODING != 0),
            ..Self::new(StopReason::CheckerStop)
        }
    }
    /// A level with only error bits available
    pub fn bits(errors: u64) -> Self {
        Self {
            errors: Some(errors),
            level_overflow: Some(errors & ERR_ENCODING != 0),
            ..Self::new(StopReason::CheckerBits)
        }
    }
    fn resolve(&self, detail: Option<&ViolationDetail>) -> Result<RunnerStatus, &'static str> {
        use RunnerStatus as S;
        let bad = "inconsistent runner stop";
        let cap = ERR_TABLE_FULL | ERR_FRONTIER_FULL | ERR_SET_FULL;
        let bits = match self.kind {
            StopReason::CheckerBits => self.errors.ok_or(bad)?,
            StopReason::CheckerStop => self.other_errors.ok_or(bad)?,
            _ => 0,
        };
        if bits & !(cap | ERR_ENCODING | ERR_INVARIANT | ERR_DEADLOCK) != 0
            || self
                .level_overflow
                .is_some_and(|b| b != (bits & ERR_ENCODING != 0))
            || (self.kind == StopReason::CheckerStop)
                != (self.cause.is_some() && self.other_errors.is_some())
            || (self.kind != StopReason::CheckerStop
                && (self.cause.is_some() || self.other_errors.is_some()))
            || (self.kind == StopReason::CheckerBits) != self.errors.is_some()
            || self.invariant.is_some() && self.kind != StopReason::CheckerBits
            || self.initial.is_some() && self.kind != StopReason::LivenessAtomError
            || self.atom.is_some()
                && !matches!(
                    self.kind,
                    StopReason::LivenessAtomError | StopReason::LivenessAtomOverflow
                )
            || self.ambiguous.is_some() && self.kind != StopReason::RecountLimit
            || self.level_overflow.is_some()
                && !matches!(self.kind, StopReason::CheckerBits | StopReason::CheckerStop)
        {
            return Err(bad);
        }
        let next = || -> Result<S, &'static str> {
            let fault = detail
                .map(ViolationDetail::fault)
                .transpose()?
                .unwrap_or(Fault::Encoding(None));
            Ok(match fault {
                Fault::Encoding(site) => S::EncodingOverflow(site),
                Fault::Composed | Fault::Incomplete | Fault::Raised(..) => S::EvalError(fault),
            })
        };
        Ok(match self.kind {
            StopReason::CheckerStop => {
                let cause = self.cause.as_ref().ok_or(bad)?;
                let allowed = if matches!(cause, Cause::Invariant(_)) {
                    cap | ERR_ENCODING
                } else {
                    cap
                };
                if bits & !allowed != 0 {
                    return Err(bad);
                }
                match cause {
                    Cause::Invariant(i) => S::InvariantViolation(i.clone()),
                    Cause::Deadlock => S::Deadlock,
                    Cause::EncodingOverflow => next()?,
                }
            }
            StopReason::CheckerBits
                if bits & cap != 0 && bits & (ERR_DEADLOCK | ERR_ENCODING) != 0 =>
            {
                S::TableFull(bits)
            }
            StopReason::CheckerBits if bits & ERR_DEADLOCK != 0 => S::Deadlock,
            StopReason::CheckerBits if bits & ERR_INVARIANT != 0 => {
                S::InvariantViolation(Invariant::Violated {
                    name: NonEmpty::try_from(self.invariant.clone().ok_or(bad)?)?,
                })
            }
            StopReason::CheckerBits if bits & ERR_ENCODING != 0 => next()?,
            StopReason::CheckerBits if bits & cap != 0 => S::TableFull(bits),
            StopReason::CheckerBits => return Err(bad),
            StopReason::InitEvalError => {
                S::InitError(NonEmpty::try_from(self.message.clone().ok_or(bad)?)?)
            }
            StopReason::InitViewError => S::InitViewError,
            StopReason::LivenessAtomError => {
                S::AtomError(self.atom.clone().ok_or(bad)?, self.initial.ok_or(bad)?)
            }
            StopReason::LivenessAtomOverflow => S::AtomOverflow(self.atom.clone().ok_or(bad)?),
            StopReason::Capacity(k) => S::Capacity(k),
            StopReason::Usage => S::Usage,
            StopReason::RecountLimit => S::RecountLimit,
            StopReason::NeedSkipLiveness => S::NeedSkipLiveness,
            StopReason::Unsettled => S::Unsettled,
            StopReason::TraceRecovery => S::TraceRecovery,
            StopReason::Unsupported => S::Unsupported,
            StopReason::RunnerError => S::RunnerError,
        })
    }
}

/// Outcome after resolving the search bitmask and the original fault
#[derive(Clone, Debug)]
pub enum RunnerStatus {
    Ok,
    Simulated,
    Paused(NonEmpty),
    Continued,
    InvariantViolation(Invariant),
    Deadlock,
    EvalError(Fault),
    EncodingOverflow(Option<u64>),
    PropertyViolated(Property, NonEmpty),
    PropertyError(PropertyError, NonEmpty, RaisedKind),
    Temporal(NonEmpty, Lasso),
    InitAtom(NonEmpty, Option<Initial>, Option<RaisedKind>),
    TableFull(u64),
    Capacity(crate::CapacityKind),
    InitError(NonEmpty),
    InitViewError,
    AtomError(NonEmpty, bool),
    AtomOverflow(NonEmpty),
    Usage,
    RecountLimit,
    NeedSkipLiveness,
    Unsettled,
    TraceRecovery,
    Unsupported,
    RunnerError,
}

/// False property class
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Property {
    Initial,
    Action,
    SafetyTemporal,
}
/// Operation that raised while checking a property
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PropertyError {
    Action,
    Atom,
}
/// False predicate reported before an initial atom failed
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "property", rename_all = "snake_case")]
pub enum Initial {
    Invariant(NonEmpty),
    #[serde(rename = "initial")]
    Property(NonEmpty),
}
/// Counterexample lengths
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Lasso {
    /// Steps before the cycle
    pub stem: u64,
    /// Steps per cycle
    pub cycle: u64,
}
/// Outcome of reconstructing the final step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceRebuild {
    NullSuccessor,
    RecoveredNull,
    Raised(RaisedKind),
    TooManyNextStates,
    Unknown,
}

/// Property status shared by safety, liveness and simulation
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PropertyStatus {
    Ok,
    /// Error in an initial state and the check that failed during replay
    InitAtomError {
        atom: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        raised: Option<RaisedKind>,
        #[serde(flatten)]
        replay: Option<Initial>,
    },
    SafetyTemporalViolated {
        kind: Property,
        property: String,
    },
    LivenessViolated {
        kind: Temporal,
        property: String,
        lasso: Lasso,
    },
    PropertyViolated {
        kind: Property,
        property: String,
    },
    PropertyError {
        kind: PropertyError,
        property: String,
        raised: RaisedKind,
    },
}

// historical flat records use a separate tag for checker stops
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum StatusTag {
    Ok,
    Paused,
    Violations,
    PropertyViolated,
    SafetyTemporalViolated,
    LivenessViolated,
    PropertyError,
    InitAtomError,
}

/// Fields whose absence has a different meaning from null
#[derive(Deserialize)]
struct Fields {
    status: Option<StatusTag>,
    kind: Option<String>,
    property: Option<NonEmpty>,
    atom: Option<NonEmpty>,
    raised: Option<RaisedKind>,
    lasso: Option<Lasso>,
    checkpoint: Option<CheckpointReport>,
    runner_stop: Option<RunnerStop>,
    mode: Option<String>,
    trace_rebuild: Option<String>,
    trace_rebuild_detail: Option<String>,
    keep_call_stack: Option<String>,
}

/// Decoded terminal record with opaque model state and diagnostic payloads
#[derive(Clone, Debug)]
pub struct RunnerSummary {
    decoded: Decoded,
    raw: Value,
}
impl core::ops::Deref for RunnerSummary {
    type Target = Decoded;
    fn deref(&self) -> &Decoded {
        &self.decoded
    }
}

/// Immutable view of the validated record
#[derive(Clone, Debug)]
pub struct Decoded {
    /// Resolved terminal state
    pub status: RunnerStatus,
    /// Full counts, absent for simulation and early stops
    pub totals: Option<RunnerTotals>,
    /// Walk counts, distinct initial states and elapsed seconds
    pub simulation: Option<(Simulation, u64, f64)>,
    /// Original checker evidence
    pub stop: Option<RunnerStop>,
    /// Original trace failure
    pub violation: Option<ViolationDetail>,
    /// Failure on replay
    pub replay: Option<Replay>,
    /// TLC discarded the call stack
    pub cleared: bool,
    /// Last step reconstruction
    pub rebuild: Option<TraceRebuild>,
    /// Partial counts or reason they could not be placed
    pub cutoff: Option<Result<StoppedBfs, NonEmpty>>,
    /// Continued failures in report order
    pub failures: Vec<Failure>,
    /// Error while generating initial states
    pub init_error: Option<NonEmpty>,
    /// Search stopped before Init finished
    pub stopped_in_init: bool,
    /// Successor fault sites in discovery order
    pub successor_sites: Vec<Option<u64>>,
    /// Prints produced while recovering a diagnostic
    pub stack_prints: Vec<String>,
    /// TLC registers before replay
    pub recovery_regs: Option<std::collections::BTreeMap<i64, i64>>,
    /// The same step also deadlocked
    pub then_deadlocked: bool,
}
impl Serialize for RunnerSummary {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.raw.serialize(s)
    }
}
impl<'de> Deserialize<'de> for RunnerSummary {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Self::try_from(Value::deserialize(d)?).map_err(D::Error::custom)
    }
}
impl RunnerStatus {
    fn can_precede_deadlock(&self) -> bool {
        matches!(
            self,
            Self::EvalError(Fault::Composed | Fault::Raised(_, FaultStage::Next))
                | Self::EncodingOverflow(_)
        )
    }
}
impl RunnerSummary {
    /// A failed first build can also deadlock only if Next has not generated a successor
    pub fn record_first_build_failure(&mut self) {
        // the sink sees a failed build even when a constraint raised on an existing successor
        if self.status.can_precede_deadlock() {
            self.decoded.then_deadlocked = true;
            self.raw["then_deadlocked"] = true.into();
        }
    }

    /// Exit status for a generated search
    pub fn exit_code(&self) -> u8 {
        match &self.status {
            RunnerStatus::Ok | RunnerStatus::Simulated => 0,
            RunnerStatus::Paused(_) => 3,
            RunnerStatus::InvariantViolation(_)
            | RunnerStatus::Deadlock
            | RunnerStatus::EvalError(_)
            | RunnerStatus::EncodingOverflow(_)
            | RunnerStatus::PropertyViolated(..)
            | RunnerStatus::PropertyError(..)
            | RunnerStatus::Temporal(..)
            | RunnerStatus::InitAtom(..)
            | RunnerStatus::Continued
            | RunnerStatus::TableFull(_)
            | RunnerStatus::Capacity(_)
            | RunnerStatus::InitError(_)
            | RunnerStatus::InitViewError
            | RunnerStatus::AtomError(..)
            | RunnerStatus::AtomOverflow(_)
            | RunnerStatus::Usage
            | RunnerStatus::RecountLimit
            | RunnerStatus::NeedSkipLiveness
            | RunnerStatus::Unsettled
            | RunnerStatus::TraceRecovery
            | RunnerStatus::Unsupported
            | RunnerStatus::RunnerError => 1,
        }
    }
    /// The state sequence attached to the original failure
    pub fn trace(&self) -> Option<&Value> {
        self.raw.get("trace")
    }
    /// The lasso attached to a temporal violation
    pub fn counterexample(&self) -> Option<&Value> {
        self.raw.get("counterexample")
    }
    /// Sequences of states in a finite or cyclic trace
    pub fn trace_states(&self) -> impl Iterator<Item = &Vec<Value>> {
        [
            &self.raw["trace"],
            &self.raw["counterexample"]["stem"],
            &self.raw["counterexample"]["cycle"],
        ]
        .into_iter()
        .filter_map(Value::as_array)
    }
    /// Separates private recovery data from diagnostics that can enter a report
    pub fn report_parts(&self) -> (Option<Value>, Option<Value>) {
        let mut obj = self.raw.as_object().expect("validated object").clone();
        let verification = obj.remove("verification_trace");
        for k in ["runner_stop", "recovery_regs", "stack_prints"] {
            obj.remove(k);
        }
        (
            (!obj.is_empty()).then_some(Value::Object(obj)),
            verification,
        )
    }
    /// State and backend extensions for the public report
    pub fn record(&self) -> &Value {
        &self.raw
    }
}

fn field<'a, T: Deserialize<'a>>(v: &'a Value, key: &str) -> Result<Option<T>, &'static str> {
    v.get(key)
        .map(T::deserialize)
        .transpose()
        .map_err(|_| "invalid runner field")
}

impl TryFrom<Value> for RunnerSummary {
    type Error = &'static str;
    fn try_from(raw: Value) -> Result<Self, Self::Error> {
        use RunnerStatus as S;
        let bad = "inconsistent runner summary";
        let f = Fields::deserialize(&raw).map_err(|_| bad)?;
        let has = |k: &str| raw.get(k).is_some();
        if [
            "status",
            "kind",
            "property",
            "atom",
            "raised",
            "runner_stop",
            "lasso",
            "checkpoint",
            "keep_call_stack",
            "mode",
            "trace_rebuild",
            "trace_rebuild_detail",
            "widest_level",
            "distinct_per_s",
            "generated_per_s",
            "queue",
            "dfid",
        ]
        .iter()
        .any(|k| has(k) && raw[k].is_null())
        {
            return Err(bad);
        }
        let totals = [
            "generated_all",
            "distinct",
            "depth",
            "dfid",
            "init_generated",
        ]
        .iter()
        .any(|k| has(k))
        .then(|| RunnerTotals::deserialize(&raw))
        .transpose()
        .map_err(|_| bad)?;
        let simulation = field::<Simulation>(&raw, "simulation")?
            .map(|s| {
                Ok((
                    s,
                    raw["init"].as_u64().ok_or(bad)?,
                    raw["seconds"].as_f64().ok_or(bad)?,
                ))
            })
            .transpose()?;
        if totals.is_some() && simulation.is_some()
            || f.mode.as_deref() == Some("simulate") && simulation.is_none()
            || has("trace") && !raw["trace"].is_array()
            || has("counterexample")
                && (!raw["counterexample"]["stem"].is_array()
                    || !raw["counterexample"]["cycle"].is_array())
        {
            return Err(bad);
        }
        let cutoff = cutoff(&raw)?;
        let violation = field(&raw, "violation")?;
        let replay = field(&raw, "replay")?;
        let cleared = match f.keep_call_stack.as_deref() {
            None => false,
            Some("cleared") => true,
            _ => return Err(bad),
        };
        let rebuild = match (
            f.trace_rebuild.as_deref(),
            f.trace_rebuild_detail.as_deref(),
        ) {
            (None, None) => None,
            (Some("error"), Some("null_successor")) => Some(TraceRebuild::NullSuccessor),
            (Some("error"), Some("recovered_null")) => Some(TraceRebuild::RecoveredNull),
            (Some("unknown"), None) => Some(TraceRebuild::Unknown),
            (Some("too_many_next_states"), None) => Some(TraceRebuild::TooManyNextStates),
            (Some(k), None) => Some(TraceRebuild::Raised(RaisedKind::from_wire(k).ok_or(bad)?)),
            _ => return Err(bad),
        };
        let failures = field::<Vec<Failure>>(&raw, "violations")?.unwrap_or_default();
        let init_error = field(&raw, "init_error")?;
        let tag = f.status;
        if tag != Some(StatusTag::Violations)
            && (!failures.is_empty()
                || init_error.is_some()
                || has("stopped_in_init")
                || has("successor_sites"))
            || tag != Some(StatusTag::LivenessViolated)
                && (f.lasso.is_some() || has("counterexample"))
            || tag != Some(StatusTag::InitAtomError) && f.atom.is_some()
            || !matches!(
                tag,
                Some(StatusTag::InitAtomError | StatusTag::PropertyError)
            ) && f.raised.is_some()
        {
            return Err(bad);
        }
        let status = if let Some(stop) = &f.runner_stop {
            if f.atom.is_some()
                || tag.is_some()
                || f.kind.is_some()
                || f.property.is_some()
                || has("violations")
            {
                return Err(bad);
            }
            let status = stop.resolve(violation.as_ref())?;
            if replay.is_some()
                && (!matches!(
                    status,
                    S::InvariantViolation(Invariant::EvalError {
                        raised_on: RaisedOn::Kept | RaisedOn::Unknown,
                        ..
                    })
                ) || cleared)
            {
                return Err(bad);
            }
            status
        } else {
            if totals.is_none() && simulation.is_none()
                || replay.is_some()
                || rebuild.is_some()
                || cleared && tag != Some(StatusTag::PropertyError)
            {
                return Err(bad);
            }
            match (tag, f.kind.as_deref(), f.property) {
                (None | Some(StatusTag::Ok), None, None)
                    if violation.is_none() && !has("trace") && cutoff.is_none() =>
                {
                    match simulation.as_ref() {
                        Some((s, ..)) if s.failing_trace.is_none() => S::Simulated,
                        None => S::Ok,
                        _ => return Err(bad),
                    }
                }
                (Some(StatusTag::Paused), None, None)
                    if totals.is_some()
                        && violation.is_none()
                        && !has("trace")
                        && cutoff.is_none() =>
                {
                    S::Paused(f.checkpoint.ok_or(bad)?.dir)
                }
                (Some(StatusTag::Violations), None, None)
                    if totals.is_some() && has("violations") =>
                {
                    if failures.is_empty() && init_error.is_none() {
                        return Err(bad);
                    }
                    let placed = failures.iter().any(|v| v.tlc_cutoff.is_some());
                    if placed
                        && (init_error.is_some()
                            || failures
                                .iter()
                                .filter(|v| v.tlc_cutoff == Some(CutoffPlacement::Stop))
                                .count()
                                != 1)
                    {
                        return Err(bad);
                    }
                    for v in &failures {
                        let stop = v.tlc_cutoff == Some(CutoffPlacement::Stop);
                        if placed != v.tlc_cutoff.is_some()
                            || stop != v.stopped_bfs.is_some()
                            || v.stopped_bfs.as_ref().is_some_and(|b| !b.consistent())
                            || !stop
                                && (v.stop_build.is_some()
                                    || v.stop_state.is_some()
                                    || v.replay.is_some()
                                    || v.stop_pruned.is_some()
                                    || v.stop_trace.is_some()
                                    || v.stop_deadlock.is_some())
                            || v.raised_on.is_some_and(|r| {
                                r != RaisedOn::Pruned || v.kind != FailureKind::Evaluation
                            })
                            || matches!(v.kind, FailureKind::Invariant | FailureKind::Evaluation)
                                && v.name.is_none()
                            || v.kind == FailureKind::Deadlock && v.name.is_some()
                        {
                            return Err(bad);
                        }
                        if v.kind == FailureKind::EncodingOverflow && v.name.is_none() {
                            if let Some(d) = &v.violation {
                                d.fault()?;
                            }
                            if let Some(build) = &v.stop_build {
                                build.violation.fault()?;
                            }
                        } else if v.stop_build.is_some() {
                            return Err(bad);
                        }
                    }
                    S::Continued
                }
                (Some(StatusTag::PropertyViolated), Some("action"), Some(n)) => {
                    S::PropertyViolated(Property::Action, n)
                }
                (Some(StatusTag::PropertyViolated), Some("initial"), Some(n)) => {
                    S::PropertyViolated(Property::Initial, n)
                }
                (Some(StatusTag::SafetyTemporalViolated), Some("safety_temporal"), Some(n)) => {
                    S::PropertyViolated(Property::SafetyTemporal, n)
                }
                (Some(StatusTag::LivenessViolated), Some("temporal"), Some(n)) => {
                    S::Temporal(n, f.lasso.ok_or(bad)?)
                }
                (Some(StatusTag::PropertyError), Some("atom"), Some(n)) => {
                    S::PropertyError(PropertyError::Atom, n, f.raised.ok_or(bad)?)
                }
                (Some(StatusTag::PropertyError), Some("action"), Some(n)) => {
                    S::PropertyError(PropertyError::Action, n, f.raised.ok_or(bad)?)
                }
                (Some(StatusTag::InitAtomError), k, n) => S::InitAtom(
                    f.atom.ok_or(bad)?,
                    match (k, n) {
                        (None, None) => None,
                        (Some("invariant"), Some(n)) => Some(Initial::Invariant(n)),
                        (Some("initial"), Some(n)) => Some(Initial::Property(n)),
                        _ => return Err(bad),
                    },
                    f.raised,
                ),
                _ => return Err(bad),
            }
        };
        let then_deadlocked = field(&raw, "then_deadlocked")?.unwrap_or(false);
        if then_deadlocked && !status.can_precede_deadlock() {
            return Err(bad);
        }
        Ok(Self {
            decoded: Decoded {
                status,
                totals,
                simulation,
                stop: f.runner_stop,
                violation,
                replay,
                cleared,
                rebuild,
                cutoff,
                failures,
                init_error,
                stopped_in_init: field(&raw, "stopped_in_init")?.unwrap_or(false),
                successor_sites: field(&raw, "successor_sites")?.unwrap_or_default(),
                stack_prints: field(&raw, "stack_prints")?.unwrap_or_default(),
                recovery_regs: field(&raw, "recovery_regs")?,
                then_deadlocked,
            },
            raw,
        })
    }
}

impl RunnerTotals {
    /// Attaches model metadata and backend measurements to the search counts
    pub fn record(self, spec: &str, mode: &str, state_bytes: usize, extra: Value) -> Value {
        let mut v = serde_json::to_value(self).expect("serializable search counters");
        v["spec"] = spec.into();
        v["mode"] = mode.into();
        v["generated_model"] = true.into();
        v["state_bytes"] = state_bytes.into();
        v["extra"] = extra;
        v
    }
}
impl PropertyStatus {
    /// Appends the property fields to a search or simulation record
    pub fn attach(self, record: &mut Value) {
        let mut fields = serde_json::to_value(&self).expect("serializable property");
        if let Self::PropertyError { kind, property, .. } = self {
            let label = match kind {
                PropertyError::Action => ViolationKind::ActionError,
                PropertyError::Atom => ViolationKind::AtomError,
            };
            fields["violation"] = serde_json::to_value(ViolationDetail {
                kind: label,
                name: Some(property),
                site: None,
                raised: None,
                stage: None,
            })
            .expect("serializable failure");
        }
        if let (Value::Object(out), Value::Object(fields)) = (record, fields) {
            out.extend(fields);
        }
    }
    /// Status fields for an action property
    pub fn record(self) -> Value {
        let mut v = Value::Object(Map::new());
        self.attach(&mut v);
        v
    }
    /// Whether a recount stopped at a property before the original failure
    pub fn placed_failure(record: &Value) -> bool {
        matches!(
            Self::deserialize(record),
            Ok(Self::PropertyViolated { .. } | Self::PropertyError { .. })
        )
    }

    /// Property whose failure must agree on a recount
    pub fn action(record: &Value) -> Option<(bool, String)> {
        match Self::deserialize(record).ok()? {
            Self::PropertyViolated {
                kind: Property::Action,
                property,
            } => Some((false, property)),
            Self::PropertyError {
                kind: PropertyError::Action,
                property,
                ..
            } => Some((true, property)),
            Self::Ok
            | Self::InitAtomError { .. }
            | Self::SafetyTemporalViolated { .. }
            | Self::LivenessViolated { .. }
            | Self::PropertyViolated { .. }
            | Self::PropertyError { .. } => None,
        }
    }
}

/// Class of temporal lasso
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Temporal {
    Temporal,
}

/// Why a check gave no answer, independent of diagnostic wording
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StopDisposition {
    /// This backend cannot execute the model
    Unsupported,
    /// The search cannot establish TLC's result
    Unsettled,
    /// Initial state packing failed
    InitEncoding,
    /// An unexpected tool or protocol failure
    Fault,
}

/// Random seed in native or TLC notation
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Seed {
    /// Unsigned model seed
    Native(u64),
    /// Signed TLC seed
    Tlc(i64),
}

/// Reads partial counts without decoding a search that is still in progress
pub fn cutoff(raw: &Value) -> Result<Option<Result<StoppedBfs, NonEmpty>>, &'static str> {
    match (
        field::<StoppedBfs>(raw, "stopped_bfs")?,
        field(raw, "stopped_bfs_unknown")?,
    ) {
        (None, None) => Ok(None),
        (Some(t), None) if t.consistent() => Ok(Some(Ok(t))),
        (None, Some(why)) => Ok(Some(Err(why))),
        _ => Err("invalid cutoff"),
    }
}

/// Counts saved at the end of a complete level
#[derive(Debug, Serialize, Deserialize)]
pub struct CheckpointTotals {
    /// Older manifests omitted this count
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub init: Option<u64>,
    /// Generated states before constraints
    pub generated_all: u64,
    /// Generated states after constraints
    pub generated_in_model: u64,
    /// Visited states
    pub distinct: u64,
    /// Last completed depth
    pub depth: u64,
    /// Largest frontier
    pub widest_level: u64,
}

fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

/// Interned state arena saved with a checkpoint
#[derive(Debug, Serialize, Deserialize)]
pub struct Arena {
    /// Arena file name
    pub name: NonEmpty,
    /// Size in bytes
    pub bytes: u64,
    /// Hexadecimal checksum
    pub fnv: NonEmpty,
}

/// Checkpoint body covered by the checksum, with storage-specific segment descriptions
#[derive(Debug, Serialize, Deserialize)]
pub struct CheckpointManifest {
    /// File format identifier
    pub format: String,
    /// Segment format version
    pub version: u64,
    /// Monotone save number
    pub seq: u64,
    /// Directory of committed data
    pub data: NonEmpty,
    /// Search storage mode
    pub mode: Option<String>,
    /// Model and search identity
    pub identity: Value,
    /// Search counters
    pub totals: CheckpointTotals,
    /// Segments parsed by the storage implementation
    pub visited: Vec<Value>,
    /// Frontier entry parsed by the storage implementation
    pub frontier: Value,
    /// Whole milliseconds for deterministic checksum comparison
    #[serde(default)]
    pub milliseconds: u64,
    /// Arena for interned states
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub intern: Option<Arena>,
}

/// Additional fields of a search which retained all failures
#[derive(Debug, Serialize)]
pub struct Continued {
    /// Reported failures in TLC order
    pub violations: Vec<Failure>,
    /// Overflow sites encountered by the search
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub successor_sites: Vec<Option<u64>>,
    /// Error in a later initial branch
    #[serde(skip_serializing_if = "Option::is_none")]
    pub init_error: Option<String>,
    /// The search stopped during Init
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub stopped_in_init: bool,
}
impl Continued {
    /// Selects the terminal tag from the observed failures
    pub fn attach(self, out: &mut Value) -> serde_json::Result<()> {
        out["status"] =
            serde_json::to_value(if self.violations.is_empty() && self.init_error.is_none() {
                StatusTag::Ok
            } else {
                StatusTag::Violations
            })?;
        if let (Value::Object(out), Value::Object(fields)) = (out, serde_json::to_value(self)?) {
            out.extend(fields);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn native_and_serialized_records_preserve_original_failure_and_replay() {
        let record = json!({"runner_stop":RunnerStop::checker(Cause::Invariant(Invariant::EvalError{name:NonEmpty::try_from(String::from("Good")).unwrap(),raised_on:RaisedOn::Kept}),0),
            "replay": Replay::Raised{check:ReplayCheck::Next, kind:Some(RaisedKind::Module), name:None,state:None},
            "trace":[{"state":1}],"extra":{"threads":2}});
        let native = RunnerSummary::try_from(record.clone()).unwrap();
        let wire: RunnerSummary =
            serde_json::from_str(&serde_json::to_string(&native).unwrap()).unwrap();
        assert_eq!(wire.record(), &record);
        assert!(
            matches!(&wire.status, RunnerStatus::InvariantViolation(Invariant::EvalError{name,raised_on:RaisedOn::Kept}) if name.as_str()=="Good")
        );
        assert!(matches!(
            wire.replay,
            Some(Replay::Raised {
                check: ReplayCheck::Next,
                kind: Some(RaisedKind::Module),
                ..
            })
        ));
        assert_eq!(wire.exit_code(), 1);
    }

    #[test]
    fn continued_stops_allow_an_unnamed_action_but_require_consistent_evidence() {
        let mut record = json!({"init":1,"init_generated":1,"generated_all":2,"distinct":2,"depth":2,"seconds":0.1,
            "status":"violations","violations":[{"kind":"encoding_overflow","states":1,"depth":2,
            "tlc_cutoff":"stop","stopped_bfs":{"depth":2,"generated":2,"distinct":2,"queue":1}}]});
        assert!(matches!(
            RunnerSummary::try_from(record.clone()).unwrap().status,
            RunnerStatus::Continued
        ));
        for extra in [
            json!({"kind":"deadlock","stop_build":{"violation":{"kind":"encoding overflow"}}}),
            json!({"stop_build":{"violation":{"kind":"evaluation error"}}}),
            json!({"stopped_bfs":{"depth":2,"generated":2,"distinct":2,"queue":1,"init_generated":1}}),
        ] {
            let mut bad = record.clone();
            bad["violations"][0]
                .as_object_mut()
                .unwrap()
                .extend(extra.as_object().unwrap().clone());
            assert!(RunnerSummary::try_from(bad).is_err(), "{extra}");
        }
        record["violations"]
            .as_array_mut()
            .unwrap()
            .push(Value::Null);
        for extra in [
            json!({"stop_state":{}}),
            json!({"replay":{"outcome":"quiet"}}),
        ] {
            let mut other = json!({"kind":"deadlock","depth":2,"states":1,"tlc_cutoff":"before"});
            other
                .as_object_mut()
                .unwrap()
                .extend(extra.as_object().unwrap().clone());
            record["violations"][1] = other;
            assert!(RunnerSummary::try_from(record.clone()).is_err(), "{extra}");
        }
    }

    #[test]
    fn inconsistent_records_never_reach_a_verdict() {
        let counts = json!({"init":1,"init_generated":1,"generated_all":2,"distinct":2,"depth":2,"seconds":0.1});
        for extra in [
            json!({"status":"ok","then_deadlocked":true}),
            json!({"runner_stop":RunnerStop::bits(ERR_DEADLOCK),"then_deadlocked":true}),
            json!({"status":"paused","checkpoint":{"dir":" "}}),
            json!({"status":"ok","runner_stop":RunnerStop::bits(ERR_DEADLOCK)}),
            json!({"runner_stop":{"kind":"init_view_error","atom":"X"}}),
            json!({"runner_stop":RunnerStop::bits(ERR_ENCODING),"violation":{"kind":"encoding overflow","raised":"module"}}),
            json!({"runner_stop":RunnerStop::bits(ERR_ENCODING),"violation":{"kind":"evaluation error","stage":"next"}}),
            json!({"status":"violations","violations":[{"kind":"deadlock","depth":1,"states":1,"tlc_cutoff":"stop"}]}),
            json!({"runner_stop":RunnerStop::bits(ERR_DEADLOCK),"replay":{"outcome":"quiet"}}),
        ] {
            let mut raw = counts.clone();
            raw.as_object_mut()
                .unwrap()
                .extend(extra.as_object().unwrap().clone());
            assert!(RunnerSummary::try_from(raw).is_err(), "{extra}");
        }
    }
}
