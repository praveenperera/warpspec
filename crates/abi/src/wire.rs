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
    crate::CapacityKind,
    crate::TemporalFailureKind,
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
        // never let a flat summary override or downgrade a versioned claim
        if has("version") || has("outcome") {
            return Err(bad);
        }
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

/// Versioned evidence a compiled search hands to replay, not a public report
///
/// Only [`ExitClaim`] admits an outcome. Native producers use [`ExitClaim::new`];
/// readers use [`ExitClaim::decode`] with the requested mode. Replay still has to
/// check model-specific facts (slot contents, check identities and acceptance)
pub mod claim {
    use super::NonEmpty;
    use crate::check_order::{
        CheckMode, Fate, InitBatch, InitStep, InvariantScan, ParentStep, StepRole, SuccStep,
    };
    use crate::finalization::{SearchCounts, StopCounts};
    use crate::{
        CapacityKind, DeadlockAfterError, ExpandedState, InvariantSite, RaisedKind,
        SearchContinuation, SiteRef, TemporalFailureKind, TraceFailure, classify_site,
        continuation_of,
    };
    use core::{fmt, num::NonZeroU64};
    use serde::de::{
        DeserializeSeed, IntoDeserializer, MapAccess, Visitor, value::MapAccessDeserializer,
    };
    use serde::{Deserialize, Deserializer, Serialize};
    use std::collections::{BTreeSet, HashMap, HashSet};
    use std::string::String;
    use std::vec::Vec;

    /// JSON claim schema, independent of the C model table version
    pub const VERSION: u64 = 1;

    /// Why a record cannot enter replay
    #[derive(Debug)]
    pub enum ClaimError {
        /// Incomplete JSON
        Truncated,
        /// A missing, duplicate, unknown or ill-typed field
        Malformed(serde_json::Error),
        /// The producer used a different claim schema
        Version(u64),
        /// The outcome or a check does not belong to the requested search
        WrongMode,
        /// The counts or their provenance cannot describe this exit
        Counts,
        /// The path, occurrence or fault does not identify a possible check
        Evidence,
        /// The cycle, its edges or its acceptance witnesses are incomplete
        Lasso,
        /// Walk counts disagree with how the simulation ended
        Simulation,
        /// No witnesses, unordered witnesses or a witness after a fatal check
        Continuation,
    }

    impl fmt::Display for ClaimError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::Malformed(e) => write!(f, "invalid search claim: {e}"),
                Self::Version(v) => write!(f, "unsupported search claim version {v}"),
                other => write!(f, "invalid search claim: {other:?}"),
            }
        }
    }

    impl core::error::Error for ClaimError {}

    // require named fields and string tags instead of Serde's positional
    // arrays and single-entry maps
    #[derive(Deserialize)]
    #[serde(bound(deserialize = "T: Deserialize<'de>"))]
    struct Named<T>(#[serde(deserialize_with = "object")] T);

    // a nested enum is read from Serde's buffer, which also accepts numeric
    // variant positions. Read discriminants as text before that conversion
    struct Tagged<A> {
        map: A,
        tag: bool,
    }

    impl<'de, A: MapAccess<'de>> MapAccess<'de> for Tagged<A> {
        type Error = A::Error;

        fn next_key_seed<K: DeserializeSeed<'de>>(
            &mut self,
            seed: K,
        ) -> Result<Option<K::Value>, A::Error> {
            let Some(key) = self.map.next_key::<String>()? else {
                return Ok(None);
            };
            self.tag = matches!(
                key.as_str(),
                "kind" | "provenance" | "phase" | "check" | "decision"
            );
            seed.deserialize(key.into_deserializer()).map(Some)
        }

        fn next_value_seed<V: DeserializeSeed<'de>>(
            &mut self,
            seed: V,
        ) -> Result<V::Value, A::Error> {
            if self.tag {
                seed.deserialize(self.map.next_value::<String>()?.into_deserializer())
            } else {
                self.map.next_value_seed(seed)
            }
        }
    }

    fn object<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<T, D::Error> {
        struct Fields<T>(core::marker::PhantomData<T>);

        impl<'de, T: Deserialize<'de>> Visitor<'de> for Fields<T> {
            type Value = T;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a claim object with named fields")
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<T, A::Error> {
                T::deserialize(MapAccessDeserializer::new(Tagged { map, tag: false }))
            }
        }
        d.deserialize_map(Fields(core::marker::PhantomData))
    }

    fn objects<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Vec<T>, D::Error> {
        Ok(Vec::<Named<T>>::deserialize(d)?
            .into_iter()
            .map(|item| item.0)
            .collect())
    }

    fn label<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<T, D::Error> {
        T::deserialize(String::deserialize(d)?.into_deserializer())
    }

    fn outcome_object<'de, D: Deserializer<'de>>(d: D) -> Result<Outcome, D::Error> {
        struct Fields;

        impl<'de> Visitor<'de> for Fields {
            type Value = Outcome;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a claim outcome object with named fields")
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Outcome, A::Error> {
                Outcome::deserialize(MapAccessDeserializer::new(Tagged { map, tag: false }))
            }
        }
        d.deserialize_map(Fields)
    }

    // inspects only the outer envelope version when v1 decode fails, rejecting duplicate
    // top-level keys and malformed JSON so future schema versions report ClaimError::Version
    struct VersionPeek(Option<u64>);

    impl<'de> Deserialize<'de> for VersionPeek {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct Peek;

            impl<'de> Visitor<'de> for Peek {
                type Value = VersionPeek;

                fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    f.write_str("a claim envelope object")
                }

                fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<VersionPeek, A::Error> {
                    let mut seen = BTreeSet::new();
                    let mut version = None;
                    while let Some(key) = map.next_key::<String>()? {
                        if !seen.insert(key.clone()) {
                            return Err(serde::de::Error::custom("duplicate field"));
                        }
                        if key == "version" {
                            version = Some(map.next_value::<u64>()?);
                        } else {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                    Ok(VersionPeek(version))
                }
            }
            d.deserialize_map(Peek)
        }
    }

    enum PeekVersion {
        Other(u64),
        Truncated,
        None,
    }

    fn peek_other_version(bytes: &[u8]) -> PeekVersion {
        match serde_json::from_slice::<VersionPeek>(bytes) {
            Ok(VersionPeek(Some(v))) if v != VERSION => PeekVersion::Other(v),
            Ok(_) => PeekVersion::None,
            Err(e) if e.is_eof() => PeekVersion::Truncated,
            Err(_) => PeekVersion::None,
        }
    }

    /// A claim bound to one search mode, with no mutable access to the evidence
    #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
    pub struct ExitClaim(Record);

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Record {
        version: u64,
        #[serde(deserialize_with = "label")]
        mode: CheckMode,
        #[serde(
            serialize_with = "Outcome::serialize",
            deserialize_with = "outcome_object"
        )]
        outcome: Outcome,
    }

    impl TryFrom<Named<Record>> for ExitClaim {
        type Error = ClaimError;

        fn try_from(Named(record): Named<Record>) -> Result<Self, ClaimError> {
            if record.version != VERSION {
                return Err(ClaimError::Version(record.version));
            }
            record.outcome.admit(record.mode)?;
            Ok(Self(record))
        }
    }

    impl ExitClaim {
        /// Admits native evidence through the same boundary as serialized input
        pub fn new(mode: CheckMode, outcome: Outcome) -> Result<Self, ClaimError> {
            Self::try_from(Named(Record {
                version: VERSION,
                mode,
                outcome,
            }))
        }

        /// Reads exactly one JSON record for the requested search
        pub fn decode(bytes: &[u8], expected: CheckMode) -> Result<Self, ClaimError> {
            let Named(record): Named<Record> = match serde_json::from_slice(bytes) {
                Ok(record) => record,
                Err(e) if e.is_eof() => return Err(ClaimError::Truncated),
                Err(e) => match peek_other_version(bytes) {
                    PeekVersion::Other(version) => return Err(ClaimError::Version(version)),
                    PeekVersion::Truncated => return Err(ClaimError::Truncated),
                    PeekVersion::None => return Err(ClaimError::Malformed(e)),
                },
            };
            if record.version != VERSION {
                return Err(ClaimError::Version(record.version));
            }
            if record.mode != expected {
                return Err(ClaimError::WrongMode);
            }
            record.outcome.admit(record.mode)?;
            Ok(Self(record))
        }

        /// The mode whose check order governs replay
        pub fn mode(&self) -> CheckMode {
            self.0.mode
        }

        /// The admitted exit and its evidence
        pub fn outcome(&self) -> &Outcome {
            &self.0.outcome
        }

        /// Transfers ownership of the admitted evidence to replay
        pub fn into_outcome(self) -> Outcome {
            self.0.outcome
        }

        /// Inputs to [`crate::finalization::Totals::of_stop`], never a substitute for it
        pub fn counts(&self) -> StopCounts {
            match self.outcome().counts() {
                Counts::Exact { totals } => StopCounts::AtStop(totals),
                Counts::LevelStart { progress } => StopCounts::LevelStart(progress),
                Counts::Unavailable {} => StopCounts::NotCounted,
            }
        }
    }

    /// A count's source is part of its shape: changing a tag cannot promote progress
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "provenance", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Counts {
        /// Counted to TLC's stop point
        Exact {
            #[serde(deserialize_with = "object")]
            totals: SearchCounts,
        },
        /// Diagnostic counters before expanding the failing level
        LevelStart {
            #[serde(deserialize_with = "object")]
            progress: SearchCounts,
        },
        /// No search counters, including exits before the search began
        Unavailable {},
    }

    /// What settled the run before Init
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Startup {
        /// ASSUME failed or raised
        Assumption { message: NonEmpty },
        /// TLC rejected the specification
        SpecError { message: NonEmpty },
        /// TLC rejected a temporal formula
        TemporalError {
            property: NonEmpty,
            #[serde(deserialize_with = "label")]
            failure: TemporalFailureKind,
        },
    }

    /// Why the engine stopped without a TLC answer
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Stop {
        /// A search buffer filled
        Capacity {
            #[serde(deserialize_with = "label")]
            limit: CapacityKind,
        },
        /// A value exceeded the compiled layout
        Encoding { site: NonZeroU64 },
        /// The engine failed
        Internal { message: NonEmpty },
        /// The engine cannot establish the result
        Refusal { reason: NonEmpty },
    }

    /// A check in its own ordered list, not identified by display name alone
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Check {
        /// Zero-based configuration or atom index
        pub index: u32,
        /// Name as resolved at startup
        pub name: NonEmpty,
    }

    /// A particular evaluation error, never an encoding overflow
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Fault {
        /// Overflow site (`0` for a pipeline evaluation error with no site table, a 1-based table
        /// index, `GENERATED_SITE` on post-generation successor checks, or `COMPOSED_SITE` on
        /// action-level evaluation)
        pub site: u64,
        /// TLC exception class
        #[serde(deserialize_with = "label")]
        pub raised: RaisedKind,
    }

    /// How a predicate failed
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "decision", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Predicate {
        /// Returned FALSE
        Violated {},
        /// Evaluation did not return a Boolean
        Raised {
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
    }

    /// One real build, including the position within a repeated slot
    #[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Occurrence {
        /// Zero-based action slot
        pub slot: u32,
        /// Family cursor immediately before the build, empty for a scalar slot
        pub cursor: Vec<u64>,
        /// Zero-based copy within the multiplicity of that build
        pub copy: u32,
    }

    /// An initial state in Init enumeration order, before deduplication
    #[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Initial {
        /// Zero-based Init occurrence
        pub ordinal: u64,
        /// State words in model layout order
        pub state: Vec<u64>,
    }

    /// One generated successor, even when pruned or seen
    #[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Step {
        /// Which build produced this state
        #[serde(deserialize_with = "object")]
        pub occurrence: Occurrence,
        /// State words in model layout order
        pub state: Vec<u64>,
    }

    /// The path through the expanded parent, excluding any failing successor
    #[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Path {
        /// First state of the path
        #[serde(deserialize_with = "object")]
        pub initial: Initial,
        /// Real transitions in order, empty when expanding an initial state
        #[serde(deserialize_with = "objects")]
        pub steps: Vec<Step>,
    }

    /// A failure at one step of the initial state walk
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "check", rename_all = "snake_case", deny_unknown_fields)]
    pub enum InitialCheck {
        /// State constraint raised
        Constraint {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// Fingerprinting raised
        View {
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// An initial liveness atom raised
        Atom {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// A state invariant failed
        Invariant {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "label")]
            fate: Fate,
            #[serde(deserialize_with = "object")]
            predicate: Predicate,
        },
        /// An initial property failed
        Property {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "label")]
            fate: Fate,
            #[serde(deserialize_with = "object")]
            predicate: Predicate,
        },
    }

    /// A failure at one step of the successor walk
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "check", rename_all = "snake_case", deny_unknown_fields)]
    pub enum SuccessorCheck {
        /// State constraint raised
        Constraint {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// Action constraint raised
        ActionConstraint {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// Fingerprinting raised
        View {
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// A state invariant failed
        Invariant {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "label")]
            fate: Fate,
            #[serde(deserialize_with = "object")]
            predicate: Predicate,
        },
        /// An implied action failed
        ActionProperty {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "label")]
            fate: Fate,
            #[serde(deserialize_with = "object")]
            predicate: Predicate,
        },
    }

    /// An ordered failure carries precisely the states available at its check
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "phase", rename_all = "snake_case", deny_unknown_fields)]
    pub enum OrderedFailure {
        /// Init raised before producing the indicated state
        Init {
            ordinal: u64,
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// Init left a state variable unassigned on the indicated state
        InitIncomplete { ordinal: u64 },
        /// A check on an initial state
        Initial {
            #[serde(deserialize_with = "object")]
            initial: Initial,
            #[serde(deserialize_with = "object")]
            failure: InitialCheck,
        },
        /// Next raised before producing a successor
        Next {
            #[serde(deserialize_with = "object")]
            path: Path,
            #[serde(deserialize_with = "object")]
            occurrence: Occurrence,
            #[serde(deserialize_with = "object")]
            fault: Fault,
            #[serde(deserialize_with = "label")]
            deadlock: DeadlockAfterError,
        },
        /// Next produced a successor that left a state variable unassigned
        SuccessorUnassigned {
            #[serde(deserialize_with = "object")]
            path: Path,
            #[serde(deserialize_with = "object")]
            occurrence: Occurrence,
        },
        /// A check on a generated successor
        Successor {
            #[serde(deserialize_with = "object")]
            path: Path,
            #[serde(deserialize_with = "object")]
            successor: Step,
            #[serde(deserialize_with = "object")]
            failure: SuccessorCheck,
        },
        /// No successor was generated
        Deadlock {
            #[serde(deserialize_with = "object")]
            path: Path,
        },
        /// A liveness atom raised while checking the parent's outgoing edges
        TemporalNext {
            #[serde(deserialize_with = "object")]
            path: Path,
            #[serde(deserialize_with = "object")]
            edge: Edge,
            #[serde(deserialize_with = "object")]
            atom: Check,
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
    }

    /// An actual transition, even a self-loop, or the implicit stuttering edge
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Edge {
        /// A call of Next
        Real {
            #[serde(deserialize_with = "object")]
            occurrence: Occurrence,
        },
        /// No call of Next
        Stutter {},
    }

    /// One product node with its outgoing edge, including the closing edge
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Node {
        /// State words in model layout order
        pub state: Vec<u64>,
        /// Tableau node at this occurrence
        pub tableau: u32,
        /// Goes to the next node, or back to the closing index for the last node
        #[serde(deserialize_with = "object")]
        pub edge: Edge,
    }

    /// Evidence for every acceptance set in tableau order
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Acceptance {
        /// The tableau has no acceptance sets
        Unconditional {},
        /// One zero-based node index in the cycle per set
        Sets { witnesses: Vec<u64> },
    }

    /// A temporal counterexample, without a duplicate copy of the closing state
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Lasso {
        /// Temporal property in configuration order
        #[serde(deserialize_with = "object")]
        pub property: Check,
        /// Zero-based Init occurrence of the first node
        pub initial: u64,
        /// Stem followed by one complete turn of the cycle
        #[serde(deserialize_with = "objects")]
        pub nodes: Vec<Node>,
        /// First cycle node and target of the closing edge
        pub close_to: u64,
        /// Acceptance witnesses on this turn
        #[serde(deserialize_with = "object")]
        pub acceptance: Acceptance,
    }

    /// The result of random walks, distinct from an exhaustive success
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum WalkEnd {
        /// All requested walks completed
        Completed {},
        /// The next walk failed an ordered check
        Failure {
            #[serde(deserialize_with = "object")]
            failure: OrderedFailure,
        },
        /// The next walk showed a temporal violation
        Lasso {
            #[serde(deserialize_with = "object")]
            lasso: Lasso,
        },
    }

    /// One witness in a continued run
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Witness {
        /// Zero-based check event in encounter order across the search
        pub ordinal: u64,
        /// The check that failed at that event
        #[serde(deserialize_with = "object")]
        pub failure: OrderedFailure,
    }

    /// Mutually exclusive terminal records; no default or implicit success
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        remote = "Self",
        tag = "kind",
        rename_all = "snake_case",
        deny_unknown_fields
    )]
    pub enum Outcome {
        /// Startup settled the check before any search
        SettledStartup {
            #[serde(deserialize_with = "object")]
            result: Startup,
        },
        /// The search completed and all checks passed
        Success {
            #[serde(deserialize_with = "object")]
            counts: Counts,
        },
        /// The first failing check in TLC order
        OrderedFailure {
            #[serde(deserialize_with = "object")]
            counts: Counts,
            #[serde(deserialize_with = "object")]
            failure: OrderedFailure,
        },
        /// An accepting cycle
        Lasso {
            #[serde(deserialize_with = "object")]
            counts: Counts,
            #[serde(deserialize_with = "object")]
            lasso: Lasso,
        },
        /// Random walks with the failing walk, if any, at zero-based index `completed`
        Simulation {
            seed: u64,
            requested: NonZeroU64,
            completed: u64,
            generated: u64,
            #[serde(deserialize_with = "object")]
            end: WalkEnd,
        },
        /// Failures from a run that passed over nonfatal checks
        Continuation {
            #[serde(deserialize_with = "object")]
            counts: Counts,
            #[serde(deserialize_with = "objects")]
            witnesses: Vec<Witness>,
        },
        /// A committed checkpoint, not a completed search
        Pause {
            dir: NonEmpty,
            sequence: NonZeroU64,
            #[serde(deserialize_with = "object")]
            counts: Counts,
        },
        /// A diagnostic only, with no verdict or failure witness
        Stop {
            #[serde(deserialize_with = "object")]
            reason: Stop,
            #[serde(deserialize_with = "object")]
            counts: Counts,
        },
    }

    impl Counts {
        // `Counts::Exact` assumes compiled search declines/stops rather than emitting exact
        // totals for a stateful `TLCSet` Pass-2 `doInit` divergence where Pass 1's fingerprint
        // set holds more distinct states than Pass 2 generated
        fn admit(self, mode: CheckMode) -> Result<(), ClaimError> {
            let c = match self {
                Self::Unavailable {} => return Ok(()),
                Self::Exact { totals } => totals,
                Self::LevelStart { progress } => progress,
            };
            if c.initial > c.generated
                || c.distinct > c.generated
                || c.queue > c.distinct
                || (mode == CheckMode::Dfid && c.queue != 0)
                || (c.generated > 0 && c.initial == 0)
                || (c.distinct == 0 && c.generated > c.initial)
                || (c.distinct > c.initial && c.diameter < 2)
                || c.diameter == 0
                || c.diameter > crate::finalization::reporting_diameter(c.distinct)
                || c.diameter - 1 > c.generated - c.initial
            {
                return Err(ClaimError::Counts);
            }
            Ok(())
        }

        // In BFS / Continue, doInit enqueues every kept initial state before its checks run and
        // dequeues zero states before stopping on an Init-phase failure
        fn admit_init_stop_shape(c: SearchCounts, mode: CheckMode) -> Result<(), ClaimError> {
            if c.generated != c.initial
                || c.diameter != 1
                || (mode != CheckMode::Dfid && c.queue != c.distinct)
            {
                return Err(ClaimError::Counts);
            }
            Ok(())
        }

        fn admit_exact_post_init(
            c: SearchCounts,
            path: &Path,
            min_succ: Option<u64>,
        ) -> Result<(), ClaimError> {
            let steps = path.steps.len() as u64;
            let path_states = steps.checked_add(1);
            if c.initial == 0
                || path.initial.ordinal >= c.initial
                || min_succ.is_none_or(|m| c.generated - c.initial < m)
                || path_states
                    .is_none_or(|n| c.distinct < n || c.diameter < n || c.queue > c.distinct - n)
            {
                return Err(ClaimError::Counts);
            }
            Ok(())
        }

        fn admit_level_post_init(
            c: SearchCounts,
            mode: CheckMode,
            path: &Path,
        ) -> Result<(), ClaimError> {
            let steps = path.steps.len() as u64;
            let path_states = steps.checked_add(1);
            if c.initial == 0
                || path.initial.ordinal >= c.initial
                || c.generated - c.initial < steps
                || path_states.is_none_or(|n| c.distinct < n || c.diameter < n)
                || (mode != CheckMode::Dfid && (c.queue == 0 || c.queue > c.distinct - steps))
            {
                return Err(ClaimError::Counts);
            }
            Ok(())
        }

        fn admit_failure(
            self,
            mode: CheckMode,
            failure: &OrderedFailure,
            ends_search: bool,
        ) -> Result<(), ClaimError> {
            match (self, failure) {
                (Self::Unavailable {}, _) => Ok(()),
                (Self::Exact { totals: c }, OrderedFailure::Init { ordinal, .. }) => {
                    Self::admit_init_stop_shape(c, mode)?;
                    let ok = match mode.init_batch() {
                        InitBatch::Whole => c.initial == 0,
                        InitBatch::Streamed => c.initial == *ordinal && c.distinct <= *ordinal,
                    };
                    if !ok {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::LevelStart { progress: c }, OrderedFailure::Init { ordinal, .. }) => {
                    Self::admit_init_stop_shape(c, mode)?;
                    let ok = match mode.init_batch() {
                        InitBatch::Whole => c.initial == 0,
                        InitBatch::Streamed => c.initial <= *ordinal && c.distinct <= *ordinal,
                    };
                    if !ok {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::Exact { totals: c }, OrderedFailure::InitIncomplete { ordinal }) => {
                    Self::admit_init_stop_shape(c, mode)?;
                    let ok = match mode.init_batch() {
                        InitBatch::Whole => {
                            ordinal.checked_add(1).is_some_and(|n| c.initial >= n)
                                && c.distinct <= *ordinal
                        }
                        InitBatch::Streamed => {
                            ordinal.checked_add(1) == Some(c.initial) && c.distinct <= *ordinal
                        }
                    };
                    if !ok {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::LevelStart { progress: c }, OrderedFailure::InitIncomplete { ordinal }) => {
                    Self::admit_init_stop_shape(c, mode)?;
                    let ok = match mode.init_batch() {
                        InitBatch::Whole => c.initial == 0,
                        InitBatch::Streamed => c.initial <= *ordinal && c.distinct <= *ordinal,
                    };
                    if !ok {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::Exact { totals: c }, OrderedFailure::Initial { initial, failure }) => {
                    let proves_seen = failure.proves_seen();
                    if c.initial == 0
                        || initial.ordinal >= c.initial
                        || (proves_seen && c.distinct == 0)
                    {
                        return Err(ClaimError::Counts);
                    }
                    if ends_search {
                        Self::admit_init_stop_shape(c, mode)?;
                        if !failure.triggers_init_replay(mode) {
                            if mode.init_batch() == InitBatch::Streamed
                                && initial.ordinal.checked_add(1) != Some(c.initial)
                            {
                                return Err(ClaimError::Counts);
                            }
                            let max_distinct = if proves_seen {
                                initial.ordinal + 1
                            } else {
                                initial.ordinal
                            };
                            if c.distinct > max_distinct {
                                return Err(ClaimError::Counts);
                            }
                        }
                    }
                    Ok(())
                }
                (
                    Self::LevelStart { progress: c },
                    OrderedFailure::Initial { initial, failure },
                ) => {
                    if ends_search {
                        Self::admit_init_stop_shape(c, mode)?;
                    }
                    // pre-Init level start (0/0/0/0/1) is valid during Init; once a batch or
                    // post-Init level boundary has recorded Init states, ordinal and distinct
                    // must agree while allowing batch distinct > ordinal + 1
                    if c.initial > 0
                        && (initial.ordinal >= c.initial
                            || (failure.proves_seen() && c.distinct == 0))
                    {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::Exact { totals: c }, OrderedFailure::Successor { path, failure, .. }) => {
                    let steps = path.steps.len() as u64;
                    Self::admit_exact_post_init(c, path, steps.checked_add(1))?;
                    if failure.proves_new_distinct() {
                        // Worker.addElement checks invariants/implied actions before sEnqueue, so a
                        // search-ending kept successor is counted in distinct but never queued
                        if steps.checked_add(2).is_none_or(|n| {
                            c.distinct < n
                                || c.diameter < n
                                || (ends_search && c.queue > c.distinct - n)
                        }) {
                            return Err(ClaimError::Counts);
                        }
                    } else if c.distinct >= c.generated {
                        // A pruned, already-seen, or pre-insertion failing successor was counted
                        // in generated without adding a new distinct state
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::Exact { totals: c }, OrderedFailure::SuccessorUnassigned { path, .. }) => {
                    let steps = path.steps.len() as u64;
                    Self::admit_exact_post_init(c, path, steps.checked_add(1))?;
                    // Worker.addElement increments generated before checking allAssigned() and
                    // does not insert the incomplete successor into the fingerprint set
                    if c.distinct >= c.generated {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
                (Self::Exact { totals: c }, OrderedFailure::TemporalNext { path, edge, .. }) => {
                    let steps = path.steps.len() as u64;
                    let min_succ = match edge {
                        Edge::Real { .. } => steps.checked_add(1),
                        Edge::Stutter {} => Some(steps),
                    };
                    Self::admit_exact_post_init(c, path, min_succ)
                }
                (
                    Self::Exact { totals: c },
                    OrderedFailure::Next { path, .. } | OrderedFailure::Deadlock { path },
                ) => Self::admit_exact_post_init(c, path, Some(path.steps.len() as u64)),
                (
                    Self::LevelStart { progress: c },
                    OrderedFailure::Successor { path, .. }
                    | OrderedFailure::SuccessorUnassigned { path, .. }
                    | OrderedFailure::Next { path, .. }
                    | OrderedFailure::Deadlock { path }
                    | OrderedFailure::TemporalNext { path, .. },
                ) => Self::admit_level_post_init(c, mode, path),
            }
        }

        fn admit_lasso(self, lasso: &Lasso) -> Result<(), ClaimError> {
            match self {
                Self::Unavailable {} => Ok(()),
                Self::Exact { totals: c } | Self::LevelStart { progress: c } => {
                    if c.initial == 0 || c.distinct == 0 || lasso.initial >= c.initial {
                        return Err(ClaimError::Counts);
                    }
                    let has_real = lasso
                        .nodes
                        .iter()
                        .any(|n| matches!(n.edge, Edge::Real { .. }));
                    if matches!(self, Self::Exact { .. }) && has_real && c.generated <= c.initial {
                        return Err(ClaimError::Counts);
                    }
                    Ok(())
                }
            }
        }
    }

    impl OrderedFailure {
        fn is_init_phase(&self) -> bool {
            match self {
                Self::Init { .. } | Self::InitIncomplete { .. } | Self::Initial { .. } => true,
                Self::Next { .. }
                | Self::Successor { .. }
                | Self::SuccessorUnassigned { .. }
                | Self::Deadlock { .. }
                | Self::TemporalNext { .. } => false,
            }
        }
    }

    // warpspec refuses liveness under --dfid and --continue, and a standalone Lasso
    // under --continue would drop earlier continued failures
    const fn allows_liveness_checks(mode: CheckMode) -> bool {
        match mode {
            CheckMode::Bfs => true,
            CheckMode::Dfid
            | CheckMode::Continue
            | CheckMode::Simulate
            | CheckMode::Generate
            | CheckMode::Conform => false,
        }
    }

    // only exhaustive search modes have BFS level boundaries and frontier queues
    const fn allows_level_counts(mode: CheckMode) -> bool {
        match mode {
            CheckMode::Bfs | CheckMode::Dfid | CheckMode::Continue => true,
            CheckMode::Simulate | CheckMode::Generate | CheckMode::Conform => false,
        }
    }

    // post-error deadlock reporting occurs only in TLC's BFS workers
    const fn allows_deadlock_after_error(mode: CheckMode) -> bool {
        match mode {
            CheckMode::Bfs | CheckMode::Continue => true,
            CheckMode::Dfid | CheckMode::Simulate | CheckMode::Generate | CheckMode::Conform => {
                false
            }
        }
    }

    impl Outcome {
        fn counts(&self) -> Counts {
            match self {
                Self::SettledStartup { .. } | Self::Simulation { .. } => Counts::Unavailable {},
                Self::Success { counts }
                | Self::OrderedFailure { counts, .. }
                | Self::Lasso { counts, .. }
                | Self::Continuation { counts, .. }
                | Self::Pause { counts, .. }
                | Self::Stop { counts, .. } => *counts,
            }
        }

        fn admit(&self, mode: CheckMode) -> Result<(), ClaimError> {
            use CheckMode::{Bfs, Conform, Continue, Dfid, Generate, Simulate};
            let allowed = match (self, mode) {
                (_, Conform) => false,
                (
                    Self::SettledStartup { .. } | Self::Stop { .. },
                    Bfs | Dfid | Continue | Simulate | Generate,
                ) => true,
                (Self::Success { .. }, Bfs | Dfid | Continue) => true,
                (Self::OrderedFailure { .. }, Bfs | Dfid) => true,
                (Self::Lasso { .. }, _) => allows_liveness_checks(mode),
                (Self::Simulation { .. }, Simulate | Generate) => true,
                (Self::Continuation { .. }, Continue) => true,
                (Self::Pause { .. }, Bfs) => true,
                (
                    Self::Success { .. }
                    | Self::OrderedFailure { .. }
                    | Self::Simulation { .. }
                    | Self::Continuation { .. }
                    | Self::Pause { .. },
                    Bfs | Dfid | Continue | Simulate | Generate,
                ) => false,
            };
            if !allowed {
                return Err(ClaimError::WrongMode);
            }
            self.counts().admit(mode)?;
            let mut evidence = Evidence::default();
            match self {
                Self::SettledStartup { .. } => Ok(()),
                Self::Success {
                    counts: Counts::Exact { totals },
                } if totals.queue == 0 => Ok(()),
                Self::Pause {
                    counts: Counts::LevelStart { progress },
                    ..
                } if progress.queue >= 1 => Ok(()),
                Self::Success { .. } | Self::Pause { .. } => Err(ClaimError::Counts),
                Self::Stop { reason, counts } => {
                    match counts {
                        Counts::Unavailable {} => {}
                        Counts::LevelStart { .. } if allows_level_counts(mode) => {}
                        Counts::Exact { .. } | Counts::LevelStart { .. } => {
                            return Err(ClaimError::Counts);
                        }
                    }
                    match reason {
                        Stop::Capacity { .. } | Stop::Internal { .. } | Stop::Refusal { .. } => {
                            Ok(())
                        }
                        Stop::Encoding { site } => match classify_site(site.get()) {
                            SiteRef::Table(_)
                            | SiteRef::Fork
                            | SiteRef::Truncated
                            | SiteRef::None => Ok(()),
                            SiteRef::EvalError
                            | SiteRef::Generated
                            | SiteRef::Composed
                            | SiteRef::Incomplete => Err(ClaimError::Evidence),
                        },
                    }
                }
                Self::OrderedFailure { counts, failure } => {
                    evidence.failure(mode, failure)?;
                    counts.admit_failure(mode, failure, true)
                }
                Self::Lasso { counts, lasso } => {
                    evidence.lasso(lasso)?;
                    counts.admit_lasso(lasso)
                }
                Self::Simulation {
                    requested,
                    completed,
                    generated,
                    end,
                    ..
                } => {
                    match end {
                        WalkEnd::Completed {} => {}
                        WalkEnd::Failure { failure } => {
                            evidence.failure(mode, failure)?;
                        }
                        WalkEnd::Lasso { lasso } => evidence.lasso(lasso)?,
                    }
                    let in_init = matches!(
                        end,
                        WalkEnd::Failure {
                            failure: OrderedFailure::Init { .. }
                                | OrderedFailure::InitIncomplete { .. }
                                | OrderedFailure::Initial { .. }
                        }
                    );
                    let min_generated = match end {
                        WalkEnd::Completed {} => Some(1),
                        WalkEnd::Failure {
                            failure: OrderedFailure::Init { .. },
                        } => Some(0),
                        WalkEnd::Failure {
                            failure: OrderedFailure::InitIncomplete { ordinal },
                        } => ordinal.checked_add(1),
                        WalkEnd::Failure {
                            failure: OrderedFailure::Initial { initial, .. },
                        } => initial.ordinal.checked_add(1),
                        WalkEnd::Failure {
                            failure:
                                OrderedFailure::Next { path, .. }
                                | OrderedFailure::SuccessorUnassigned { path, .. }
                                | OrderedFailure::Deadlock { path }
                                | OrderedFailure::TemporalNext { path, .. },
                        } => path
                            .initial
                            .ordinal
                            .checked_add(1)
                            .and_then(|n| n.checked_add(path.steps.len() as u64)),
                        WalkEnd::Failure {
                            failure: OrderedFailure::Successor { path, .. },
                        } => path
                            .initial
                            .ordinal
                            .checked_add(2)
                            .and_then(|n| n.checked_add(path.steps.len() as u64)),
                        WalkEnd::Lasso { lasso } => {
                            let has_real = lasso
                                .nodes
                                .iter()
                                .any(|n| matches!(n.edge, Edge::Real { .. }));
                            lasso.initial.checked_add(if has_real { 2 } else { 1 })
                        }
                    };
                    let exact_zero_generated = matches!(
                        end,
                        WalkEnd::Failure {
                            failure: OrderedFailure::Init { .. }
                        }
                    );
                    if *completed > requested.get()
                        || (*completed == requested.get()) != matches!(end, WalkEnd::Completed {})
                        || in_init && *completed != 0
                        || (exact_zero_generated && *generated != 0)
                        || min_generated.is_none_or(|min| *generated < min)
                    {
                        return Err(ClaimError::Simulation);
                    }
                    Ok(())
                }
                Self::Continuation { counts, witnesses } => {
                    let (last, earlier) = witnesses.split_last().ok_or(ClaimError::Continuation)?;
                    let mut tracker = ContinuationTracker::new(mode);
                    for (w, next) in earlier.iter().zip(&witnesses[1..]) {
                        let cont = evidence.failure(mode, &w.failure)?;
                        tracker.record(&w.failure)?;
                        counts.admit_failure(mode, &w.failure, false)?;
                        if w.ordinal >= next.ordinal || cont == SearchContinuation::Ending {
                            return Err(ClaimError::Continuation);
                        }
                    }
                    let tail = evidence.failure(mode, &last.failure)?;
                    tracker.record(&last.failure)?;
                    let tail_ends = tail == SearchContinuation::Ending;
                    counts.admit_failure(mode, &last.failure, tail_ends)?;
                    let tail_triggers_init_replay = tail_ends
                        && matches!(
                            &last.failure,
                            OrderedFailure::Initial { failure, .. }
                                if failure.triggers_init_replay(mode)
                        );
                    tracker.admit_final_counts(*counts, tail, tail_triggers_init_replay)
                }
            }
        }
    }

    enum ContinuationPhase {
        Init(Option<LastInit>),
        PostInit,
    }

    struct LastInit {
        ordinal: u64,
        step_pos: Option<usize>,
        fate: Option<Fate>,
        inv_index: Option<u32>,
    }

    struct LastSucc<'a> {
        state: &'a [u64],
        step_pos: usize,
        fate: Option<Fate>,
        inv_index: Option<u32>,
    }

    // Single CheckMode-driven state machine enforcing witness ordering, canonical initial-state
    // identity, pruned-state non-expansion, and deadlock/successor prefix disjointness
    type PathKey<'a> = (u64, &'a [Step]);

    struct ContinuationTracker<'a> {
        mode: CheckMode,
        phase: ContinuationPhase,
        init_states: HashMap<u64, &'a [u64]>,
        pruned_init: HashSet<u64>,
        uninserted_init: HashSet<u64>,
        uninserted_succ: HashSet<(PathKey<'a>, &'a Occurrence)>,
        unexpandable_paths: HashSet<(u64, Vec<&'a Step>)>,
        expanded_paths: HashSet<(u64, Vec<&'a Step>)>,
        step_states: HashMap<(PathKey<'a>, &'a Occurrence), &'a [u64]>,
        last_succ: HashMap<(PathKey<'a>, &'a Occurrence), LastSucc<'a>>,
        paths_with_successor: HashSet<PathKey<'a>>,
        deadlocked_paths: HashSet<PathKey<'a>>,
    }

    impl<'a> ContinuationTracker<'a> {
        fn new(mode: CheckMode) -> Self {
            Self {
                mode,
                phase: ContinuationPhase::Init(None),
                init_states: HashMap::new(),
                pruned_init: HashSet::new(),
                uninserted_init: HashSet::new(),
                uninserted_succ: HashSet::new(),
                unexpandable_paths: HashSet::new(),
                expanded_paths: HashSet::new(),
                step_states: HashMap::new(),
                last_succ: HashMap::new(),
                paths_with_successor: HashSet::new(),
                deadlocked_paths: HashSet::new(),
            }
        }

        fn bind_initial(&mut self, initial: &'a Initial) -> Result<(), ClaimError> {
            match self.init_states.get(&initial.ordinal) {
                Some(&seen) if seen != initial.state.as_slice() => Err(ClaimError::Continuation),
                Some(_) => Ok(()),
                None => {
                    self.init_states
                        .insert(initial.ordinal, initial.state.as_slice());
                    Ok(())
                }
            }
        }

        fn bind_transition(
            &mut self,
            prefix: PathKey<'a>,
            occurrence: &'a Occurrence,
            state: &'a [u64],
        ) -> Result<(), ClaimError> {
            match self.step_states.get(&(prefix, occurrence)) {
                Some(&seen) if seen != state => Err(ClaimError::Continuation),
                Some(_) => Ok(()),
                None => {
                    self.step_states.insert((prefix, occurrence), state);
                    Ok(())
                }
            }
        }

        fn enter_post_init(&mut self, path: &'a Path) -> Result<(), ClaimError> {
            self.phase = ContinuationPhase::PostInit;
            self.bind_initial(&path.initial)?;
            if self.pruned_init.contains(&path.initial.ordinal) {
                return Err(ClaimError::Continuation);
            }
            // Any proper prefix of `path` produced a kept successor, so it cannot be deadlocked,
            // pruned, or seen; `path` itself was dequeued and expanded, so it cannot have been
            // pruned or seen through this path
            for (i, step) in path.steps.iter().enumerate() {
                let prefix = (path.initial.ordinal, &path.steps[..i]);
                if self.deadlocked_paths.contains(&prefix) {
                    return Err(ClaimError::Continuation);
                }
                self.paths_with_successor.insert(prefix);
                self.bind_transition(prefix, &step.occurrence, step.state.as_slice())?;
            }
            for len in 1..=path.steps.len() {
                let key = (
                    path.initial.ordinal,
                    path.steps[..len].iter().collect::<Vec<_>>(),
                );
                if self.unexpandable_paths.contains(&key) {
                    return Err(ClaimError::Continuation);
                }
                self.expanded_paths.insert(key);
            }
            Ok(())
        }

        fn mark_has_successor(&mut self, path: &'a Path) -> Result<(), ClaimError> {
            let key = (path.initial.ordinal, path.steps.as_slice());
            if self.deadlocked_paths.contains(&key) {
                return Err(ClaimError::Continuation);
            }
            self.paths_with_successor.insert(key);
            Ok(())
        }

        fn mark_deadlocked(&mut self, path: &'a Path) -> Result<(), ClaimError> {
            let key = (path.initial.ordinal, path.steps.as_slice());
            if self.paths_with_successor.contains(&key) {
                return Err(ClaimError::Continuation);
            }
            self.deadlocked_paths.insert(key);
            Ok(())
        }

        fn record(&mut self, failure: &'a OrderedFailure) -> Result<(), ClaimError> {
            if matches!(self.phase, ContinuationPhase::PostInit) && failure.is_init_phase() {
                return Err(ClaimError::Continuation);
            }
            match failure {
                OrderedFailure::Initial { initial, failure } => {
                    self.bind_initial(initial)?;
                    let step_pos = self
                        .mode
                        .init_order()
                        .iter()
                        .position(|s| *s == failure.step())
                        .ok_or(ClaimError::WrongMode)?;
                    let fate = match failure {
                        InitialCheck::Invariant { fate, .. }
                        | InitialCheck::Property { fate, .. } => Some(*fate),
                        InitialCheck::Constraint { .. }
                        | InitialCheck::View { .. }
                        | InitialCheck::Atom { .. } => None,
                    };
                    let inv_index = match failure {
                        InitialCheck::Invariant { which, .. } => Some(which.index),
                        InitialCheck::Constraint { .. }
                        | InitialCheck::View { .. }
                        | InitialCheck::Atom { .. }
                        | InitialCheck::Property { .. } => None,
                    };
                    if let ContinuationPhase::Init(Some(p)) = &self.phase {
                        if initial.ordinal < p.ordinal {
                            return Err(ClaimError::Continuation);
                        }
                        if initial.ordinal == p.ordinal {
                            if let Some(prev_pos) = p.step_pos {
                                if step_pos < prev_pos {
                                    return Err(ClaimError::Continuation);
                                }
                                if step_pos == prev_pos {
                                    let repeated_invariants = matches!(
                                        (failure.step(), self.mode.invariant_scan(true)),
                                        (InitStep::Invariant, InvariantScan::AllUntilFatal)
                                    );
                                    if !repeated_invariants {
                                        return Err(ClaimError::Continuation);
                                    }
                                    if let (Some(pi), Some(ci)) = (p.inv_index, inv_index)
                                        && ci <= pi
                                    {
                                        return Err(ClaimError::Continuation);
                                    }
                                }
                            }
                            if let (Some(pf), Some(cf)) = (p.fate, fate)
                                && pf != cf
                            {
                                return Err(ClaimError::Continuation);
                            }
                        }
                    }
                    if fate == Some(Fate::Pruned) {
                        self.pruned_init.insert(initial.ordinal);
                        self.uninserted_init.insert(initial.ordinal);
                    }
                    self.phase = ContinuationPhase::Init(Some(LastInit {
                        ordinal: initial.ordinal,
                        step_pos: Some(step_pos),
                        fate,
                        inv_index,
                    }));
                    Ok(())
                }
                OrderedFailure::Init { ordinal, .. }
                | OrderedFailure::InitIncomplete { ordinal } => {
                    if let ContinuationPhase::Init(Some(p)) = &self.phase
                        && *ordinal <= p.ordinal
                    {
                        return Err(ClaimError::Continuation);
                    }
                    if matches!(failure, OrderedFailure::InitIncomplete { .. }) {
                        self.uninserted_init.insert(*ordinal);
                    }
                    self.phase = ContinuationPhase::Init(Some(LastInit {
                        ordinal: *ordinal,
                        step_pos: None,
                        fate: None,
                        inv_index: None,
                    }));
                    Ok(())
                }
                OrderedFailure::Successor {
                    path,
                    successor,
                    failure,
                } => {
                    self.enter_post_init(path)?;
                    self.mark_has_successor(path)?;
                    let step_pos = self
                        .mode
                        .succ_order()
                        .iter()
                        .position(|s| *s == failure.step())
                        .ok_or(ClaimError::WrongMode)?;
                    let fate = match failure {
                        SuccessorCheck::Invariant { fate, .. }
                        | SuccessorCheck::ActionProperty { fate, .. } => Some(*fate),
                        SuccessorCheck::Constraint { .. }
                        | SuccessorCheck::ActionConstraint { .. }
                        | SuccessorCheck::View { .. } => None,
                    };
                    let inv_index = match failure {
                        SuccessorCheck::Invariant { which, .. } => Some(which.index),
                        SuccessorCheck::Constraint { .. }
                        | SuccessorCheck::ActionConstraint { .. }
                        | SuccessorCheck::View { .. }
                        | SuccessorCheck::ActionProperty { .. } => None,
                    };
                    let parent_key = (path.initial.ordinal, path.steps.as_slice());
                    let key = (parent_key, &successor.occurrence);
                    self.bind_transition(
                        parent_key,
                        &successor.occurrence,
                        successor.state.as_slice(),
                    )?;
                    if let Some(p) = self.last_succ.get(&key) {
                        if p.state != successor.state.as_slice() || step_pos < p.step_pos {
                            return Err(ClaimError::Continuation);
                        }
                        if step_pos == p.step_pos {
                            // TLC's doNextCheckInvariants (FirstFailure) and doNextCheckImplied
                            // both stop at the first failure per successor even under --continue
                            let repeated_invariants = matches!(
                                (failure.step(), self.mode.invariant_scan(false)),
                                (SuccStep::Invariant, InvariantScan::AllUntilFatal)
                            );
                            if !repeated_invariants {
                                return Err(ClaimError::Continuation);
                            }
                            if let (Some(pi), Some(ci)) = (p.inv_index, inv_index)
                                && ci <= pi
                            {
                                return Err(ClaimError::Continuation);
                            }
                        }
                        if let (Some(pf), Some(cf)) = (p.fate, fate)
                            && pf != cf
                        {
                            return Err(ClaimError::Continuation);
                        }
                    }
                    if !failure.proves_new_distinct() {
                        self.uninserted_succ.insert(key);
                    }
                    if matches!(fate, Some(Fate::Pruned | Fate::Seen)) {
                        let mut child_steps: Vec<&'a Step> = path.steps.iter().collect();
                        child_steps.push(successor);
                        let child_key = (path.initial.ordinal, child_steps);
                        if self.expanded_paths.contains(&child_key) {
                            return Err(ClaimError::Continuation);
                        }
                        self.unexpandable_paths.insert(child_key);
                    }
                    self.last_succ.insert(
                        key,
                        LastSucc {
                            state: successor.state.as_slice(),
                            step_pos,
                            fate,
                            inv_index,
                        },
                    );
                    Ok(())
                }
                OrderedFailure::SuccessorUnassigned { path, occurrence } => {
                    self.enter_post_init(path)?;
                    let key = ((path.initial.ordinal, path.steps.as_slice()), occurrence);
                    if self.step_states.contains_key(&key) {
                        return Err(ClaimError::Continuation);
                    }
                    self.uninserted_succ.insert(key);
                    self.mark_has_successor(path)
                }
                OrderedFailure::Next {
                    path,
                    occurrence,
                    deadlock,
                    ..
                } => {
                    self.enter_post_init(path)?;
                    let key = ((path.initial.ordinal, path.steps.as_slice()), occurrence);
                    if self.step_states.contains_key(&key) {
                        return Err(ClaimError::Continuation);
                    }
                    if *deadlock == DeadlockAfterError::Reported {
                        self.mark_deadlocked(path)?;
                    }
                    Ok(())
                }
                OrderedFailure::Deadlock { path } => {
                    self.enter_post_init(path)?;
                    self.mark_deadlocked(path)
                }
                OrderedFailure::TemporalNext { path, edge, .. } => {
                    self.enter_post_init(path)?;
                    if matches!(edge, Edge::Real { .. }) {
                        self.mark_has_successor(path)?;
                    }
                    Ok(())
                }
            }
        }

        fn admit_final_counts(
            &self,
            counts: Counts,
            tail: SearchContinuation,
            tail_triggers_init_replay: bool,
        ) -> Result<(), ClaimError> {
            if tail == SearchContinuation::Continuing {
                match counts {
                    Counts::Exact { totals } if totals.queue == 0 => {}
                    Counts::Exact { .. } | Counts::LevelStart { .. } | Counts::Unavailable {} => {
                        return Err(ClaimError::Counts);
                    }
                }
            }
            let uninserted = (self.uninserted_init.len() as u64)
                .saturating_add(self.uninserted_succ.len() as u64);
            if let Counts::Exact { totals } = counts
                && !tail_triggers_init_replay
                && totals.distinct > totals.generated.saturating_sub(uninserted)
            {
                return Err(ClaimError::Counts);
            }
            Ok(())
        }
    }

    #[derive(Clone, Copy)]
    enum FaultContext {
        /// Init or Initial state checks: neither post-generation nor action composition applies
        State,
        /// Pre-successor Next evaluation: action composition applies, post-generation does not
        Next,
        /// State-level check on a generated successor (Constraint, View, Invariant)
        SuccessorState,
        /// Action-level check on a generated successor (ActionConstraint, ActionProperty)
        SuccessorAction,
        /// Outgoing-edge liveness atom evaluation
        TemporalAction,
    }

    impl Fault {
        fn admit(self, context: FaultContext) -> Result<(), ClaimError> {
            if self.raised == RaisedKind::Unknown {
                return Err(ClaimError::Evidence);
            }
            let allowed = match (classify_site(self.site), context) {
                (SiteRef::EvalError | SiteRef::Table(_), _) => true,
                (
                    SiteRef::Generated,
                    FaultContext::SuccessorState | FaultContext::SuccessorAction,
                ) => true,
                (
                    SiteRef::Composed,
                    FaultContext::Next
                    | FaultContext::SuccessorAction
                    | FaultContext::TemporalAction,
                ) => true,
                (
                    SiteRef::Generated
                    | SiteRef::Composed
                    | SiteRef::Incomplete
                    | SiteRef::Fork
                    | SiteRef::Truncated
                    | SiteRef::None,
                    _,
                ) => false,
            };
            if allowed {
                Ok(())
            } else {
                Err(ClaimError::Evidence)
            }
        }
    }

    impl Occurrence {
        fn admit(&self) -> Result<(), ClaimError> {
            if self.slot == crate::NO_SLOT || self.copy >= crate::MULT_MAX {
                return Err(ClaimError::Evidence);
            }
            Ok(())
        }
    }

    impl Edge {
        fn admit(&self) -> Result<(), ClaimError> {
            match self {
                Self::Real { occurrence } => occurrence.admit(),
                Self::Stutter {} => Ok(()),
            }
        }
    }

    // one model layout for the entire claim, including every continued witness
    #[derive(Default)]
    struct Evidence {
        width: Option<usize>,
    }

    impl Evidence {
        fn state(&mut self, state: &[u64]) -> Result<(), ClaimError> {
            if state.is_empty() || *self.width.get_or_insert(state.len()) != state.len() {
                return Err(ClaimError::Evidence);
            }
            Ok(())
        }

        fn step(&mut self, step: &Step) -> Result<(), ClaimError> {
            step.occurrence.admit()?;
            self.state(&step.state)
        }

        fn path(&mut self, path: &Path) -> Result<(), ClaimError> {
            self.state(&path.initial.state)?;
            for step in &path.steps {
                self.step(step)?;
            }
            Ok(())
        }

        fn lasso(&mut self, lasso: &Lasso) -> Result<(), ClaimError> {
            let nodes = &lasso.nodes;
            let len = u64::try_from(nodes.len()).map_err(|_| ClaimError::Lasso)?;
            let close_to = usize::try_from(lasso.close_to).map_err(|_| ClaimError::Lasso)?;
            if lasso.close_to >= len {
                return Err(ClaimError::Lasso);
            }
            let cycle = lasso.close_to..len;
            for (i, node) in nodes.iter().enumerate() {
                self.state(&node.state)?;
                node.edge.admit()?;
                let next = nodes.get(i + 1).unwrap_or(&nodes[close_to]);
                if matches!(node.edge, Edge::Stutter {}) && node.state != next.state {
                    return Err(ClaimError::Lasso);
                }
            }
            if let Acceptance::Sets { witnesses } = &lasso.acceptance
                && (witnesses.is_empty() || witnesses.iter().any(|i| !cycle.contains(i)))
            {
                return Err(ClaimError::Lasso);
            }
            Ok(())
        }

        // only a false check can let a continued search reach another witness
        fn failure(
            &mut self,
            mode: CheckMode,
            failure: &OrderedFailure,
        ) -> Result<SearchContinuation, ClaimError> {
            use OrderedFailure as F;
            match failure {
                F::Init { fault, .. } => fault.admit(FaultContext::State)?,
                F::InitIncomplete { .. } => {}
                F::Initial { initial, failure } => {
                    self.state(&initial.state)?;
                    return failure.admit(mode);
                }
                F::Next {
                    path,
                    occurrence,
                    fault,
                    deadlock,
                } => {
                    if *deadlock == DeadlockAfterError::Reported
                        && !allows_deadlock_after_error(mode)
                    {
                        return Err(ClaimError::WrongMode);
                    }
                    self.path(path)?;
                    occurrence.admit()?;
                    fault.admit(FaultContext::Next)?;
                }
                F::SuccessorUnassigned { path, occurrence } => {
                    self.path(path)?;
                    occurrence.admit()?;
                }
                F::Successor {
                    path,
                    successor,
                    failure,
                } => {
                    self.path(path)?;
                    self.step(successor)?;
                    let from = if path.steps.is_empty() {
                        ExpandedState::Initial
                    } else {
                        ExpandedState::Reached
                    };
                    return failure.admit(mode, from);
                }
                F::Deadlock { path } => {
                    if !mode.parent_order().contains(&ParentStep::Deadlock) {
                        return Err(ClaimError::WrongMode);
                    }
                    self.path(path)?;
                }
                F::TemporalNext {
                    path, edge, fault, ..
                } => {
                    if !allows_liveness_checks(mode)
                        || !mode.parent_order().contains(&ParentStep::TemporalNextAtoms)
                    {
                        return Err(ClaimError::WrongMode);
                    }
                    self.path(path)?;
                    edge.admit()?;
                    fault.admit(FaultContext::TemporalAction)?;
                }
            }
            Ok(SearchContinuation::Ending)
        }
    }

    fn fate_admissible(fate: Fate, before: impl Iterator<Item = StepRole>, role: StepRole) -> bool {
        if !fate.runs(role) {
            return false;
        }
        let mut can_prune = false;
        let mut can_see = false;
        for prior in before {
            match prior {
                StepRole::Prune | StepRole::PruneKept => can_prune = true,
                StepRole::Seen => can_see = true,
                StepRole::New | StepRole::Unseen | StepRole::Every => {}
            }
        }
        match fate {
            Fate::Kept => true,
            Fate::Pruned => can_prune,
            Fate::Seen => can_see,
        }
    }

    impl Predicate {
        fn admit(
            self,
            mode: CheckMode,
            fate: Fate,
            before: impl Iterator<Item = StepRole>,
            role: StepRole,
            violation: TraceFailure,
            fault_context: FaultContext,
        ) -> Result<SearchContinuation, ClaimError> {
            if !fate_admissible(fate, before, role) {
                return Err(ClaimError::Evidence);
            }
            match self {
                Self::Violated {} => Ok(continuation_of(mode, violation)),
                Self::Raised { fault } => fault
                    .admit(fault_context)
                    .map(|()| SearchContinuation::Ending),
            }
        }
    }

    impl InitialCheck {
        /// The failed step in the mode's initial check order
        pub fn step(&self) -> InitStep {
            match self {
                Self::Constraint { .. } => InitStep::Constraint,
                Self::View { .. } => InitStep::Seen,
                Self::Atom { .. } => InitStep::TemporalInitAtoms,
                Self::Invariant { .. } => InitStep::Invariant,
                Self::Property { .. } => InitStep::InitialProperty,
            }
        }

        fn proves_seen(&self) -> bool {
            match self {
                Self::Atom { .. } => true,
                Self::Invariant { fate, .. } | Self::Property { fate, .. } => *fate == Fate::Kept,
                Self::Constraint { .. } | Self::View { .. } => false,
            }
        }

        // TLC's ModelChecker.doInit re-runs Init (Pass 2) keeping Pass 1's fingerprint set
        // whenever an Init check raises, which can advance initial and distinct past ordinal;
        // `Counts::admit` still enforces `distinct <= generated` because compiled search
        // declines stateful `TLCSet` Pass-2 divergence
        fn triggers_init_replay(&self, mode: CheckMode) -> bool {
            if mode.init_batch() != InitBatch::Streamed {
                return false;
            }
            match self {
                Self::Constraint { .. } | Self::View { .. } | Self::Atom { .. } => true,
                Self::Invariant { predicate, .. } | Self::Property { predicate, .. } => {
                    matches!(predicate, Predicate::Raised { .. })
                }
            }
        }

        fn admit(&self, mode: CheckMode) -> Result<SearchContinuation, ClaimError> {
            let step = self.step();
            let order = mode.init_order();
            let pos = order
                .iter()
                .position(|s| *s == step)
                .ok_or(ClaimError::WrongMode)?;
            let before = order[..pos].iter().map(|s| s.role());
            match self {
                Self::Constraint { fault, .. } | Self::View { fault } => fault
                    .admit(FaultContext::State)
                    .map(|()| SearchContinuation::Ending),
                Self::Atom { fault, .. } => {
                    if !allows_liveness_checks(mode) {
                        return Err(ClaimError::WrongMode);
                    }
                    fault
                        .admit(FaultContext::State)
                        .map(|()| SearchContinuation::Ending)
                }
                Self::Invariant {
                    fate, predicate, ..
                } => predicate.admit(
                    mode,
                    *fate,
                    before,
                    step.role(),
                    TraceFailure::Invariant(InvariantSite::InitialState),
                    FaultContext::State,
                ),
                Self::Property {
                    fate, predicate, ..
                } => predicate.admit(
                    mode,
                    *fate,
                    before,
                    step.role(),
                    TraceFailure::InitialProperty,
                    FaultContext::State,
                ),
            }
        }
    }

    impl SuccessorCheck {
        /// The failed step in the mode's successor check order
        pub fn step(&self) -> SuccStep {
            match self {
                Self::Constraint { .. } => SuccStep::Constraint,
                Self::ActionConstraint { .. } => SuccStep::ActionConstraint,
                Self::View { .. } => SuccStep::Seen,
                Self::Invariant { .. } => SuccStep::Invariant,
                Self::ActionProperty { .. } => SuccStep::ActionProperty,
            }
        }

        fn proves_new_distinct(&self) -> bool {
            match self {
                Self::Invariant { fate, .. } | Self::ActionProperty { fate, .. } => {
                    *fate == Fate::Kept
                }
                Self::Constraint { .. } | Self::ActionConstraint { .. } | Self::View { .. } => {
                    false
                }
            }
        }

        fn admit(
            &self,
            mode: CheckMode,
            from: ExpandedState,
        ) -> Result<SearchContinuation, ClaimError> {
            let step = self.step();
            let order = mode.succ_order();
            let pos = order
                .iter()
                .position(|s| *s == step)
                .ok_or(ClaimError::WrongMode)?;
            let before = order[..pos].iter().map(|s| s.role());
            match self {
                Self::Constraint { fault, .. } | Self::View { fault } => fault
                    .admit(FaultContext::SuccessorState)
                    .map(|()| SearchContinuation::Ending),
                Self::ActionConstraint { fault, .. } => fault
                    .admit(FaultContext::SuccessorAction)
                    .map(|()| SearchContinuation::Ending),
                Self::Invariant {
                    fate, predicate, ..
                } => predicate.admit(
                    mode,
                    *fate,
                    before,
                    step.role(),
                    TraceFailure::Invariant(InvariantSite::Successor(from)),
                    FaultContext::SuccessorState,
                ),
                Self::ActionProperty {
                    fate, predicate, ..
                } => predicate.admit(
                    mode,
                    *fate,
                    before,
                    step.role(),
                    TraceFailure::ActionProperty(from),
                    FaultContext::SuccessorAction,
                ),
            }
        }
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
