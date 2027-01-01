//! The private runner protocol, shared by native and subprocess checks
mod canonical;
pub mod envelope;
pub mod observe;
use crate::check_order::{ReplayCheck, ViolatedCheck};
use crate::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
    FaultStage, RaisedKind, RaisedOn, StopReason,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};
use serde_json::{Map, Value};
use std::{string::String, vec::Vec};

/// Visited index used at the end of a CPU search
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum VisitedIndex {
    /// Exact bitmap of dense states
    Bitmap,
    /// One fingerprint word
    Narrow,
    /// Two fingerprint words
    Wide,
    /// Fixed compact buckets
    Compact,
    /// Sorted discovery runs after the in-memory index filled
    Spill {
        /// Buffered batches written to runs
        flushes: u64,
        /// Runs written to files, including merged runs
        file_runs: u64,
    },
}

/// What the liveness pass of a compiled search recorded and used
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LivenessStats {
    /// Nodes of the recorded state graph
    pub states: u64,
    /// Its edges, each state's stuttering step included
    pub edges: u64,
    /// Temporal checks the PROPERTIES make, one per tableau
    pub checks: u64,
    /// Fairness constraints of the SPECIFICATION
    pub fairness: u64,
    /// Whether the graph or a check went to files
    pub spilled: bool,
    /// Bytes written to those files, absent where nothing spilled
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spill_bytes: Option<u64>,
    /// Bytes the pass could keep in memory, absent where nothing spilled
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ram_budget: Option<u64>,
    /// What the checks over the finished graph used, absent where the search stopped before
    #[serde(default, flatten, skip_serializing_if = "Option::is_none")]
    pub checked: Option<ProductStats>,
}

/// What the temporal checks over a finished state graph used
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ProductStats {
    /// Seconds the checks took
    pub check_s: f64,
    /// Nodes of the largest product of the graph with a tableau
    pub product_nodes: u64,
    /// Checks run at once
    pub check_workers: u64,
    /// The checks' arrays in memory
    pub array_bytes: ArrayBytes,
}

/// Bytes of the arrays the temporal checks keep in memory
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayBytes {
    /// Asked for over the whole pass
    pub requested: u64,
    /// Allocated rather than taken from a finished check
    pub allocated: u64,
}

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
    crate::TrapReason,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

tags!(StopDisposition);

impl StopDisposition {
    /// Reads a reason emitted by either report format
    pub fn from_wire(tag: &str) -> Option<Self> {
        [
            Self::Unsupported,
            Self::Unsettled,
            Self::InitEncoding,
            Self::Fault,
        ]
        .into_iter()
        .find(|r| r.as_wire() == tag)
    }

    /// Stable reason tag for stopped reports and text diagnostics
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::Unsettled => "unsettled",
            Self::InitEncoding => "init_encoding",
            Self::Fault => "fault",
        }
    }
}

/// A stop has either a bare kind or a reason that determines its kind
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopTag {
    /// A stop without a more specific reason
    Kind(crate::StopKind),
    /// A reason emitted instead of the kind on stderr
    Reason(StopDisposition),
    /// Startup or the compiler refused the spec before any search ran. It is unsupported as
    /// [`StopDisposition::Unsupported`] is, but of the generation kind, since a runner's
    /// refusal comes from a search
    Declined,
}

impl StopTag {
    /// Reads the first diagnostic after any fallback notes
    pub fn diagnostic(stderr: &str) -> Option<Self> {
        let line = stderr
            .lines()
            .find(|l| !l.trim().is_empty() && !l.starts_with("note: "))?;
        let (tag, _) = line.split_once(": ")?;
        Self::from_text(tag)
    }

    /// Parses a diagnostic prefix without inspecting the message
    pub fn from_text(tag: &str) -> Option<Self> {
        if let Some((kind, reason)) = tag.split_once(':') {
            return Self::from_error(kind, Some(reason));
        }
        crate::StopKind::from_wire(tag)
            .map(Self::Kind)
            .or_else(|| StopDisposition::from_wire(tag).map(Self::Reason))
    }

    /// Reads a JSON stop, rejecting a reason paired with the wrong kind
    pub fn from_error(kind: &str, reason: Option<&str>) -> Option<Self> {
        let kind = crate::StopKind::from_wire(kind)?;
        match reason {
            None => Some(Self::Kind(kind)),
            Some(reason) => {
                let reason = StopDisposition::from_wire(reason)?;
                [Self::Reason(reason), Self::Declined]
                    .into_iter()
                    .find(|tag| tag.kind() == kind && tag.reason() == Some(reason))
            }
        }
    }

    /// The JSON error kind that determines the exit status
    pub const fn kind(self) -> crate::StopKind {
        match self {
            Self::Kind(kind) => kind,
            Self::Reason(StopDisposition::InitEncoding) | Self::Declined => {
                crate::StopKind::Generation
            }
            Self::Reason(
                StopDisposition::Fault | StopDisposition::Unsupported | StopDisposition::Unsettled,
            ) => crate::StopKind::Runner,
        }
    }

    /// The optional JSON error reason
    pub const fn reason(self) -> Option<StopDisposition> {
        match self {
            Self::Kind(_) => None,
            Self::Reason(reason) => Some(reason),
            Self::Declined => Some(StopDisposition::Unsupported),
        }
    }

    /// The prefix for a diagnostic on stderr
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Kind(kind) => kind.as_wire(),
            Self::Reason(reason) => reason.as_wire(),
            Self::Declined => StopDisposition::Unsupported.as_wire(),
        }
    }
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
/// Native producers use [`claim::ExitClaim::new`]; readers use [`claim::ExitClaim::decode`] with
/// the independently supplied request. A claim proves structural consistency, not
/// that the model actually generated these states, prints or fingerprints. Replay
/// must still establish slot results, configured checks, omitted events, acceptance
/// and scheduling before giving totals to finalization
///
/// [`claim::History`] numbers discoveries by insertion, not by emission. Each
/// expansion refers to a parent ID and lists its emissions once. A continued
/// check indexes that tape; the terminal check uses its last occurrence. The
/// first fatal error ends the tape, even under continuation. Only nonfatal
/// violations may precede it. A failed Next does not prove deadlock, and an
/// incomplete expansion cannot supply a successor set for liveness.
///
/// Unlike TLC's worker loop, a claim cannot replace a failure with a later
/// deadlock or temporal error, clear it, or restart Init or Next for diagnostics.
/// TLC's repeated trace printers and process exits are not model transitions.
/// The interpreter verifies the original history and any temporal witness;
/// missing evidence must stop verification, not produce a different verdict.
/// Counts come only from that search, never from diagnostic queue or set changes
pub mod claim {
    use super::NonEmpty;
    use crate::check_order::{CheckMode, Fate, InitStep, ParentStep, StepRole, SuccStep};
    use crate::search_counts::{
        BfsFrontier, BreadthFirst, ClosingTotals, DfidCounts, ExpansionDelta, InitBatch, InitEnd,
        InitPrefix, VisitEnd, WalkStats, WorkerStop,
    };
    use crate::{
        CapacityKind, ExpandedState, InvariantSite, RaisedKind, SearchContinuation, SiteRef,
        TemporalFailureKind, TraceFailure, TrapClass, TrapReason, classify_site, continuation_of,
    };
    use core::{fmt, num::NonZeroU64};
    use serde::de::{
        DeserializeSeed, IntoDeserializer, MapAccess, Visitor, value::MapAccessDeserializer,
    };
    use serde::{Deserialize, Deserializer, Serialize};
    use std::boxed::Box;
    use std::collections::{BTreeSet, HashMap, HashSet};
    use std::string::String;
    use std::vec::Vec;

    /// Actual participation in a search pool, independent of the requested thread count
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Dispatch {
        /// No batch shared work between workers
        #[default]
        Serial,
        /// At least two workers took work from the same batch
        Parallel {
            /// Largest number of participants beyond the first
            additional: NonZeroU64,
            /// Batches with more than one participant
            batches: NonZeroU64,
        },
    }

    impl Dispatch {
        /// Count a completed batch once, excluding workers that took no work
        pub fn record(&mut self, participants: usize) {
            if let Some(additional) = NonZeroU64::new((participants as u64).saturating_sub(1)) {
                *self = match *self {
                    Self::Serial => Self::Parallel {
                        additional,
                        batches: NonZeroU64::MIN,
                    },
                    Self::Parallel {
                        additional: peak,
                        batches,
                    } => Self::Parallel {
                        additional: peak.max(additional),
                        batches: batches.saturating_add(1),
                    },
                };
            }
        }

        /// Peak workers that shared a batch, or one for a serial search
        pub fn workers_ran(self) -> u64 {
            match self {
                Self::Serial => 1,
                Self::Parallel { additional, .. } => additional.get().saturating_add(1),
            }
        }

        /// Number of batches shared by two or more workers
        pub fn parallel_batches(self) -> u64 {
            match self {
                Self::Serial => 0,
                Self::Parallel { batches, .. } => batches.get(),
            }
        }
    }

    /// JSON claim schema, independent of the C model table version
    pub const VERSION: u64 = 10;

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
            self.tag = matches!(key.as_str(), "kind" | "check" | "decision");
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

    /// Structurally admitted evidence, bound to a request but not verified against a model
    #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
    #[serde(transparent)]
    pub struct ExitClaim(
        Record,
        #[serde(skip)] ClosingTotals,
        #[serde(skip)] HistoryIndex,
    );

    /// First insertion of a discovery in a breadth-first history
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Discovery {
        /// Zero-based initial emission
        Root(usize),
        /// Row and emission in the admitted history
        Successor { row: usize, emission: usize },
    }

    impl Discovery {
        /// The candidate of `history` that made this discovery
        pub fn candidate(self, history: &History) -> Option<&Candidate> {
            match self {
                Self::Root(i) => history.roots.get(i),
                Self::Successor { row, emission } => {
                    Some(&history.rows.get(row)?.emissions.get(emission)?.candidate)
                }
            }
        }
    }

    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    struct HistoryIndex {
        /// The discoveries the claim carries, in ascending order
        origins: Vec<(u64, Discovery)>,
        slots: BTreeSet<(u32, u32, usize)>,
        initial: u64,
        widest: u64,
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

    /// The model operation that raised a compiled trap
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(rename_all = "snake_case")]
    pub enum TrapStage {
        Next,
        Constraint,
        ActionConstraint,
        Property,
        Invariant,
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
        Encoding {
            site: NonZeroU64,
            /// Specific encoding-limit trap reason when a typed compiler trap stopped the run
            #[serde(default, skip_serializing_if = "Option::is_none")]
            reason: Option<TrapReason>,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            stage: Option<TrapStage>,
        },
        /// A successor's multiplicity exceeded the encoding while expanding the last state
        Fork { path: Path },
        /// The engine failed
        Internal { message: NonEmpty },
        /// The engine cannot establish the result
        Refusal {
            reason: NonEmpty,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            trap: Option<TrapReason>,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            stage: Option<TrapStage>,
        },
        /// The value core declined an operation during search, leaving no proven verdict
        Unsettled {
            reason: NonEmpty,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            trap: Option<TrapReason>,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            stage: Option<TrapStage>,
        },
    }

    impl Stop {
        /// Classifies a non-TLC build stop (`EncodingLimit` or typed [`TrapReason`]) into its
        /// corresponding claim stop variant using the single-owner [`TrapReason::class`] rule
        pub fn from_trap(site: NonZeroU64, reason: Option<TrapReason>) -> Self {
            Self::from_trap_at(site, reason, None)
        }

        pub fn from_trap_at(
            site: NonZeroU64,
            reason: Option<TrapReason>,
            stage: Option<TrapStage>,
        ) -> Self {
            match reason {
                None => Self::Encoding {
                    site,
                    reason: None,
                    stage,
                },
                Some(trap) => match trap.class() {
                    TrapClass::Encoding => Self::Encoding {
                        site,
                        reason: Some(trap),
                        stage,
                    },
                    TrapClass::Unsupported => Self::Refusal {
                        reason: NonEmpty(String::from(trap.description())),
                        trap: Some(trap),
                        stage,
                    },
                    TrapClass::Unsettled => Self::Unsettled {
                        reason: NonEmpty(String::from(trap.description())),
                        trap: Some(trap),
                        stage,
                    },
                },
            }
        }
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

    /// Concrete initial rows with no visited key, in generation order
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum UnkeyedInit {
        /// The last generated row, where a constraint raised before insertion
        Constraint {
            at: u32,
            state: Vec<u64>,
            which: Check,
            fault: Fault,
        },
        /// The constraint discarded this row before the projection
        Pruned { at: u32, state: Vec<u64> },
        /// The last generated row, where projection stopped Init
        View {
            at: u32,
            state: Vec<u64>,
            fault: Fault,
        },
    }

    /// How a predicate failed
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "decision", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Predicate {
        /// Returned FALSE
        Violated {},
        /// Evaluation needed a value the compiled encoding cannot hold, so the run has no
        /// verdict of TLC's and stops at this state
        EncodingOverflow {
            /// Specific encoding-limit trap reason when a typed compiler trap stopped the check
            #[serde(default, skip_serializing_if = "Option::is_none")]
            reason: Option<TrapReason>,
        },
        /// Evaluation did not return a Boolean
        Raised {
            #[serde(deserialize_with = "object")]
            fault: Fault,
        },
        /// Evaluation did not return a Boolean on an initial state, in a model whose code for the
        /// predicate keeps no exception class. The replay raises the error again, which gives it.
        /// A successor's is [`SuccessorCheck::Unclassified`]
        Unclassified {},
    }

    /// The kind of constraint TLC was evaluating on a generated successor
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(rename_all = "snake_case")]
    pub enum ConstraintKind {
        /// A CONSTRAINT, on the successor alone
        State,
        /// An ACTION_CONSTRAINT, on the step to it
        Action,
    }

    impl ConstraintKind {
        /// The constraint a build's failed check belongs to, `None` for a check Next made
        pub fn of(stage: crate::FaultStage) -> Option<Self> {
            match stage {
                crate::FaultStage::Next => None,
                crate::FaultStage::Constraint => Some(Self::State),
                crate::FaultStage::ActionConstraint => Some(Self::Action),
            }
        }

        fn step(self) -> SuccStep {
            match self {
                Self::State => SuccStep::Constraint,
                Self::Action => SuccStep::ActionConstraint,
            }
        }

        fn context(self) -> FaultContext {
            match self {
                Self::State => FaultContext::SuccessorState,
                Self::Action => FaultContext::SuccessorAction,
            }
        }
    }

    /// One real build, including the position within a repeated slot
    #[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Occurrence {
        /// TLC action in startup order
        pub action: u32,
        /// Zero-based emission within this action, including copies
        pub emission: u64,
        /// Physical slot in the compiled model
        pub slot: u32,
        /// Cursor words immediately before the build. A compiled LIR module writes the same number
        /// for every slot, at least one, so a slot without a family holds zeros, `[0]` in a model
        /// without families. A runner whose walk keeps no cursors records `[]`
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
        /// Evaluating a state invariant raised, in a model whose code for it keeps no exception
        /// class. The replay raises the error again, which gives it
        Unclassified {
            #[serde(deserialize_with = "object")]
            which: Check,
            #[serde(deserialize_with = "label")]
            fate: Fate,
            /// The successors the parent generates after this one, up to an action that raises.
            /// TLC expands the parent again to place the error, where it takes a new state it
            /// already kept for a seen one and goes on. Empty where the model cannot expand a
            /// state twice alike, and for a pruned state, which stops TLC a second time
            later: Vec<Later>,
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
    /// A successor generated after the one a search stopped on
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Later {
        /// State words in model layout order
        pub state: Vec<u64>,
        /// What the search had made of the state when it stopped
        pub standing: Standing,
    }

    /// What a stopped search had made of a state
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Standing {
        /// The constraints exclude it
        Pruned {},
        /// No discovery stands for it
        New {},
        /// An earlier discovery stands for it
        Repeats {
            /// Index of that discovery
            discovery: u64,
            /// Its state, which can differ under a VIEW or SYMMETRY
            representative: Vec<u64>,
        },
        /// An earlier visited state stands for it in a [`StopPath`] expansion
        Visited {},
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
        fn admit(&self, index: &mut HistoryIndex) -> Result<(), ClaimError> {
            if self.action == crate::NO_SLOT
                || self.slot == crate::NO_SLOT
                || self.copy >= crate::MULT_MAX
            {
                return Err(ClaimError::Evidence);
            }
            index
                .slots
                .insert((self.slot, self.action, self.cursor.len()));
            Ok(())
        }
    }

    impl Edge {
        fn admit(&self, index: &mut HistoryIndex) -> Result<(), ClaimError> {
            match self {
                Self::Real { occurrence } => occurrence.admit(index),
                Self::Stutter {} => Ok(()),
            }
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
                Self::EncodingOverflow { reason } => {
                    require(reason.is_none_or(TrapReason::is_encoding_limit))?;
                    Ok(SearchContinuation::Ending)
                }
                Self::Unclassified {} => Ok(SearchContinuation::Ending),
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
                    if !matches!(mode, CheckMode::Bfs | CheckMode::Continue) {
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
                Self::Invariant { .. } | Self::Unclassified { .. } => SuccStep::Invariant,
                Self::ActionProperty { .. } => SuccStep::ActionProperty,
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
                Self::Invariant {
                    predicate: Predicate::Unclassified {},
                    ..
                }
                | Self::ActionProperty {
                    predicate: Predicate::Unclassified {},
                    ..
                } => Err(ClaimError::Evidence),
                Self::Unclassified { fate, .. } => {
                    if fate_admissible(*fate, before, step.role()) {
                        Ok(SearchContinuation::Ending)
                    } else {
                        Err(ClaimError::Evidence)
                    }
                }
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
    macro_rules! identity {
        ($name:ident, $doc:literal) => {
            #[doc = $doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
            pub struct $name([u64; 2]);

            impl $name {
                /// Mint a process-unique serial with an independent salt across processes
                pub fn fresh() -> Self {
                    use core::sync::atomic::{AtomicU64, Ordering};
                    use std::hash::{BuildHasher, RandomState};
                    static NEXT: AtomicU64 = AtomicU64::new(0);
                    let id = NEXT
                        .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
                        .expect("identity exhausted");
                    Self([id, RandomState::new().hash_one(id)])
                }
            }
        };
    }
    identity!(
        StartupId,
        "The exact frozen startup, including its checks and options"
    );
    identity!(
        ExecutionId,
        "One execution, never part of an artifact cache key"
    );

    /// Content identity of verified code including its checks and decoder
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
    pub struct ArtifactId([u8; 32]);

    impl ArtifactId {
        /// Read the compiler’s SHA-256 module digest
        pub fn from_hex(digest: &str) -> Result<Self, String> {
            let invalid = || String::from("invalid module digest");
            if digest.len() != 64 || !digest.is_ascii() {
                return Err(invalid());
            }
            let mut bytes = [0; 32];
            for (i, byte) in bytes.iter_mut().enumerate() {
                *byte = u8::from_str_radix(&digest[i * 2..i * 2 + 2], 16).map_err(|_| invalid())?;
            }
            Ok(Self(bytes))
        }
    }

    impl fmt::Display for ArtifactId {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            for byte in self.0 {
                write!(f, "{byte:02x}")?;
            }
            Ok(())
        }
    }

    /// The state representation the supervisor expects to decode
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    pub enum Encoding {
        /// One scalar per variable in startup order
        Scalar,
        /// The verified module including its full decoder
        Packed { artifact: ArtifactId },
    }

    /// Identity supplied independently by the supervisor
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Request {
        /// Origin of the selected checks and options
        pub startup: StartupId,
        /// Execution admitted by the supervisor
        pub execution: ExecutionId,
        /// State decoder
        pub encoding: Encoding,
        /// Root module name
        pub model: NonEmpty,
        /// State width in words
        pub words: NonZeroU64,
        /// Whether deadlock is checked
        pub deadlock: bool,
        /// Whether temporal checks run
        pub liveness: bool,
        /// Whether a finalizer may look a state up in the finished search, whose exit then
        /// lists every discovery
        pub seen_states: bool,
        /// Requested execution
        pub search: Search,
    }

    /// Why a request asks for a search no runner answers
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum SearchRefusal {
        /// Depth-limited search under temporal checks, or to a bound below 2
        DepthLimited,
        /// A walk selected past the walks requested
        WalkSelection,
    }

    impl SearchRefusal {
        /// What the refused setting is, as a runner's refusal names it
        pub fn what(self) -> &'static str {
            match self {
                Self::DepthLimited => "depth-limited search",
                Self::WalkSelection => "walk selection",
            }
        }
    }

    impl fmt::Display for SearchRefusal {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.what())
        }
    }

    impl Request {
        /// Name baked into a standalone runner, independent of the executing startup
        pub fn installed_model(&self) -> String {
            match self.encoding {
                Encoding::Scalar => self.model.as_str().into(),
                Encoding::Packed { artifact } => std::format!("{}:{artifact}", self.model.as_str()),
            }
        }

        /// Whether the search the request selects is one a runner answers: depth-limited
        /// search only to a bound of at least 2 and without temporal checks, and a walk
        /// selected among the walks requested. Every runner and the claim decoder admit a
        /// request through this check alone
        pub fn admit_search(&self) -> Result<(), SearchRefusal> {
            match &self.search {
                Search::Bfs | Search::Continue => Ok(()),
                Search::Dfid { bound, .. } => {
                    if self.liveness || bound.get() < 2 {
                        Err(SearchRefusal::DepthLimited)
                    } else {
                        Ok(())
                    }
                }
                Search::Simulate(w) | Search::Generate(w) => {
                    if w.selected_walk.is_some_and(|i| i >= w.requested.get()) {
                        Err(SearchRefusal::WalkSelection)
                    } else {
                        Ok(())
                    }
                }
            }
        }
    }
    fn default_max_set_size() -> NonZeroU64 {
        NonZeroU64::new(1_000_000).expect("nonzero default")
    }
    /// Settings that select a search
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum Search {
        /// Breadth first
        Bfs,
        /// Depth limited
        Dfid {
            bound: NonZeroU64,
            #[serde(default = "default_max_set_size")]
            max_set_size: NonZeroU64,
        },
        /// Report nonfatal violations
        Continue,
        /// Random walks
        Simulate(WalkRequest),
        /// Generated behaviors
        Generate(WalkRequest),
    }
    /// Walk selection
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct WalkRequest {
        /// Behavior seed after applying the aril
        pub seed: u64,
        /// Maximum steps after Init
        pub depth: NonZeroU64,
        /// Workers that may execute independent behaviors
        pub workers: core::num::NonZeroU32,
        /// Total requested
        pub requested: NonZeroU64,
        /// Zero-based replay selection
        pub selected_walk: Option<u64>,
        /// Top-level TLC actions so compiled and interpreter walks share the action draw
        pub actions: u32,
    }
    /// One unverified runner result
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum SearchExit {
        /// Before Init
        Startup(Startup),
        /// Breadth first
        Bfs(BfsExit),
        /// Iterative deepening
        Dfid(DfidExit),
        /// Continued search
        Continue(ContinueExit),
        /// Simulation or generation
        Simulate(SimulationExit),
        /// No answer
        Stopped(EngineStop),
    }
    /// No verdict or finalizer input
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct EngineStop {
        /// Why the engine stopped
        pub reason: Stop,
        /// Diagnostic snapshot only
        pub progress: Progress,
    }
    pub use crate::search_counts::{InitTail, Progress};
    /// Breadth-first result
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum BfsExit {
        /// Drained queue
        Finished {
            /// Closing worker totals, including all Init occurrences
            totals: WorkerStop,
            /// Distinct initial states after constraints and deduplication
            roots: u64,
        },
        /// Drained queue with the graph a dump or coverage reads, whose rows give the totals
        Recorded(History),
        /// During Init
        InitFailure(InitExit),
        /// During a worker expansion (with full history)
        ExpansionFailure(ExpansionExit),
        /// During a worker expansion (with lineage stop path)
        ExpansionStop(ExpansionStop),
        /// A temporal atom raised on a completed expansion (with full history)
        TemporalNext(TemporalNextExit),
        /// A temporal atom raised on a completed expansion (with lineage stop path)
        TemporalNextStop(TemporalNextStop),
        /// Finite temporal counterexample (with full history)
        SafetyTemporal(FiniteTemporalExit),
        /// Finite temporal counterexample (with lineage stop path)
        SafetyTemporalStop(FiniteTemporalStop),
        /// Infinite behavior (with full history)
        Lasso(LassoExit),
        /// Infinite behavior (with lineage stop path)
        LassoStop(LassoStop),
        /// Committed frontier
        Paused(Checkpoint),
    }
    /// Committed checkpoint
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Checkpoint {
        /// Zero-based manifest identifier
        pub sequence: u64,
        /// Work to resume
        pub frontier: BfsFrontier,
    }
    /// Depth-limited result for a request without liveness
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum DfidExit {
        /// Last completed iteration, starting at bound two
        Finished {
            bound: NonZeroU64,
            completion: Completion,
            depth: u64,
            initial: InitBatch,
            counts: DfidCounts,
        },
        /// During Init
        InitFailure(InitExit),
        /// During a worker expansion
        ExpansionFailure(ExpansionExit),
    }
    /// What the last pass established
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum Completion {
        /// No deeper states
        Exhausted,
        /// The limit stopped the search
        BoundReached,
    }
    /// Continuation preserves every encounter in order
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum ContinueExit {
        /// No fatal check
        Finished {
            violations: Vec<Event>,
            counts: FinishedCounts,
        },
        /// First fatal error or temporal counterexample
        Interrupted {
            earlier: Vec<Event>,
            terminal: Box<FatalEvent>,
        },
    }
    /// Completion does not imply that counts were retained
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum FinishedCounts {
        /// Search through the last dequeue
        Recorded(History),
        /// Witness prefix only, no closing statistics
        Unavailable(History),
    }
    /// No further original check can follow this result
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum FatalEvent {
        /// Init stop
        Init(InitExit),
        /// Worker stop
        Expansion(ExpansionExit),
        /// A temporal atom raised on a completed expansion
        TemporalNext(TemporalNextExit),
        /// Finite temporal failure
        SafetyTemporal(FiniteTemporalExit),
        /// Temporal counterexample
        Lasso(LassoExit),
    }
    /// Discoveries are numbered in insertion order, roots first. Complete histories are used
    /// for recorded graphs, DFID, continued searches, and device exits
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct History {
        /// Raw initial occurrences
        pub roots: Vec<Candidate>,
        /// Dequeues or DFID visits in execution order
        pub rows: Vec<Expansion>,
    }

    impl History {
        /// Whether the history holds every row the search expanded
        pub fn complete(&self) -> bool {
            true
        }

        /// The dequeue of discovery `parent` in a breadth-first history
        pub fn row_of(&self, parent: u64) -> Option<&Expansion> {
            let at = self
                .rows
                .binary_search_by_key(&parent, |row| row.parent)
                .ok()?;
            self.rows.get(at)
        }
    }

    /// One step along the path from an initial state to the row that stopped a search
    pub type PathStep = Step;

    /// The path from an initial state to the row that stopped a breadth-first search, without
    /// carrying the earlier rows of the search
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct StopPath {
        /// Zero-based Init occurrence
        pub root: u64,
        /// Concrete initial state words in model layout order
        pub root_state: Vec<u64>,
        /// Transitions from the initial state to the parent of `last`
        #[serde(deserialize_with = "objects")]
        pub steps: Vec<PathStep>,
        /// The row that stopped
        #[serde(deserialize_with = "object")]
        pub last: Expansion,
        /// Search counts immediately before `last`
        #[serde(deserialize_with = "object")]
        pub before: Passed,
    }

    impl StopPath {
        /// Concrete state words of the parent of `last`
        pub fn end_state(&self) -> &[u64] {
            self.steps
                .last()
                .map_or(self.root_state.as_slice(), |step| step.state.as_slice())
        }
    }

    /// The counts of a breadth-first search before a row whose predecessors a claim leaves out
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Passed {
        /// The level the row belongs to, before any of its states was expanded
        pub level: BfsFrontier,
        /// Distinct initial states after constraints and deduplication
        pub roots: u64,
        /// Generations before the row
        pub generated: u64,
        /// Discoveries before the row
        pub distinct: u64,
        /// The widest level expanded before the row
        pub widest: u64,
    }
    /// A checked occurrence, not necessarily a discovery
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Candidate {
        /// Concrete state
        pub state: Vec<u64>,
        /// Result of constraints and fingerprinting
        pub admission: Admission,
    }
    /// Fingerprint set operation
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum Admission {
        /// Insert at the next discovery ID
        New,
        /// Reference an existing representative
        Seen { discovery: u64 },
        /// Reference an earlier visited state in a [`StopPath`] expansion without a discovery ID
        Visited,
        /// No fingerprint lookup
        Pruned,
        /// Checking failed before admission
        BeforeInsertion,
    }
    /// One parent visit
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Expansion {
        /// Worker generations that have no successor occurrence.
        #[serde(default)]
        pub intermediates: u64,
        /// Discovery ID
        pub parent: u64,
        /// Search position
        pub visit: Visit,
        /// Successors in generation order
        pub emissions: Vec<Emission>,
    }

    impl Expansion {
        /// The emissions the search admitted or pruned, and how the row ends after them
        pub fn settled(&self) -> (&[Emission], RowEnding<'_>) {
            match self.emissions.split_last() {
                Some((last, settled)) if last.candidate.admission == Admission::BeforeInsertion => {
                    (settled, RowEnding::Raised(last))
                }
                _ => (&self.emissions, RowEnding::Settled),
            }
        }
    }

    /// How the emissions of a row end
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum RowEnding<'a> {
        /// Every emission was admitted or pruned, whatever a later check made of the last one
        Settled,
        /// A constraint or the VIEW raised on this last emission before the state had a
        /// fingerprint. TLC counts the state as generated and stops there, so the state is no
        /// node or step of the search
        Raised(&'a Emission),
    }

    /// How this expansion is charged
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum Visit {
        /// Serial BFS dequeue of the discovery after the previous row's
        Dequeue,
        /// DFID iteration, depth and unchecked vector suffix
        Iteration {
            limit: NonZeroU64,
            depth: NonZeroU64,
            unchecked: u64,
        },
    }
    /// A single copy of a build
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Emission {
        /// Build and copy number
        pub occurrence: Occurrence,
        /// Concrete result and insertion
        pub candidate: Candidate,
    }
    /// One continued check, indexed into the corresponding pass
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum Event {
        /// Init check
        Initial { ordinal: u64, failure: InitialCheck },
        /// Successor check
        Successor {
            row: u64,
            emission: u64,
            failure: SuccessorCheck,
        },
    }
    /// First fatal failure in Init, with no diagnostic re-enumeration
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct InitExit {
        /// What stopped Init
        pub failure: InitFault,
        /// Through the failing occurrence if complete
        pub checked: Vec<Candidate>,
        /// Unchecked remainder of an already generated batch
        pub tail: InitTail,
    }

    /// The ordinal is the end of the checked prefix
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum InitFault {
        /// Raised before the next occurrence
        Generation(Fault),
        /// Unassigned variables
        Incomplete(PartialState),
        /// Last checked occurrence
        Check(InitialCheck),
    }
    /// Incomplete concrete state
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct PartialState {
        /// Absent words were unassigned
        pub words: Vec<Option<u64>>,
    }
    /// The last row stops during generation or at the deadlock check
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct ExpansionExit {
        /// Search through the failing row
        pub history: History,
        /// First fatal failure
        pub failure: ExpansionFault,
        /// How TLC's liveness step on the failing row's parent ended, over the successors kept
        /// before the failure. Absent without temporal checks or where no step was made
        pub step: Option<StoppedStep>,
    }

    /// The liveness step TLC still makes after a failure stopped an expansion, which decides
    /// whether it recovers the failure's call stack. A finite counterexample there would be a
    /// second error, so no claim carries one
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum StoppedStep {
        /// Every temporal predicate evaluated
        Passed,
        /// A temporal predicate raised
        Raised(RaisedStep),
    }

    /// Where a temporal predicate raised in the liveness step on an expanded parent
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct RaisedStep {
        /// Admitted transition or implicit stutter of the parent
        pub edge: Edge,
        /// Temporal predicate that raised
        pub atom: Check,
        /// Evaluation error
        pub fault: Fault,
    }

    /// A temporal predicate raised after a complete row, the first failure of the search
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct TemporalNextExit {
        /// Search through the completed row
        pub history: History,
        /// The predicate and the step it raised on
        pub raised: RaisedStep,
    }

    /// Where generation or the deadlock check stopped, before any liveness check
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum ExpansionFault {
        /// Action construction raised
        Next {
            occurrence: Occurrence,
            fault: Fault,
        },
        /// Incomplete emission after the complete prefix
        SuccessorUnassigned {
            occurrence: Occurrence,
            state: PartialState,
        },
        /// A constraint raised on the state this occurrence generated, which TLC counts and no
        /// emission lists: the build that failed kept its site in place of the state
        Constraint {
            occurrence: Occurrence,
            constraint: ConstraintKind,
            fault: Fault,
        },
        /// Last complete emission failed
        Check(SuccessorCheck),
        /// No emissions
        Deadlock,
    }

    impl ExpansionFault {
        /// The VIEW raised on the `state` that `occurrence` generated: the emission the row
        /// ends with, and the failure, which holds of no other emission
        pub fn view(occurrence: Occurrence, state: Vec<u64>, fault: Fault) -> (Emission, Self) {
            let emission = Emission {
                occurrence,
                candidate: Candidate {
                    state,
                    admission: Admission::BeforeInsertion,
                },
            };
            (emission, Self::Check(SuccessorCheck::View { fault }))
        }
    }

    /// A failed breadth-first expansion backed by a [`StopPath`]
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct ExpansionStop {
        /// Path to the failing row and its expansion
        #[serde(deserialize_with = "object")]
        pub path: StopPath,
        /// First fatal failure
        #[serde(deserialize_with = "object")]
        pub failure: ExpansionFault,
        /// How TLC's liveness step on the failing row's parent ended
        pub step: Option<StoppedStep>,
    }

    /// A temporal predicate raised after a complete row backed by a [`StopPath`]
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct TemporalNextStop {
        /// Path to the completed row and its expansion
        #[serde(deserialize_with = "object")]
        pub path: StopPath,
        /// The predicate and the step it raised on
        #[serde(deserialize_with = "object")]
        pub raised: RaisedStep,
    }

    /// A finite bad behavior at a liveness check
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct FiniteTemporalExit {
        /// Search at the check
        pub history: History,
        /// Temporal predicate
        pub property: Check,
        /// Finite counterexample
        pub path: Path,
        /// Whether work remains
        pub status: TemporalStatus,
    }
    /// A finite bad behavior backed by a [`StopPath`] to the row that triggered the check
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct FiniteTemporalStop {
        /// Path to the row whose expansion triggered the check
        #[serde(deserialize_with = "object")]
        pub stop: StopPath,
        /// Temporal predicate
        #[serde(deserialize_with = "object")]
        pub property: Check,
        /// Finite counterexample
        #[serde(deserialize_with = "object")]
        pub path: Path,
        /// Whether work remains
        pub status: TemporalStatus,
    }
    /// A temporal cycle at a particular search point
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct LassoExit {
        /// Search at the check
        pub history: History,
        /// Product walk
        pub lasso: Lasso,
        /// Whether work remains
        pub status: TemporalStatus,
    }
    /// A temporal cycle backed by a [`StopPath`] to the final row expanded before the check
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct LassoStop {
        /// Path to the final row expanded before the liveness check
        #[serde(deserialize_with = "object")]
        pub stop: StopPath,
        /// Product walk
        #[serde(deserialize_with = "object")]
        pub lasso: Lasso,
        /// Whether work remains
        pub status: TemporalStatus,
    }
    /// Search state when checking liveness
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum TemporalStatus {
        /// Work remains
        Partial,
        /// Search finished
        Complete,
    }
    /// Statistics of the executed walks only
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct SimulationExit {
        /// Walk counters
        pub stats: WalkStats,
        /// Reason for termination
        pub end: WalkEnd,
    }
    /// Failure before the first random choice
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum WalkInit {
        /// The vector never completed
        Generation(Fault),
        /// A state in the completed vector was unassigned
        Incomplete { ordinal: u64, state: PartialState },
        /// A check failed in the completed vector
        Check {
            initial: Initial,
            failure: InitialCheck,
        },
    }
    /// Simulation has no fingerprint set
    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )]
    pub enum WalkEnd {
        /// All selected walks completed
        Completed,
        /// No raw states
        EmptyInit,
        /// No eligible initial state
        AllPrunedInit,
        /// Init failed before selection
        Init(WalkInit),
        /// Current visit and its complete emissions
        Failure {
            path: Path,
            successors: Vec<Step>,
            failure: ExpansionFault,
        },
        /// Trace evaluation raised
        TemporalEvalError {
            path: Path,
            property: Check,
            fault: Fault,
        },
        /// Temporal cycle
        Lasso(Lasso),
        /// Finite counterexample
        SafetyTemporal { path: Path, property: Check },
    }

    impl WalkEnd {
        /// A walk that failed after `path`, `attempts` being the steps it tried from the last
        /// state in order, the failing one last where it was generated
        pub fn failure(path: Path, attempts: Vec<Step>, failure: ExpansionFault) -> Self {
            Self::Failure {
                path,
                successors: attempts,
                failure,
            }
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Record {
        version: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        dispatch: Option<Dispatch>,
        #[serde(deserialize_with = "object")]
        request: Request,
        #[serde(deserialize_with = "object")]
        outcome: SearchExit,
    }

    impl ExitClaim {
        /// Attach observations from the search that produced this claim
        pub fn with_dispatch(mut self, dispatch: Dispatch) -> Self {
            self.0.dispatch = Some(dispatch);
            self
        }

        /// Pool activity, absent for producers that did not measure it
        pub fn dispatch(&self) -> Option<Dispatch> {
            self.0.dispatch
        }

        /// Admits native evidence under the same rules as JSON
        pub fn new(request: Request, outcome: SearchExit) -> Result<Self, ClaimError> {
            let mut admission = AdmissionContext::new(&request);
            let totals = admission.exit(&outcome)?;
            let index = admission.index;
            Ok(Self(
                Record {
                    version: VERSION,
                    dispatch: None,
                    request,
                    outcome,
                },
                totals,
                index,
            ))
        }

        /// Parses the complete record and binds it to the supervisor's request
        pub fn decode(bytes: &[u8], expected: &Request) -> Result<Self, ClaimError> {
            let Named(record): Named<Record> =
                serde_json::from_slice(bytes).map_err(|e| match peek_other_version(bytes) {
                    PeekVersion::Other(v) => ClaimError::Version(v),
                    PeekVersion::Truncated => ClaimError::Truncated,
                    PeekVersion::None => ClaimError::Malformed(e),
                })?;
            if record.version != VERSION {
                return Err(ClaimError::Version(record.version));
            }
            // serde's buffered enum payloads accept positional structs and numeric tags.
            // compare shapes after typed parsing (which also rejects duplicate fields)
            if !super::canonical::spells(bytes, &record) {
                return Err(ClaimError::Malformed(serde::de::Error::custom(
                    "noncanonical claim shape",
                )));
            }
            if &record.request != expected {
                return Err(ClaimError::WrongMode);
            }
            let mut claim = Self::new(record.request, record.outcome)?;
            claim.0.dispatch = record.dispatch;
            Ok(claim)
        }
        /// Claimed history for model replay
        pub fn outcome(&self) -> &SearchExit {
            &self.0.outcome
        }
        /// Bound model and execution options
        pub fn request(&self) -> &Request {
            &self.0.request
        }
        /// Check the physical coordinates indexed during admission against the compiled walk
        pub fn matches_slots(&self, actions: &[u32], cursor_words: u64) -> bool {
            self.2.slots.iter().all(|&(slot, action, width)| {
                actions.get(slot as usize) == Some(&action) && width as u64 == cursor_words
            })
        }

        /// Locate a discovery the claim carries without scanning the history again
        pub fn discovery(&self, id: usize) -> Option<Discovery> {
            let origins = &self.2.origins;
            let at = origins
                .binary_search_by_key(&(id as u64), |&(id, _)| id)
                .ok()?;
            Some(origins[at].1)
        }

        /// The discoveries the claim carries, in ascending order. A search that left rows out
        /// carries only some
        pub fn discoveries(&self) -> impl Iterator<Item = (u64, Discovery)> + '_ {
            self.2.origins.iter().copied()
        }

        /// Distinct roots and widest expanded level (zero width without a history)
        pub fn history_widths(&self) -> (u64, u64) {
            (self.2.initial, self.2.widest)
        }

        /// Arithmetic only, never convertible here to finalizer stop counts
        pub fn unverified_totals(&self) -> ClosingTotals {
            self.1
        }
    }

    impl Search {
        /// TLC check order for these options
        pub fn mode(&self) -> CheckMode {
            match self {
                Self::Bfs => CheckMode::Bfs,
                Self::Continue => CheckMode::Continue,
                Self::Dfid { .. } => CheckMode::Dfid,
                Self::Simulate(_) => CheckMode::Simulate,
                Self::Generate(_) => CheckMode::Generate,
            }
        }
    }

    type ResultOf<T> = Result<T, ClaimError>;
    fn require(ok: bool) -> ResultOf<()> {
        if ok {
            Ok(())
        } else {
            Err(ClaimError::Evidence)
        }
    }
    fn counts(ok: bool) -> ResultOf<()> {
        if ok { Ok(()) } else { Err(ClaimError::Counts) }
    }
    fn at<T>(items: &[T], i: u64) -> ResultOf<&T> {
        items
            .get(usize::try_from(i).map_err(|_| ClaimError::Evidence)?)
            .ok_or(ClaimError::Evidence)
    }
    fn size<T>(items: &[T]) -> u64 {
        items.len() as u64
    }

    #[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
    enum List {
        Invariant,
        Initial,
        Action,
        Constraint,
        ActionConstraint,
        Atom,
        Temporal,
    }

    struct AdmissionContext<'a> {
        request: &'a Request,
        mode: CheckMode,
        names: HashMap<(List, u32), &'a str>,
        graph: Graph<'a>,
        index: HistoryIndex,
    }

    // insertion order is both a stable ID and the serial BFS dequeue order.
    // references into the original tape avoid copying or hashing path prefixes
    #[derive(Default)]
    struct Graph<'a> {
        // the discoveries carried, which a history with gaps does not number contiguously
        states: HashMap<u64, &'a [u64]>,
        // discoveries so far, those in rows left out included
        found: u64,
        // rows so far, those left out included
        dequeued: u64,
        identity: HashMap<&'a [u64], u64>,
        transitions: HashMap<(&'a [u64], &'a Occurrence), &'a [u64]>,
    }

    impl<'a> Graph<'a> {
        fn insert(&mut self, c: &'a Candidate) -> ResultOf<()> {
            match c.admission {
                Admission::New => {
                    require(self.identity.insert(&c.state, self.found).is_none())?;
                    self.states.insert(self.found, &c.state);
                    self.found = self.found.checked_add(1).ok_or(ClaimError::Counts)?;
                }
                Admission::Seen { discovery } => {
                    self.discovery(discovery)?;
                    self.identify(&c.state, discovery)?;
                }
                Admission::Visited => return Err(ClaimError::Evidence),
                Admission::Pruned | Admission::BeforeInsertion => {}
            }
            Ok(())
        }
        /// Admits a state the search never settled, which discovers nothing
        fn later(&mut self, later: &'a Later) -> ResultOf<()> {
            match &later.standing {
                Standing::Pruned {} => Ok(()),
                Standing::New {} => require(!self.identity.contains_key(later.state.as_slice())),
                Standing::Repeats {
                    discovery,
                    representative,
                } => {
                    require(*discovery < self.found)?;
                    let carried = self.states.get(discovery);
                    require(carried.is_none_or(|state| *state == representative.as_slice()))?;
                    self.identify(representative, *discovery)?;
                    self.identify(&later.state, *discovery)
                }
                Standing::Visited {} => Err(ClaimError::Evidence),
            }
        }
        fn identify(&mut self, state: &'a [u64], discovery: u64) -> ResultOf<()> {
            require(*self.identity.entry(state).or_insert(discovery) == discovery)
        }
        fn discovery(&self, id: u64) -> ResultOf<&'a [u64]> {
            self.states.get(&id).copied().ok_or(ClaimError::Evidence)
        }
        /// Admits the place of a breadth-first `row`: the next dequeue
        fn dequeue(&mut self, row: &Expansion) -> ResultOf<()> {
            match row.visit {
                Visit::Dequeue => {
                    require(row.parent == self.dequeued)?;
                }
                Visit::Iteration { .. } => return Err(ClaimError::WrongMode),
            }
            self.dequeued = row.parent.checked_add(1).ok_or(ClaimError::Counts)?;
            Ok(())
        }
        fn path(&self, path: &Path, history: &History) -> ResultOf<()> {
            self.root(path.initial.ordinal, &path.initial.state, history)?;
            let mut source = &path.initial.state;
            for step in &path.steps {
                require(
                    self.transitions.get(&(source, &step.occurrence))
                        == Some(&step.state.as_slice()),
                )?;
                source = &step.state;
            }
            Ok(())
        }
        fn root(&self, ordinal: u64, state: &[u64], history: &History) -> ResultOf<()> {
            let root = at(&history.roots, ordinal)?;
            require(root.state == state && root.admission.kept())
        }
    }

    // a slot/cursor builds once per visit, not once for every multiplicity copy
    #[derive(Default)]
    struct Builds<'a> {
        results: HashMap<BuildKey<'a>, (u32, &'a [u64])>,
    }
    type BuildKey<'a> = (u32, &'a [u64]);
    impl<'a> Builds<'a> {
        fn emit(
            &mut self,
            index: &mut HistoryIndex,
            o: &'a Occurrence,
            state: &'a [u64],
        ) -> ResultOf<()> {
            o.admit(index)?;
            let (next, result) = self
                .results
                .entry((o.slot, &o.cursor))
                .or_insert((0, state));
            require(*next == o.copy && *result == state)?;
            *next += 1;
            Ok(())
        }
        fn incomplete(&self, index: &mut HistoryIndex, o: &Occurrence) -> ResultOf<()> {
            o.admit(index)?;
            require(o.copy == 0 && !self.results.contains_key(&(o.slot, &o.cursor)))
        }
    }

    impl Admission {
        fn fate(&self) -> Option<Fate> {
            match self {
                Self::New => Some(Fate::Kept),
                Self::Seen { .. } | Self::Visited => Some(Fate::Seen),
                Self::Pruned => Some(Fate::Pruned),
                Self::BeforeInsertion => None,
            }
        }

        /// The earlier discovery a repeated state stands for
        pub fn repeats(&self) -> Option<u64> {
            match self {
                Self::Seen { discovery } => Some(*discovery),
                Self::New | Self::Visited | Self::Pruned | Self::BeforeInsertion => None,
            }
        }

        /// Whether this occurrence repeated an earlier visited state
        pub fn is_repeat(&self) -> bool {
            matches!(self, Self::Seen { .. } | Self::Visited)
        }

        /// Whether the constraints kept the state
        pub fn kept(&self) -> bool {
            matches!(self, Self::New | Self::Seen { .. } | Self::Visited)
        }
    }

    impl<'a> AdmissionContext<'a> {
        fn new(request: &'a Request) -> Self {
            Self {
                request,
                mode: request.search.mode(),
                names: HashMap::new(),
                graph: Graph::default(),
                index: HistoryIndex::default(),
            }
        }
        fn name(&mut self, list: List, check: &'a Check) -> ResultOf<()> {
            require(
                *self
                    .names
                    .entry((list, check.index))
                    .or_insert(check.name.as_str())
                    == check.name.as_str(),
            )
        }
        fn state(&self, state: &[u64]) -> ResultOf<()> {
            require(size(state) == self.request.words.get())
        }
        fn partial(&self, state: &PartialState) -> ResultOf<()> {
            require(
                size(&state.words) == self.request.words.get()
                    && state.words.iter().any(Option::is_none),
            )
        }
        fn initial(
            &mut self,
            admission: &Admission,
            f: &'a InitialCheck,
        ) -> ResultOf<SearchContinuation> {
            let (list, check, fate) = match f {
                InitialCheck::Constraint { which, .. } => (List::Constraint, which, None),
                InitialCheck::View { .. } => {
                    require(*admission == Admission::BeforeInsertion)?;
                    return f.admit(self.mode);
                }
                InitialCheck::Atom { which, .. } => {
                    require(self.request.liveness)?;
                    (List::Atom, which, Some(Fate::Kept))
                }
                InitialCheck::Invariant { which, fate, .. } => {
                    (List::Invariant, which, Some(*fate))
                }
                InitialCheck::Property { which, fate, .. } => (List::Initial, which, Some(*fate)),
            };
            self.name(list, check)?;
            require(admission.fate() == fate)?;
            f.admit(self.mode)
        }
        fn register_successor(&mut self, f: &'a SuccessorCheck) -> ResultOf<Option<Fate>> {
            let (list, check, fate) = match f {
                SuccessorCheck::Constraint { which, .. } => (List::Constraint, which, None),
                SuccessorCheck::ActionConstraint { which, .. } => {
                    (List::ActionConstraint, which, None)
                }
                SuccessorCheck::View { .. } => return Ok(None),
                SuccessorCheck::Invariant { which, fate, .. }
                | SuccessorCheck::Unclassified { which, fate, .. } => {
                    (List::Invariant, which, Some(*fate))
                }
                SuccessorCheck::ActionProperty { which, fate, .. } => {
                    (List::Action, which, Some(*fate))
                }
            };
            self.name(list, check)?;
            Ok(fate)
        }
        fn successor(
            &mut self,
            c: &Candidate,
            f: &'a SuccessorCheck,
            from: ExpandedState,
        ) -> ResultOf<SearchContinuation> {
            require(c.admission.fate() == self.register_successor(f)?)?;
            f.admit(self.mode, from)
        }

        // the row index already orders level and parent: BFS rows must dequeue the
        // next discovery
        fn events(
            &mut self,
            roots: &[Candidate],
            rows: &[Expansion],
            events: &'a [Event],
        ) -> ResultOf<Order> {
            let initial_count = root_count(roots);
            let mut order = Order::default();
            for event in events {
                let continuation = match event {
                    Event::Initial { ordinal, failure } => {
                        order.init(*ordinal, failure)?;
                        self.initial(&at(roots, *ordinal)?.admission, failure)?
                    }
                    Event::Successor {
                        row,
                        emission,
                        failure,
                    } => {
                        order.succ(*row, *emission, failure)?;
                        let parent = at(rows, *row)?;
                        self.successor(
                            &at(&parent.emissions, *emission)?.candidate,
                            failure,
                            source(parent.parent, initial_count),
                        )?
                    }
                };
                if continuation != SearchContinuation::Continuing {
                    return Err(ClaimError::Continuation);
                }
            }
            Ok(order)
        }

        fn init(&mut self, exit: &'a InitExit, events: &'a [Event]) -> ResultOf<ClosingTotals> {
            let mut order = self.events(&exit.checked, &[], events)?;
            let emitted = size(&exit.checked);
            let timing = match &exit.failure {
                InitFault::Generation(f) => {
                    f.admit(FaultContext::State)?;
                    InitEnd::Generation
                }
                InitFault::Incomplete(state) => {
                    self.partial(state)?;
                    InitEnd::Incomplete
                }
                InitFault::Check(f) => {
                    let c = exit.checked.last().ok_or(ClaimError::Evidence)?;
                    order.init(emitted - 1, f)?;
                    require(self.initial(&c.admission, f)? == SearchContinuation::Ending)?;
                    InitEnd::Check
                }
            };
            for (i, c) in exit.checked.iter().enumerate() {
                self.state(&c.state)?;
                require(
                    c.admission != Admission::BeforeInsertion
                        || (i + 1 == exit.checked.len() && timing == InitEnd::Check),
                )?;
                self.graph.insert(c)?;
            }
            exit.tail
                .close(self.mode, emitted, self.graph.found, timing)
                .ok_or(ClaimError::Counts)
        }

        fn visit(&mut self, visit: VisitInput<'a>, order: &mut Order) -> ResultOf<ExpansionDelta> {
            let VisitInput {
                intermediates,
                source,
                from,
                row,
                emissions,
                unchecked,
                end,
            } = visit;
            let before = self.graph.found;
            let mut builds = Builds::default();
            for (i, e) in emissions.iter().enumerate() {
                let c = &e.candidate;
                self.state(&c.state)?;
                builds.emit(&mut self.index, &e.occurrence, &c.state)?;
                require(
                    c.admission != Admission::BeforeInsertion
                        || (i + 1 == emissions.len()
                            && matches!(end, Some(ExpansionFault::Check(_)))),
                )?;
                self.graph.insert(c)?;
                if c.admission == Admission::New {
                    let origin = Discovery::Successor {
                        row: usize::try_from(row).map_err(|_| ClaimError::Evidence)?,
                        emission: i,
                    };
                    self.index.origins.push((self.graph.found - 1, origin));
                }
                // DFID re-evaluates Next at each depth and needs no temporal graph
                if self.mode != CheckMode::Dfid && c.admission.kept() {
                    let target = self
                        .graph
                        .transitions
                        .entry((source, &e.occurrence))
                        .or_insert(&c.state);
                    require(*target == c.state)?;
                }
            }
            let deadlocked = self.request.deadlock && emissions.is_empty() && intermediates == 0;
            require(!deadlocked || end.is_some())?;
            let placement = match end {
                None => VisitEnd::Settled,
                Some(ExpansionFault::Next { occurrence, fault }) => {
                    builds.incomplete(&mut self.index, occurrence)?;
                    fault.admit(FaultContext::Next)?;
                    VisitEnd::Settled
                }
                Some(ExpansionFault::SuccessorUnassigned { occurrence, state }) => {
                    builds.incomplete(&mut self.index, occurrence)?;
                    self.partial(state)?;
                    VisitEnd::Incomplete
                }
                Some(ExpansionFault::Constraint {
                    occurrence,
                    constraint,
                    fault,
                }) => {
                    // DFID counts the action's whole vector, which no walk past the error gives
                    require(self.mode != CheckMode::Dfid)?;
                    builds.incomplete(&mut self.index, occurrence)?;
                    fault.admit(constraint.context())?;
                    require(self.mode.succ_order().contains(&constraint.step()))?;
                    VisitEnd::Incomplete
                }
                Some(ExpansionFault::Deadlock) => {
                    require(deadlocked)?;
                    VisitEnd::Settled
                }
                Some(ExpansionFault::Check(f)) => {
                    let last = &emissions.last().ok_or(ClaimError::Evidence)?.candidate;
                    order.succ(row, size(emissions) - 1, f)?;
                    require(self.successor(last, f, from)? == SearchContinuation::Ending)?;
                    if let SuccessorCheck::Unclassified { later, .. } = f {
                        require(later.is_empty() || last.admission == Admission::New)?;
                        for l in later {
                            self.state(&l.state)?;
                            self.graph.later(l)?;
                        }
                    }
                    if last.admission == Admission::New {
                        VisitEnd::Inserted
                    } else {
                        VisitEnd::Settled
                    }
                }
            };
            counts(
                unchecked == 0
                    || matches!(
                        end,
                        Some(ExpansionFault::Check(_) | ExpansionFault::SuccessorUnassigned { .. })
                    ),
            )?;
            ExpansionDelta::from_visit(
                size(emissions)
                    .checked_add(intermediates)
                    .ok_or(ClaimError::Counts)?,
                unchecked,
                self.graph.found - before,
                placement,
            )
            .ok_or(ClaimError::Counts)
        }

        fn history(
            &mut self,
            h: &'a History,
            events: &'a [Event],
            end: Option<&'a ExpansionFault>,
        ) -> ResultOf<ClosingTotals> {
            require(end.is_none() || !h.rows.is_empty())?;
            let mut order = self.events(&h.roots, &h.rows, events)?;
            for (ordinal, c) in h.roots.iter().enumerate() {
                if c.admission == Admission::New {
                    let root = Discovery::Root(ordinal);
                    self.index.origins.push((self.graph.found, root));
                }
                self.state(&c.state)?;
                require(!matches!(
                    c.admission,
                    Admission::BeforeInsertion | Admission::Visited
                ))?;
                self.graph.insert(c)?;
            }
            let init = InitPrefix {
                emitted: size(&h.roots),
                inserted: self.graph.found,
            };
            self.index.initial = init.inserted;
            let mut bfs = BreadthFirst::begin(init);
            let mut totals = match self.request.search {
                Search::Dfid { .. } => ClosingTotals::Dfid(
                    InitBatch {
                        size: init.emitted,
                        inserted: init.inserted,
                    }
                    .close()
                    .ok_or(ClaimError::Counts)?,
                ),
                Search::Bfs | Search::Continue => {
                    ClosingTotals::Bfs(init.close().ok_or(ClaimError::Counts)?)
                }
                Search::Simulate(_) | Search::Generate(_) => return Err(ClaimError::WrongMode),
            };
            let mut marks = DepthMarks::default();
            for (i, row) in h.rows.iter().enumerate() {
                let parent = self.graph.discovery(row.parent)?;
                let unchecked = match row.visit {
                    Visit::Dequeue => {
                        require(self.mode != CheckMode::Dfid)?;
                        self.graph.dequeue(row)?;
                        0
                    }
                    Visit::Iteration {
                        limit: current,
                        depth,
                        unchecked,
                    } => {
                        let Search::Dfid { bound, .. } = self.request.search else {
                            return Err(ClaimError::WrongMode);
                        };
                        marks.enter(row.parent, depth, current, bound, init.inserted)?;
                        unchecked
                    }
                };
                let stop = if i + 1 == h.rows.len() { end } else { None };
                let delta = self.visit(
                    VisitInput {
                        intermediates: row.intermediates,
                        source: parent,
                        from: source(row.parent, init.inserted),
                        row: i as u64,
                        emissions: &row.emissions,
                        unchecked,
                        end: stop,
                    },
                    &mut order,
                )?;
                if let Visit::Iteration { depth, .. } = row.visit {
                    marks.record(depth, row, &self.graph)?;
                }
                totals = match totals {
                    ClosingTotals::Bfs(_) => {
                        let bfs = bfs.as_mut().ok_or(ClaimError::Counts)?;
                        let counts = bfs.expand(delta).ok_or(ClaimError::Counts)?;
                        self.index.widest = self.index.widest.max(bfs.width());
                        ClosingTotals::Bfs(counts)
                    }
                    ClosingTotals::Dfid(t) => {
                        // TLC replays earlier action vectors only when a deeper iteration remains
                        let replay = matches!((stop, &row.visit, &self.request.search),
                            (Some(ExpansionFault::Next { .. }), Visit::Iteration { limit, .. }, Search::Dfid { bound, .. }) if limit < bound);
                        let generated = if replay {
                            delta.generated.checked_mul(2).ok_or(ClaimError::Counts)?
                        } else {
                            delta.generated
                        };
                        ClosingTotals::Dfid(
                            t.credit(generated, delta.inserted)
                                .ok_or(ClaimError::Counts)?,
                        )
                    }
                    ClosingTotals::Unavailable => return Err(ClaimError::Counts),
                };
            }
            Ok(totals)
        }

        fn temporal_next(
            &mut self,
            exit: &'a TemporalNextExit,
            earlier: &'a [Event],
        ) -> ResultOf<ClosingTotals> {
            require(
                self.request.liveness
                    && self
                        .mode
                        .parent_order()
                        .contains(&ParentStep::TemporalNextAtoms),
            )?;
            // a complete row proves that generation and deadlock checks returned
            let totals = self.history(&exit.history, earlier, None)?;
            self.raised(&exit.history, &exit.raised)?;
            Ok(totals)
        }

        fn raised(&mut self, history: &'a History, step: &'a RaisedStep) -> ResultOf<()> {
            let parent = history.rows.last().ok_or(ClaimError::Evidence)?;
            let source = self.graph.discovery(parent.parent)?;
            self.raised_on(source, step)
        }

        fn raised_on(&mut self, source: &'a [u64], step: &'a RaisedStep) -> ResultOf<()> {
            self.name(List::Atom, &step.atom)?;
            step.fault.admit(FaultContext::TemporalAction)?;
            step.edge.admit(&mut self.index)?;
            if let Edge::Real { occurrence } = &step.edge {
                require(self.graph.transitions.contains_key(&(source, occurrence)))?;
            }
            Ok(())
        }

        /// Admits a breadth-first [`StopPath`], checking its stem shape, counts before `last`,
        /// and `last`'s emissions and terminal fault
        fn stop_path(
            &mut self,
            stop: &'a StopPath,
            end: Option<&'a ExpansionFault>,
        ) -> ResultOf<ClosingTotals> {
            require(self.mode == CheckMode::Bfs)?;
            require(stop.last.visit == Visit::Dequeue)?;
            let before = &stop.before;
            counts(
                before.roots > 0
                    && before.roots <= before.level.initial
                    && before.roots <= before.distinct,
            )?;
            counts(before.level.reachable_with_deadlock(self.request.deadlock))?;
            let init = InitPrefix {
                emitted: before.level.initial,
                inserted: before.roots,
            };
            let mut bfs = BreadthFirst::begin(init).ok_or(ClaimError::Counts)?;
            if stop.last.parent == 0 {
                counts(
                    before.level.level.get() == 1
                        && before.level.width.get() == before.roots
                        && before.level.generated == before.level.initial
                        && before.level.distinct == before.roots
                        && before.generated == before.level.initial
                        && before.distinct == before.roots,
                )?;
            } else {
                bfs = bfs
                    .resume(
                        before.level,
                        stop.last.parent,
                        before.generated,
                        before.distinct,
                    )
                    .ok_or(ClaimError::Counts)?;
            }
            counts(before.widest >= before.roots.max(before.level.width.get()))?;
            counts(stop.root < before.level.initial)?;
            self.state(&stop.root_state)?;
            require(size(&stop.steps) + 1 == before.level.level.get())?;
            for step in &stop.steps {
                self.state(&step.state)?;
                step.occurrence.admit(&mut self.index)?;
            }
            self.index.initial = before.roots;
            self.index.widest = before.widest;

            let parent_state = stop.end_state();
            let from = source(stop.last.parent, before.roots);
            let intermediates = stop.last.intermediates;
            let emissions = &stop.last.emissions;
            let mut builds = Builds::default();
            let mut seen_new: HashSet<&'a [u64]> = HashSet::new();
            let mut inserted = 0u64;
            for (i, e) in emissions.iter().enumerate() {
                let c = &e.candidate;
                self.state(&c.state)?;
                builds.emit(&mut self.index, &e.occurrence, &c.state)?;
                require(
                    c.admission != Admission::BeforeInsertion
                        || (i + 1 == emissions.len()
                            && matches!(end, Some(ExpansionFault::Check(_)))),
                )?;
                match c.admission {
                    Admission::New => {
                        require(seen_new.insert(c.state.as_slice()))?;
                        inserted = inserted.checked_add(1).ok_or(ClaimError::Counts)?;
                    }
                    Admission::Visited => {}
                    Admission::Seen { .. } => return Err(ClaimError::Evidence),
                    Admission::Pruned | Admission::BeforeInsertion => {}
                }
                if c.admission.kept() {
                    let target = self
                        .graph
                        .transitions
                        .entry((parent_state, &e.occurrence))
                        .or_insert(&c.state);
                    require(*target == c.state)?;
                }
            }
            let deadlocked = self.request.deadlock && emissions.is_empty() && intermediates == 0;
            require(!deadlocked || end.is_some())?;
            let mut order = Order::default();
            let placement = match end {
                None => VisitEnd::Settled,
                Some(ExpansionFault::Next { occurrence, fault }) => {
                    builds.incomplete(&mut self.index, occurrence)?;
                    fault.admit(FaultContext::Next)?;
                    VisitEnd::Settled
                }
                Some(ExpansionFault::SuccessorUnassigned { occurrence, state }) => {
                    builds.incomplete(&mut self.index, occurrence)?;
                    self.partial(state)?;
                    VisitEnd::Incomplete
                }
                Some(ExpansionFault::Constraint {
                    occurrence,
                    constraint,
                    fault,
                }) => {
                    builds.incomplete(&mut self.index, occurrence)?;
                    fault.admit(constraint.context())?;
                    require(self.mode.succ_order().contains(&constraint.step()))?;
                    VisitEnd::Incomplete
                }
                Some(ExpansionFault::Deadlock) => {
                    require(deadlocked)?;
                    VisitEnd::Settled
                }
                Some(ExpansionFault::Check(f)) => {
                    let last = &emissions.last().ok_or(ClaimError::Evidence)?.candidate;
                    order.succ(0, size(emissions) - 1, f)?;
                    require(self.successor(last, f, from)? == SearchContinuation::Ending)?;
                    if let SuccessorCheck::Unclassified { later, .. } = f {
                        require(later.is_empty() || last.admission == Admission::New)?;
                        for l in later {
                            self.state(&l.state)?;
                            match &l.standing {
                                Standing::Pruned {} | Standing::Visited {} => {}
                                Standing::New {} => {
                                    require(!seen_new.contains(l.state.as_slice()))?;
                                }
                                Standing::Repeats { .. } => return Err(ClaimError::Evidence),
                            }
                        }
                    }
                    if last.admission == Admission::New {
                        VisitEnd::Inserted
                    } else {
                        VisitEnd::Settled
                    }
                }
            };
            let delta = ExpansionDelta::from_visit(
                size(emissions)
                    .checked_add(intermediates)
                    .ok_or(ClaimError::Counts)?,
                0,
                inserted,
                placement,
            )
            .ok_or(ClaimError::Counts)?;
            let counts = bfs.expand(delta).ok_or(ClaimError::Counts)?;
            self.index.widest = self.index.widest.max(bfs.width());
            Ok(ClosingTotals::Bfs(counts))
        }

        fn expansion_stop(&mut self, exit: &'a ExpansionStop) -> ResultOf<ClosingTotals> {
            let totals = self.stop_path(&exit.path, Some(&exit.failure))?;
            let stepped = self
                .mode
                .parent_order()
                .contains(&ParentStep::TemporalNextAtoms);
            match &exit.step {
                None => {}
                Some(step) => {
                    require(self.request.liveness && stepped)?;
                    if let StoppedStep::Raised(raised) = step {
                        self.raised_on(exit.path.end_state(), raised)?;
                    }
                }
            }
            Ok(totals)
        }

        fn temporal_next_stop(&mut self, exit: &'a TemporalNextStop) -> ResultOf<ClosingTotals> {
            require(
                self.request.liveness
                    && self
                        .mode
                        .parent_order()
                        .contains(&ParentStep::TemporalNextAtoms),
            )?;
            let totals = self.stop_path(&exit.path, None)?;
            self.raised_on(exit.path.end_state(), &exit.raised)?;
            Ok(totals)
        }

        fn finite_stop(&mut self, exit: &'a FiniteTemporalStop) -> ResultOf<ClosingTotals> {
            require(self.request.liveness)?;
            let totals = self.stop_path(&exit.stop, None)?;
            if let ClosingTotals::Bfs(b) = totals {
                counts((b.queue == 0) == (exit.status == TemporalStatus::Complete))?;
            }
            self.name(List::Temporal, &exit.property)?;
            counts(exit.path.initial.ordinal < exit.stop.before.level.initial)?;
            self.state(&exit.path.initial.state)?;
            for step in &exit.path.steps {
                self.state(&step.state)?;
                step.occurrence.admit(&mut self.index)?;
            }
            Ok(totals)
        }

        fn cycle_stop(&mut self, exit: &'a LassoStop) -> ResultOf<ClosingTotals> {
            require(self.request.liveness)?;
            let totals = self.stop_path(&exit.stop, None)?;
            if let ClosingTotals::Bfs(b) = totals {
                counts((b.queue == 0) == (exit.status == TemporalStatus::Complete))?;
            }
            counts(exit.lasso.initial < exit.stop.before.level.initial)?;
            self.lasso(&exit.lasso, None)?;
            Ok(totals)
        }

        /// A failed expansion, with the liveness step only a search with temporal checks makes
        fn expansion(
            &mut self,
            exit: &'a ExpansionExit,
            earlier: &'a [Event],
        ) -> ResultOf<ClosingTotals> {
            let totals = self.history(&exit.history, earlier, Some(&exit.failure))?;
            let stepped = self
                .mode
                .parent_order()
                .contains(&ParentStep::TemporalNextAtoms);
            match &exit.step {
                None => {}
                Some(step) => {
                    require(self.request.liveness && stepped)?;
                    if let StoppedStep::Raised(raised) = step {
                        self.raised(&exit.history, raised)?;
                    }
                }
            }
            Ok(totals)
        }

        fn lasso(&mut self, l: &'a Lasso, history: Option<&History>) -> ResultOf<u64> {
            require(self.request.liveness)?;
            self.name(List::Temporal, &l.property)?;
            let close = at(&l.nodes, l.close_to).map_err(|_| ClaimError::Lasso)?;
            if let Acceptance::Sets { witnesses } = &l.acceptance {
                let cycle = l.close_to..size(&l.nodes);
                if witnesses.is_empty() || witnesses.iter().any(|i| !cycle.contains(i)) {
                    return Err(ClaimError::Lasso);
                }
            }
            if let Some(h) = history {
                self.graph.root(l.initial, &l.nodes[0].state, h)?
            }
            let mut edges = HashMap::new();
            for (i, n) in l.nodes.iter().enumerate() {
                self.state(&n.state)?;
                let target = &l.nodes.get(i + 1).unwrap_or(close).state;
                n.edge.admit(&mut self.index)?;
                match &n.edge {
                    Edge::Stutter {} => {
                        require(n.state == *target)?;
                        if history.is_some() {
                            // BFS dequeues a prefix of the discovery order
                            let id = *self
                                .graph
                                .identity
                                .get(n.state.as_slice())
                                .ok_or(ClaimError::Evidence)?;
                            require(
                                id < self.graph.dequeued && self.graph.discovery(id)? == n.state,
                            )?;
                        }
                    }
                    Edge::Real { occurrence: o } => {
                        if history.is_some() {
                            require(
                                self.graph.transitions.get(&(&n.state, o))
                                    == Some(&target.as_slice()),
                            )?
                        }
                        let (state, copies) = edges
                            .entry((&n.state, o.slot, &o.cursor))
                            .or_insert((target, 0));
                        require(*state == target)?;
                        *copies = (*copies).max(u64::from(o.copy) + 1);
                    }
                }
            }
            edges.values().try_fold(0u64, |sum, (_, copies)| {
                sum.checked_add(*copies).ok_or(ClaimError::Counts)
            })
        }
        fn temporal(
            &mut self,
            h: &'a History,
            events: &'a [Event],
            status: &TemporalStatus,
        ) -> ResultOf<ClosingTotals> {
            require(self.request.liveness)?;
            let t = self.history(h, events, None)?;
            if let ClosingTotals::Bfs(b) = t {
                counts((b.queue == 0) == (*status == TemporalStatus::Complete))?
            }
            Ok(t)
        }
        fn cycle(&mut self, l: &'a LassoExit, events: &'a [Event]) -> ResultOf<ClosingTotals> {
            let t = self.temporal(&l.history, events, &l.status)?;
            self.lasso(&l.lasso, Some(&l.history))?;
            Ok(t)
        }
        fn finite(
            &mut self,
            f: &'a FiniteTemporalExit,
            events: &'a [Event],
        ) -> ResultOf<ClosingTotals> {
            let t = self.temporal(&f.history, events, &f.status)?;
            self.name(List::Temporal, &f.property)?;
            self.graph.path(&f.path, &f.history)?;
            Ok(t)
        }
        fn continued(&mut self, exit: &'a ContinueExit) -> ResultOf<ClosingTotals> {
            match exit {
                ContinueExit::Finished {
                    violations,
                    counts: finished,
                } => match finished {
                    FinishedCounts::Recorded(h) => {
                        let t = self.history(h, violations, None)?;
                        counts(matches!(t,ClosingTotals::Bfs(b) if b.queue==0))?;
                        Ok(t)
                    }
                    FinishedCounts::Unavailable(h) => {
                        self.history(h, violations, None)?;
                        Ok(ClosingTotals::Unavailable)
                    }
                },
                ContinueExit::Interrupted { earlier, terminal } => match terminal.as_ref() {
                    FatalEvent::Expansion(e) => self.expansion(e, earlier),
                    FatalEvent::Init(x) => self.init(x, earlier),
                    FatalEvent::TemporalNext(x) => self.temporal_next(x, earlier),
                    FatalEvent::SafetyTemporal(x) => self.finite(x, earlier),
                    FatalEvent::Lasso(x) => self.cycle(x, earlier),
                },
            }
        }

        fn walk(&mut self, path: &Path, initial: u64) -> ResultOf<u64> {
            counts(path.initial.ordinal < initial)?;
            self.state(&path.initial.state)?;
            let mut needed = 0u64;
            for step in &path.steps {
                self.state(&step.state)?;
                step.occurrence.admit(&mut self.index)?;
                needed = needed
                    .checked_add(u64::from(step.occurrence.copy) + 1)
                    .ok_or(ClaimError::Counts)?;
            }
            Ok(needed)
        }
        fn simulation(
            &mut self,
            s: &'a SimulationExit,
            w: &WalkRequest,
        ) -> ResultOf<ClosingTotals> {
            let stats = s.stats;
            let requested = if w.selected_walk.is_some() {
                1
            } else {
                w.requested.get()
            };
            let available = stats.successors().ok_or(ClaimError::Simulation)?;
            counts(
                stats.max_depth_reached <= w.depth.get()
                    && stats.max_depth_reached <= stats.total_depth
                    && stats.total_depth
                        <= stats
                            .completed_walks
                            .saturating_mul(stats.max_depth_reached)
                    && stats.total_depth <= available,
            )?;
            let init = stats.initial;
            match &s.end {
                WalkEnd::EmptyInit => {
                    counts(init == 0 && available == 0 && stats.completed_walks == 0)?
                }
                WalkEnd::AllPrunedInit => {
                    counts(init > 0 && available == 0 && stats.completed_walks == 0)?
                }
                WalkEnd::Init(failure) => {
                    counts(stats.completed_walks == 0 && available == 0)?;
                    match failure {
                        WalkInit::Generation(f) => {
                            counts(init == 0)?;
                            f.admit(FaultContext::State)?
                        }
                        WalkInit::Incomplete { ordinal, state } => {
                            counts(*ordinal < init)?;
                            self.partial(state)?
                        }
                        WalkInit::Check {
                            initial,
                            failure: f,
                        } => {
                            counts(initial.ordinal < init)?;
                            self.state(&initial.state)?;
                            let admission = match f {
                                InitialCheck::Constraint { .. } => Admission::BeforeInsertion,
                                InitialCheck::Invariant { .. } => Admission::New,
                                InitialCheck::View { .. }
                                | InitialCheck::Atom { .. }
                                | InitialCheck::Property { .. } => {
                                    return Err(ClaimError::WrongMode);
                                }
                            };
                            self.initial(&admission, f)?;
                        }
                    }
                }
                WalkEnd::Completed => counts(init > 0 && stats.completed_walks == requested)?,
                WalkEnd::Failure { .. }
                | WalkEnd::Lasso(_)
                | WalkEnd::TemporalEvalError { .. }
                | WalkEnd::SafetyTemporal { .. } => {
                    counts(init > 0 && stats.completed_walks < requested)?;
                    let needed = match &s.end {
                        WalkEnd::Lasso(l) => {
                            counts(l.initial < init)?;
                            self.lasso(l, None)?
                        }
                        WalkEnd::TemporalEvalError {
                            path,
                            property,
                            fault,
                        } => {
                            require(self.request.liveness)?;
                            self.name(List::Temporal, property)?;
                            fault.admit(FaultContext::TemporalAction)?;
                            self.walk(path, stats.initial)?
                        }
                        WalkEnd::SafetyTemporal { path, property } => {
                            require(self.request.liveness)?;
                            self.name(List::Temporal, property)?;
                            self.walk(path, stats.initial)?
                        }
                        WalkEnd::Failure {
                            path,
                            successors,
                            failure,
                        } => {
                            let mut builds = Builds::default();
                            for step in successors {
                                self.state(&step.state)?;
                                builds.emit(&mut self.index, &step.occurrence, &step.state)?;
                            }
                            match failure {
                                ExpansionFault::Next { occurrence, fault } => {
                                    builds.incomplete(&mut self.index, occurrence)?;
                                    fault.admit(FaultContext::Next)?;
                                }
                                ExpansionFault::SuccessorUnassigned { occurrence, state } => {
                                    builds.incomplete(&mut self.index, occurrence)?;
                                    self.partial(state)?;
                                }
                                ExpansionFault::Constraint {
                                    occurrence,
                                    constraint,
                                    fault,
                                } => {
                                    builds.incomplete(&mut self.index, occurrence)?;
                                    fault.admit(constraint.context())?;
                                    require(self.mode.succ_order().contains(&constraint.step()))?;
                                }
                                ExpansionFault::Check(f) => {
                                    require(!successors.is_empty())?;
                                    // the replay of a walk supplies no class
                                    require(!matches!(f, SuccessorCheck::Unclassified { .. }))?;
                                    self.register_successor(f)?;
                                    f.admit(
                                        self.mode,
                                        if path.steps.is_empty() {
                                            ExpandedState::Initial
                                        } else {
                                            ExpandedState::Reached
                                        },
                                    )?;
                                }
                                ExpansionFault::Deadlock => require(self.request.deadlock)?,
                            }
                            // the successor a constraint raised on was generated, but the
                            // claim holds no state for it
                            let raised = matches!(failure, ExpansionFault::Constraint { .. });
                            let generated = size(successors) + u64::from(raised);
                            if stats.completed_walks == 0 && path.steps.is_empty() {
                                counts(generated == available)?
                            }
                            self.walk(path, stats.initial)?
                                .checked_add(generated)
                                .ok_or(ClaimError::Counts)?
                        }
                        WalkEnd::Completed
                        | WalkEnd::Init(_)
                        | WalkEnd::EmptyInit
                        | WalkEnd::AllPrunedInit => return Err(ClaimError::Simulation),
                    };
                    counts(needed <= available - stats.total_depth)?;
                }
            }
            Ok(ClosingTotals::Unavailable)
        }

        fn exit(&mut self, x: &'a SearchExit) -> ResultOf<ClosingTotals> {
            // the arms below rely on this for the bound of a depth-limited search and its lack of
            // temporal checks
            self.request
                .admit_search()
                .map_err(|_| ClaimError::WrongMode)?;
            match x {
                SearchExit::Startup(start) => {
                    if matches!(start, Startup::TemporalError { .. }) {
                        require(self.request.liveness)?
                    }
                    Ok(ClosingTotals::Unavailable)
                }
                SearchExit::Stopped(s) => {
                    if let Stop::Fork { path } = &s.reason {
                        let Progress::WorkerStop(at) = s.progress else {
                            return Err(ClaimError::Counts);
                        };
                        let depth = size(&path.steps) + 1;
                        let needed = self.walk(path, at.initial)?;
                        counts(
                            needed <= at.generated.saturating_sub(at.initial)
                                && (depth..=depth + 1).contains(&at.diameter)
                                && depth <= at.distinct.saturating_sub(at.queue),
                        )?;
                    }
                    match &s.reason {
                        Stop::Refusal { trap, stage, .. } => {
                            require(match trap {
                                Some(trap) => trap.class() == TrapClass::Unsupported,
                                None => stage.is_none(),
                            })?;
                        }
                        Stop::Unsettled { trap, stage, .. } => {
                            require(match trap {
                                Some(trap) => trap.class() == TrapClass::Unsettled,
                                None => stage.is_none(),
                            })?;
                        }
                        Stop::Capacity { .. } | Stop::Internal { .. } | Stop::Fork { .. } => {}
                        Stop::Encoding { site, reason, .. } => {
                            require(matches!(
                                classify_site(site.get()),
                                SiteRef::Table(_)
                                    | SiteRef::Fork
                                    | SiteRef::Truncated
                                    | SiteRef::None
                            ))?;
                            require(reason.is_none_or(TrapReason::is_encoding_limit))?;
                        }
                    }
                    let bfs = matches!(self.mode, CheckMode::Bfs | CheckMode::Continue);
                    counts(match s.progress {
                        Progress::BeforeInit | Progress::Unavailable => true,
                        Progress::InitPrefix(p) => bfs && p.close().is_some(),
                        Progress::InitBatch(b) => {
                            !bfs && b.close().is_some()
                                && (self.mode == CheckMode::Dfid || b.inserted == 0)
                        }
                        Progress::BfsFrontier(f) => {
                            bfs && f.reachable_with_deadlock(self.request.deadlock)
                        }
                        Progress::DfidIteration(i) => {
                            matches!(self.request.search, Search::Dfid { bound, .. } if bound == i.bound)
                                && (2..=i.bound.get()).contains(&i.iteration.get())
                                && i.counts.distinct <= i.counts.generated
                        }
                        Progress::WorkerStop(t) => bfs && t.reachable(),
                    })?;
                    Ok(ClosingTotals::Unavailable)
                }
                SearchExit::Bfs(b) => {
                    if self.mode != CheckMode::Bfs {
                        return Err(ClaimError::WrongMode);
                    }
                    match b {
                        BfsExit::Finished { totals, roots } => {
                            counts(totals.finished_with_roots(*roots, self.request.deadlock))?;
                            self.index.initial = *roots;
                            Ok(ClosingTotals::Bfs(*totals))
                        }
                        BfsExit::Recorded(h) => {
                            require(h.complete())?;
                            let t = self.history(h, &[], None)?;
                            counts(matches!(t, ClosingTotals::Bfs(b) if b.queue == 0))?;
                            Ok(t)
                        }
                        BfsExit::Paused(p) => {
                            counts(p.frontier.reachable_with_deadlock(self.request.deadlock))?;
                            Ok(ClosingTotals::Unavailable)
                        }
                        BfsExit::InitFailure(i) => self.init(i, &[]),
                        BfsExit::ExpansionFailure(e) => self.expansion(e, &[]),
                        BfsExit::ExpansionStop(e) => self.expansion_stop(e),
                        BfsExit::TemporalNext(x) => self.temporal_next(x, &[]),
                        BfsExit::TemporalNextStop(x) => self.temporal_next_stop(x),
                        BfsExit::Lasso(x) => self.cycle(x, &[]),
                        BfsExit::LassoStop(x) => self.cycle_stop(x),
                        BfsExit::SafetyTemporal(x) => self.finite(x, &[]),
                        BfsExit::SafetyTemporalStop(x) => self.finite_stop(x),
                    }
                }
                SearchExit::Dfid(d) => {
                    let Search::Dfid { bound, .. } = self.request.search else {
                        return Err(ClaimError::WrongMode);
                    };
                    match d {
                        DfidExit::Finished {
                            bound: b,
                            counts: t,
                            depth,
                            initial,
                            completion,
                        } => {
                            counts(*b == bound && t.distinct <= t.generated)?;
                            counts(
                                initial.close().is_some()
                                    && initial.inserted <= t.distinct
                                    && initial.size <= t.generated
                                    && t.distinct - initial.inserted <= t.generated - initial.size
                                    && (*depth == 0) == (t.distinct == 0)
                                    && (initial.inserted == 0) == (t.distinct == 0)
                                    && *depth
                                        <= t.distinct - initial.inserted
                                            + u64::from(initial.inserted > 0),
                            )?;
                            match completion {
                                Completion::Exhausted => counts(*depth < bound.get())?,
                                Completion::BoundReached => counts(*depth == bound.get())?,
                            }
                            Ok(ClosingTotals::Dfid(*t))
                        }
                        DfidExit::InitFailure(i) => self.init(i, &[]),
                        DfidExit::ExpansionFailure(e) => self.expansion(e, &[]),
                    }
                }
                SearchExit::Continue(c) => {
                    if self.mode != CheckMode::Continue {
                        return Err(ClaimError::WrongMode);
                    }
                    self.continued(c)
                }
                SearchExit::Simulate(s) => match &self.request.search {
                    Search::Simulate(w) | Search::Generate(w) => self.simulation(s, w),
                    Search::Bfs | Search::Dfid { .. } | Search::Continue => {
                        Err(ClaimError::WrongMode)
                    }
                },
            }
        }
    }

    // DFID can revisit a discovery at its marked depth in a later iteration.
    // the active DFS stack, not BFS dequeue order, determines the next legal parent
    #[derive(Default)]
    struct DepthMarks {
        limit: u64,
        depths: HashMap<u64, u64>,
        expanded: HashMap<u64, u64>,
        stack: Vec<u64>,
        children: HashSet<(u64, u64)>,
    }
    impl DepthMarks {
        fn enter(
            &mut self,
            id: u64,
            depth: NonZeroU64,
            current: NonZeroU64,
            bound: NonZeroU64,
            roots: u64,
        ) -> ResultOf<()> {
            let level = depth.get();
            require(current <= bound && depth < current)?;
            if current.get() != self.limit {
                require(current.get() == self.limit.max(1).saturating_add(1) && level == 1)?;
                self.limit = current.get();
                self.stack.clear();
                self.children.clear();
            }
            require(self.expanded.insert(id, self.limit) != Some(self.limit))?;
            let prior = usize::try_from(level - 1).map_err(|_| ClaimError::Evidence)?;
            require(prior <= self.stack.len())?;
            self.stack.truncate(prior);
            match self.stack.last() {
                None => require(id < roots)?,
                Some(parent) => require(
                    self.depths.get(&id) == Some(&level) && self.children.contains(&(*parent, id)),
                )?,
            }
            self.stack.push(id);
            Ok(())
        }
        fn record(
            &mut self,
            depth: NonZeroU64,
            row: &Expansion,
            graph: &Graph<'_>,
        ) -> ResultOf<()> {
            for e in row
                .emissions
                .iter()
                .filter(|e| e.candidate.admission.kept())
            {
                let id = *graph
                    .identity
                    .get(e.candidate.state.as_slice())
                    .ok_or(ClaimError::Evidence)?;
                if e.candidate.admission == Admission::New {
                    self.depths.insert(id, depth.get() + 1);
                }
                self.children.insert((row.parent, id));
            }
            Ok(())
        }
    }

    struct VisitInput<'a> {
        intermediates: u64,
        source: &'a [u64],
        from: ExpandedState,
        row: u64,
        emissions: &'a [Emission],
        unchecked: u64,
        end: Option<&'a ExpansionFault>,
    }
    fn root_count(roots: &[Candidate]) -> u64 {
        roots
            .iter()
            .filter(|r| r.admission == Admission::New)
            .count() as u64
    }
    fn source(parent: u64, roots: u64) -> ExpandedState {
        if parent < roots {
            ExpandedState::Initial
        } else {
            ExpandedState::Reached
        }
    }
    #[derive(Default)]
    struct Order(Option<Position>);
    #[derive(PartialOrd, Ord, PartialEq, Eq)]
    enum Position {
        Init(u64, usize, u32),
        Successor(u64, u64, usize, u32),
    }
    impl Order {
        fn advance(&mut self, next: Position) -> ResultOf<()> {
            if self.0.as_ref().is_some_and(|prev| *prev >= next) {
                return Err(ClaimError::Continuation);
            }
            self.0 = Some(next);
            Ok(())
        }
        fn init(&mut self, k: u64, f: &InitialCheck) -> ResultOf<()> {
            let index = match f {
                InitialCheck::Invariant { which, .. }
                | InitialCheck::Property { which, .. }
                | InitialCheck::Constraint { which, .. }
                | InitialCheck::Atom { which, .. } => which.index,
                InitialCheck::View { .. } => 0,
            };
            let stage = CheckMode::Continue
                .init_order()
                .iter()
                .position(|s| *s == f.step())
                .ok_or(ClaimError::Evidence)?;
            self.advance(Position::Init(k, stage, index))
        }
        fn succ(&mut self, row: u64, k: u64, f: &SuccessorCheck) -> ResultOf<()> {
            let index = match f {
                SuccessorCheck::Invariant { .. }
                | SuccessorCheck::Unclassified { .. }
                | SuccessorCheck::ActionProperty { .. }
                | SuccessorCheck::View { .. } => 0,
                SuccessorCheck::Constraint { which, .. }
                | SuccessorCheck::ActionConstraint { which, .. } => which.index,
            };
            let stage = CheckMode::Continue
                .succ_order()
                .iter()
                .position(|s| *s == f.step())
                .ok_or(ClaimError::Evidence)?;
            self.advance(Position::Successor(row, k, stage, index))
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::vec;

        #[test]
        fn only_current_discriminants_require_text() {
            let fields = json!({"provenance": 1, "phase": 2});
            assert_eq!(
                object::<_, serde_json::Value>(fields.clone()).unwrap(),
                fields
            );
            for tag in ["kind", "check", "decision"] {
                assert!(object::<_, serde_json::Value>(json!({(tag): 1})).is_err());
            }
        }

        #[test]
        fn simulation_registers_the_failed_successor_check() {
            let words = NonZeroU64::MIN;
            let walk = WalkRequest {
                seed: 1,
                depth: std::num::NonZeroU64::MIN,
                workers: std::num::NonZeroU32::MIN,
                requested: words,
                selected_walk: None,
                actions: 1,
            };
            let request = Request {
                startup: crate::wire::claim::StartupId::fresh(),
                execution: crate::wire::claim::ExecutionId::fresh(),
                encoding: crate::wire::claim::Encoding::Scalar,
                model: NonEmpty::try_from(String::from("Counter")).unwrap(),
                words,
                deadlock: true,
                liveness: false,
                seen_states: false,
                search: Search::Simulate(walk.clone()),
            };
            let exit = SimulationExit {
                stats: WalkStats {
                    initial: 1,
                    generated: 2,
                    completed_walks: 0,
                    max_depth_reached: 0,
                    total_depth: 0,
                },
                end: WalkEnd::Failure {
                    path: Path {
                        initial: Initial {
                            ordinal: 0,
                            state: vec![0],
                        },
                        steps: vec![],
                    },
                    successors: vec![Step {
                        state: vec![1],
                        occurrence: Occurrence {
                            action: 1,
                            emission: 0,
                            slot: 1,
                            cursor: vec![],
                            copy: 0,
                        },
                    }],
                    failure: ExpansionFault::Check(SuccessorCheck::Invariant {
                        which: Check {
                            index: 3,
                            name: NonEmpty::try_from(String::from("Safe")).unwrap(),
                        },
                        fate: Fate::Kept,
                        predicate: Predicate::Violated {},
                    }),
                },
            };
            let mut context = AdmissionContext::new(&request);
            assert_eq!(
                context.simulation(&exit, &walk).unwrap(),
                ClosingTotals::Unavailable
            );
            assert_eq!(context.names.get(&(List::Invariant, 3)), Some(&"Safe"));
        }

        #[test]
        fn unsettled_stop_round_trips_through_claim_wire() {
            let request = Request {
                startup: StartupId::fresh(),
                execution: ExecutionId::fresh(),
                encoding: Encoding::Scalar,
                model: NonEmpty::try_from(String::from("Probe")).unwrap(),
                words: NonZeroU64::new(1).unwrap(),
                deadlock: false,
                liveness: false,
                seen_states: false,
                search: Search::Bfs,
            };
            let outcome = SearchExit::Stopped(EngineStop {
                reason: Stop::Unsettled {
                    trap: None,
                    stage: None,
                    reason: NonEmpty::try_from(String::from(
                        "the value core declined an operation: cannot test membership",
                    ))
                    .unwrap(),
                },
                progress: Progress::Unavailable,
            });
            let claim = ExitClaim::new(request.clone(), outcome.clone()).unwrap();
            let encoded = serde_json::to_vec(&claim).unwrap();
            let decoded = ExitClaim::decode(&encoded, &request).unwrap();
            assert_eq!(decoded.outcome(), &outcome);
            assert_eq!(decoded.unverified_totals(), ClosingTotals::Unavailable);
            assert_eq!(decoded.dispatch(), None);
            let mut dispatch = Dispatch::Serial;
            for workers in [0, 1, 3, 2, 1] {
                dispatch.record(workers);
            }
            let encoded = serde_json::to_vec(&claim.with_dispatch(dispatch)).unwrap();
            let decoded = ExitClaim::decode(&encoded, &request).unwrap();
            let measured = decoded.dispatch().unwrap();
            assert_eq!(measured.workers_ran(), 3);
            assert_eq!(measured.parallel_batches(), 2);
            assert_eq!(decoded.outcome(), &outcome);
        }

        #[test]
        fn trap_reason_stop_round_trips_and_rejects_non_encoding_reasons() {
            let request = Request {
                startup: StartupId::fresh(),
                execution: ExecutionId::fresh(),
                encoding: Encoding::Scalar,
                model: NonEmpty::try_from(String::from("TrapProbe")).unwrap(),
                words: NonZeroU64::new(1).unwrap(),
                deadlock: false,
                liveness: false,
                seen_states: false,
                search: Search::Bfs,
            };
            let site = NonZeroU64::new(crate::NO_SITE).unwrap();
            for reason in [None]
                .into_iter()
                .chain(TrapReason::ALL.into_iter().map(Some))
            {
                let stop = Stop::from_trap(site, reason);
                match reason.map(TrapReason::class) {
                    None | Some(TrapClass::Encoding) => {
                        assert_eq!(
                            stop,
                            Stop::Encoding {
                                site,
                                reason,
                                stage: None
                            }
                        );
                    }
                    Some(TrapClass::Unsupported) => {
                        assert!(
                            matches!(stop, Stop::Refusal { trap, .. } if trap == reason),
                            "{reason:?}: {stop:?}"
                        );
                    }
                    Some(TrapClass::Unsettled) => {
                        assert!(
                            matches!(stop, Stop::Unsettled { trap, .. } if trap == reason),
                            "{reason:?}: {stop:?}"
                        );
                    }
                }
                let outcome = SearchExit::Stopped(EngineStop {
                    reason: stop,
                    progress: Progress::Unavailable,
                });
                let claim = ExitClaim::new(request.clone(), outcome.clone()).unwrap();
                let encoded = serde_json::to_vec(&claim).unwrap();
                let decoded = ExitClaim::decode(&encoded, &request).unwrap();
                assert_eq!(decoded.outcome(), &outcome);
            }
            let text = NonEmpty::try_from(String::from("runner stopped")).unwrap();
            for reason in [
                Stop::Refusal {
                    reason: text.clone(),
                    trap: Some(TrapReason::SetCharge),
                    stage: None,
                },
                Stop::Unsettled {
                    reason: text.clone(),
                    trap: Some(TrapReason::MixedKinds),
                    stage: Some(TrapStage::Next),
                },
                Stop::Refusal {
                    reason: text,
                    trap: None,
                    stage: Some(TrapStage::Property),
                },
            ] {
                let bad = SearchExit::Stopped(EngineStop {
                    reason,
                    progress: Progress::Unavailable,
                });
                assert!(matches!(
                    ExitClaim::new(request.clone(), bad),
                    Err(ClaimError::Evidence)
                ));
            }
            for non_encoding in [
                TrapReason::Unsupported,
                TrapReason::SetOrder,
                TrapReason::SetCharge,
                TrapReason::MixedKinds,
            ] {
                let bad = SearchExit::Stopped(EngineStop {
                    reason: Stop::Encoding {
                        site,
                        stage: None,
                        reason: Some(non_encoding),
                    },
                    progress: Progress::Unavailable,
                });
                assert!(matches!(
                    ExitClaim::new(request.clone(), bad),
                    Err(ClaimError::Evidence)
                ));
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
