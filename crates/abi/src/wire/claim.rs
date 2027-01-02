//! Search claims: what a compiled search reports, and the one constructor that admits it

mod admission;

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
pub const VERSION: u64 = 11;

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
            Self::Truncated
            | Self::WrongMode
            | Self::Counts
            | Self::Evidence
            | Self::Lasso
            | Self::Simulation
            | Self::Continuation => write!(f, "invalid search claim: {self:?}"),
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

    fn next_value_seed<V: DeserializeSeed<'de>>(&mut self, seed: V) -> Result<V::Value, A::Error> {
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
    /// Classifies a non-TLC build stop by [`TrapReason::class`], where no reason means a bare
    /// `EncodingLimit`. Every variant keeps the reason and stage, which admission checks again
    pub fn from_trap_at(
        site: NonZeroU64,
        trap: Option<TrapReason>,
        stage: Option<TrapStage>,
    ) -> Self {
        let Some(reason) = trap else {
            return Self::Encoding {
                site,
                reason: None,
                stage,
            };
        };
        let text = || NonEmpty(String::from(reason.description()));
        match reason.class() {
            TrapClass::Encoding => Self::Encoding {
                site,
                reason: trap,
                stage,
            },
            TrapClass::Unsupported => Self::Refusal {
                reason: text(),
                trap,
                stage,
            },
            TrapClass::Unsettled => Self::Unsettled {
                reason: text(),
                trap,
                stage,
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
    /// Goes to the next node, or for the last node to the closing index or the walk's arrival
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

/// How a walk of views went through concrete states. A view stands for many of them, so a turn of
/// the cycle need not return to the state it started from. Whether a later turn goes the same way
/// is for the receiver to decide
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ViewTurns {
    /// Nodes of one turn, each turn with the tableau nodes of the first
    pub nodes: u64,
    /// The state the last node's edge reaches, in the view each turn starts from
    pub arrival: Vec<u64>,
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
    /// Stem followed by one complete turn of the cycle, or by each turn taken under a VIEW
    #[serde(deserialize_with = "objects")]
    pub nodes: Vec<Node>,
    /// First cycle node, and target of the closing edge but under a VIEW
    pub close_to: u64,
    /// The turns the walk took under a VIEW, whose nodes hold the states it reached rather than
    /// the ones the search kept for their views
    pub views: Option<ViewTurns>,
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
            (SiteRef::Generated, FaultContext::SuccessorState | FaultContext::SuccessorAction) => {
                true
            }
            (
                SiteRef::Composed,
                FaultContext::Next | FaultContext::SuccessorAction | FaultContext::TemporalAction,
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
    /// Whether to stop where the behavior depends on a draw of TLC's own, which a run given
    /// TLC's `-seed` cannot reproduce
    pub refuse_draws: bool,
    /// Whether the exit carries every behavior that completed
    pub keep_behaviors: bool,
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
    /// A temporal atom raised on a state the SYMMETRY merges into another. TLC's search by orbits
    /// may meet the error, or a failure before it, so the interpreter's own search gives the answer
    OrbitsRaised(OrbitsRaised),
    /// Committed frontier
    Paused(Checkpoint),
}
/// Committed checkpoint
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Checkpoint {
    /// Zero-based manifest identifier
    pub sequence: u64,
    /// Distinct initial states after constraints and deduplication
    pub roots: u64,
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
            Some(_) | None => (&self.emissions, RowEnding::Settled),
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
        unchecked: Unchecked,
    },
}

/// The successors TLC generated of the action a check failed in, after the one it failed on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    tag = "kind",
    content = "data",
    rename_all = "snake_case"
)]
pub enum Unchecked {
    Exactly(u64),
    /// The walk left the action at a check that raised, so the replay counts the rest
    AtLeast(u64),
}

impl Unchecked {
    /// The ones the search generated
    pub fn known(self) -> u64 {
        match self {
            Self::Exactly(n) | Self::AtLeast(n) => n,
        }
    }

    /// How many more than [`Self::known`] the `counted` ones are, none where that contradicts
    /// the search
    pub fn missed(self, counted: u64) -> Option<u64> {
        match self {
            Self::Exactly(n) => (counted == n).then_some(0),
            Self::AtLeast(n) => counted.checked_sub(n),
        }
    }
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
/// whether it recovers the failure's call stack and reports a second error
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
    /// The step met a finite counterexample
    Violated {
        /// Temporal predicate
        #[serde(deserialize_with = "object")]
        property: Check,
        /// Finite counterexample
        #[serde(deserialize_with = "object")]
        path: Path,
    },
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
        /// The state as built, from a search that keeps one. The replay builds it again
        state: Option<PartialState>,
    },
    /// A constraint raised on the state this occurrence generated, which TLC counts and no
    /// emission lists: the build that failed kept its site in place of the state
    Constraint {
        occurrence: Occurrence,
        constraint: ConstraintKind,
        fault: Fault,
    },
    /// TLC counted the state this occurrence generated and failed to list a value of it for its
    /// fingerprint. No stored form holds the state, and no emission lists it
    Fingerprint {
        occurrence: Occurrence,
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

/// A temporal predicate that raised on a reachable state the search by orbits did not keep
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OrbitsRaised {
    /// Temporal predicate that raised
    #[serde(deserialize_with = "object")]
    pub atom: Check,
    /// Evaluation error
    pub fault: Fault,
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
    /// How long the search took
    #[serde(default, skip_serializing_if = "Option::is_none")]
    nanoseconds: Option<u64>,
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

    /// Attach how long the search took, by its own clock: no compilation, startup or table
    /// allocation. Every engine that searches measures it once, here, and every report reads it
    pub fn with_elapsed(mut self, elapsed: core::time::Duration) -> Self {
        self.0.nanoseconds = Some(u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX));
        self
    }

    /// Seconds the search took, 0 for a claim no search made
    pub fn seconds(&self) -> f64 {
        let taken = self.0.nanoseconds.unwrap_or(0);
        core::time::Duration::from_nanos(taken).as_secs_f64()
    }

    /// Admits native evidence under the same rules as JSON
    pub fn new(request: Request, outcome: SearchExit) -> Result<Self, ClaimError> {
        let (totals, index) = admission::admit(&request, &outcome)?;
        Ok(Self(
            Record {
                version: VERSION,
                dispatch: None,
                nanoseconds: None,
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
        claim.0.nanoseconds = record.nanoseconds;
        Ok(claim)
    }
    /// Claimed history for model replay
    pub fn outcome(&self) -> &SearchExit {
        &self.0.outcome
    }
    /// Whether the search stopped because a store it was given took no more states
    pub fn ran_out(&self) -> bool {
        matches!(
            self.outcome(),
            SearchExit::Stopped(EngineStop {
                reason: Stop::Capacity { .. },
                ..
            })
        )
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

#[cfg(test)]
mod tests;
