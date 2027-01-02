//! What a run of the search has to agree with: nothing where it searches on its own ([`Live`]),
//! or a compiled search's claim, whose every fact the run confirms ([`claimed::Claimed`])

pub(super) mod claim;
pub(super) mod claimed;
pub(super) mod cursor;
pub(super) mod path;
mod steps;
pub(super) mod words;

use std::fmt;
use std::ops::Deref;

use warpspec_abi::RaisedKind;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim::{Admission, Unchecked};
use warpspec_abi::wire::graph::GraphTotals;

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::fingerprint::State;
use crate::list::List;
use crate::live::{Expansion, Plan};
use crate::startup::{Invariant, Ordinal};
use crate::value::Value;

use crate::check::failure::Failure;
use crate::check::initial::InitAtomError;
use crate::check::liveness_step::SecondError;
use crate::check::search::Search;
use crate::check::verdict::{CheckRaised, Verdict};
pub(super) use claimed::{ReplayDepth, SearchTotals};

const MISMATCH_PREFIX: &str = "compiled evidence differs from the started interpreter";

/// The specific check or stage where a compiled search's claim disagreed with the interpreter
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum WitnessMismatch {
    LiveStoppedStep,
    IncompleteBatchInitState,
    ActionSplitOrder {
        previous: u64,
        split: u64,
    },
    EmissionCounterOverflow {
        split: u64,
    },
    UnknownPackedState,
    AtomRankOutOfBounds {
        rank: u64,
        len: usize,
    },
    ScalarIntOutOfRange {
        value: i64,
    },
    PassStateViolatesInvariant {
        invariant: String,
    },
    RegistersMismatch,
    ClaimedRowCount {
        expected: usize,
        actual: usize,
    },
    SeenStatesMismatch {
        claimed: usize,
        actual: u64,
    },
    SeenStateMissing,
    GraphTotalsMismatch {
        logged: GraphTotals,
        totals: ClosingTotals,
    },
    /// A continued claim's next line, none where it has no more
    Print {
        claimed: Option<Vec<String>>,
        actual: Vec<String>,
    },
    UnmadePrints {
        count: usize,
    },
    UncheckedCount {
        claimed: Unchecked,
        count: u64,
    },
    EmptyExpansionHistory,
    UnsupportedSearchExit,
    ClosingTotalsUnavailable,
    SuppliedSeenCount {
        seen: usize,
        expected: u64,
    },
    DiscoveryCountMismatch {
        discoveries: usize,
        seen: usize,
    },
    MissingDiscoveryCandidate,
    DiscoveryMissingFromSeen,
    UnfinishedPassTotals,
    MissingInitialTotals,
    LookupsAlreadyConfirmed,
    HistoryUnavailable,
    NotStoppedExpansion,
    ContinueEventsUnavailable,
    UnexpectedContinuedViolation,
    ViolationBeforeEmission,
    ContinuedViolationPosition {
        row: usize,
        emission: u64,
        event: usize,
    },
    ContinuedViolationCheck {
        expected_index: usize,
        expected_name: String,
        actual_index: usize,
        actual_name: String,
    },
    MissingHistoryRow {
        row: usize,
        total_rows: usize,
    },
    RowEmissionCount {
        row: usize,
        expected: usize,
        actual: usize,
    },
    RowParent {
        row: usize,
        expected: Option<u64>,
        actual: u64,
    },
    MissingRowEmission {
        emission: usize,
        row_len: usize,
    },
    SeenDiscoveryWithoutHistory {
        discovery: u64,
    },
    InvalidDiscoveryId {
        discovery: u64,
    },
    UnknownDiscovery {
        discovery: u64,
    },
    StandingIndexOverflow {
        at: u64,
    },
    PrunedStandingKept {
        at: usize,
    },
    MissingInitialCandidate {
        ordinal: usize,
    },
    MissingExpansionRow {
        row: usize,
    },
    OccurrenceMismatch {
        expected_action: u32,
        expected_emission: u64,
        actual_action: u64,
        actual_emission: u64,
    },
    CandidateStateMismatch {
        emission: usize,
    },
    CandidateAdmissionMismatch {
        emission: usize,
        expected: Admission,
        actual: Admission,
    },
    UnexpectedCandidateStage {
        split: Option<u64>,
    },
    UnexpectedViewFailure {
        stage: &'static str,
    },
    ViewFaultMismatch {
        expected_site: u64,
        actual_site: u64,
        expected_raised: RaisedKind,
        actual_raised: Option<RaisedKind>,
    },
    UnexpectedGenerationFailure,
    MissingGenerationSplit,
    GenerationOccurrenceMismatch {
        expected_action: u32,
        expected_emission: u64,
        actual_action: u64,
        actual_emission: u64,
    },
    InitialFailureDidNotRepeat,
    UnexpectedTerminalInVerify,
    ExpectedCycleTerminal,
    ContinuedCycleHasEarlierEvents {
        count: usize,
    },
    MissingLivenessPlan,
    StoppedStepWithoutExpansion,
    ExpectedInitialAtomFault,
    InitialAtomFaultMismatch {
        expected_atom: String,
        actual_atom: String,
        expected_raised: RaisedKind,
        actual_raised: Option<RaisedKind>,
    },
    ExpectedInitialIncomplete,
    InitialIncompleteStateMismatch,
    InitialIncompleteCountOverflow,
    ExpectedInitialGenerationFault,
    InitialConstraintMismatch {
        index: usize,
    },
    InitialClassMismatch {
        expected_raised: RaisedKind,
        actual_raised: Option<RaisedKind>,
    },
    InitialGenerationFaultMismatch {
        site: u64,
        expected_raised: RaisedKind,
        actual_raised: Option<RaisedKind>,
    },
    UnexpectedFailureAfterAdmissionError,
    MissingInitialCheckFailure,
    ContinuedPassVerdictMismatch,
    UnconfirmedClaim,
    UnconsumedContinuedEvents {
        expected: usize,
        actual: usize,
    },
    UnconsumedContinuedRows {
        expected: usize,
        actual: usize,
    },
    UnexpectedTerminalAtSettle,
    SettleEmissionCount {
        expected: usize,
        actual: usize,
    },
    SettleTotalsMismatch {
        expected: (u64, u64, u64, u64, u64),
        actual: (u64, u64, u64, u64, u64),
    },
    ExpectedLivenessFailure {
        actual: String,
    },
    LivenessAtomFaultMismatch {
        expected_atom: String,
        actual_atom: String,
        expected_raised: RaisedKind,
        actual_raised: Option<RaisedKind>,
    },
    UnexpectedTerminalForFailure {
        actual: String,
    },
    FailureMismatch {
        expected: String,
        actual: String,
    },
    MissingAtomFaultEdge {
        action: u32,
        emission: u64,
    },
    AtomFaultDidNotRepeat {
        atom: String,
        expected_raised: RaisedKind,
    },
    InvalidStemParent {
        row: usize,
    },
    InvalidStopPathRoot {
        root: u64,
    },
    MissingCycleProperty {
        index: usize,
        count: usize,
    },
    IncompleteCycleStatus,
    UnfinishedCycleTotals,
    CyclePropertyName {
        expected: String,
        actual: String,
    },
    CycleInitialRoot {
        ordinal: u64,
    },
    InvalidCycleClose {
        close_to: u64,
    },
    CycleWithoutViewTurns,
    CycleTurnLeavesView {
        step: usize,
    },
    CycleDistinctOverflow {
        nodes: usize,
        distinct: u64,
    },
    EmptyCycleNodes,
    CycleStutterStateMismatch {
        step: usize,
    },
    MissingCycleTableauNode {
        step: usize,
        tableau: u32,
    },
    InvalidCycleTableauTransition {
        step: usize,
        tableau: u32,
        next_tableau: u32,
    },
    CycleTableauLiteralFailed {
        step: usize,
        tableau: u32,
    },
    CycleFairnessUnmet,
    CycleAcceptanceCount {
        expected: usize,
        actual: usize,
    },
    CycleAcceptanceWitness {
        witness: u64,
        close_to: u64,
    },
    WitnessPathEvalError {
        detail: String,
    },
    WitnessRootStateMismatch {
        ordinal: usize,
    },
    WitnessRootNotKept {
        ordinal: usize,
    },
    WitnessRootNotFound {
        ordinal: usize,
        generated: usize,
    },
    WitnessRootFailedChecks {
        ordinal: usize,
    },
    WitnessEdgeStateMismatch {
        action: u32,
        emission: u64,
    },
    WitnessEdgeNotKept {
        action: u32,
        emission: u64,
    },
    WitnessEdgeFailedChecks {
        action: u32,
        emission: u64,
    },
    WitnessEdgeNotFound {
        action: u32,
        emission: u64,
    },
    MissingStemEdge {
        step: usize,
    },
    EmptyStem,
    WitnessExpansionDidNotStop,
    ExpectedSafetyTemporalTerminal,
    SafetyTemporalWithView,
    InvalidSafetyTemporalInitial {
        ordinal: u64,
    },
    MissingSafetyTemporalProperty {
        index: usize,
        count: usize,
    },
    SafetyTemporalPropertyName {
        expected: String,
        actual: String,
    },
    SafetyTemporalDidNotFail {
        property: String,
    },
    MissingSafetyTemporalSchedule {
        index: usize,
    },
    WitnessNodeAlreadySeen {
        level: u64,
    },
}

impl fmt::Display for WitnessMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LiveStoppedStep => write!(f, "live search requested a claimed stopped step"),
            Self::IncompleteBatchInitState => write!(f, "batch Init state has unassigned variable"),
            Self::ActionSplitOrder { previous, split } => {
                write!(f, "action split went backward ({previous} -> {split})")
            }
            Self::EmissionCounterOverflow { split } => {
                write!(f, "emission counter overflowed on action split {split}")
            }
            Self::UnknownPackedState => write!(f, "packed state words absent from decoded table"),
            Self::AtomRankOutOfBounds { rank, len } => {
                write!(f, "scalar atom rank {rank} out of bounds for {len} atoms")
            }
            Self::ScalarIntOutOfRange { value } => {
                write!(f, "scalar integer word {value} outside signed 32-bit range")
            }
            Self::PassStateViolatesInvariant { invariant } => {
                write!(f, "supplied pass state violates invariant {invariant}")
            }
            Self::RegistersMismatch => write!(f, "claimed registers differ from interpreter state"),
            Self::ClaimedRowCount { expected, actual } => write!(
                f,
                "the claim says what {actual} rows of a path of {expected} started from"
            ),
            Self::SeenStatesMismatch { claimed, actual } => {
                write!(
                    f,
                    "seen states mismatch (claimed {claimed}, actual {actual})"
                )
            }
            Self::SeenStateMissing => {
                write!(f, "reached state missing from supplied seen set")
            }
            Self::GraphTotalsMismatch { logged, totals } => write!(
                f,
                "the state graph's log adds up to {logged:?}, the search to {totals:?}"
            ),
            Self::EmptyExpansionHistory => write!(f, "expansion history has no rows"),
            Self::UnsupportedSearchExit => write!(f, "unsupported search exit variant"),
            Self::ClosingTotalsUnavailable => write!(f, "closing totals unavailable"),
            Self::SuppliedSeenCount { seen, expected } => {
                write!(
                    f,
                    "supplied seen count {seen} differs from expected distinct {expected}"
                )
            }
            Self::DiscoveryCountMismatch { discoveries, seen } => {
                write!(
                    f,
                    "complete history discovery count {discoveries} differs from seen {seen}"
                )
            }
            Self::MissingDiscoveryCandidate => {
                write!(f, "discovery candidate missing from history")
            }
            Self::DiscoveryMissingFromSeen => {
                write!(f, "discovery state missing from supplied seen set")
            }
            Self::Print { claimed, actual } => {
                write!(
                    f,
                    "the claim prints {claimed:?} where the run prints {actual:?}"
                )
            }
            Self::UncheckedCount { claimed, count } => write!(
                f,
                "the claim leaves {claimed:?} successors of the failing action unchecked where the run leaves {count}"
            ),
            Self::UnmadePrints { count } => {
                write!(f, "the claim prints {count} lines the run does not come to")
            }
            Self::UnfinishedPassTotals => write!(f, "pass claim totals are not finished"),
            Self::MissingInitialTotals => write!(f, "claim missing initial state totals"),
            Self::LookupsAlreadyConfirmed => write!(f, "claim lookups were already confirmed"),
            Self::HistoryUnavailable => write!(f, "claim terminal carries no recorded history"),
            Self::NotStoppedExpansion => write!(f, "claim terminal is not a stopped expansion"),
            Self::ContinueEventsUnavailable => {
                write!(f, "claim outcome carries no continue events")
            }
            Self::UnexpectedContinuedViolation => {
                write!(f, "violation reported without continue cursor")
            }
            Self::ViolationBeforeEmission => {
                write!(f, "violation reported before any emitted state")
            }
            Self::ContinuedViolationPosition {
                row,
                emission,
                event,
            } => write!(
                f,
                "continued violation event #{event} does not match row {row} emission {emission}"
            ),
            Self::ContinuedViolationCheck {
                expected_index,
                expected_name,
                actual_index,
                actual_name,
            } => write!(
                f,
                "continued violation check mismatch (expected #{expected_index} {expected_name}, got #{actual_index} {actual_name})"
            ),
            Self::MissingHistoryRow { row, total_rows } => {
                write!(f, "history row {row} out of bounds for {total_rows} rows")
            }
            Self::RowEmissionCount {
                row,
                expected,
                actual,
            } => write!(
                f,
                "row {row} emission count mismatch (expected {expected}, got {actual})"
            ),
            Self::RowParent {
                row,
                expected,
                actual,
            } => write!(
                f,
                "row {row} parent mismatch (expected {expected:?}, got {actual})"
            ),
            Self::MissingRowEmission { emission, row_len } => {
                write!(
                    f,
                    "row emission {emission} out of bounds for {row_len} emissions"
                )
            }
            Self::SeenDiscoveryWithoutHistory { discovery } => {
                write!(
                    f,
                    "seen discovery {discovery} referenced without recorded history"
                )
            }
            Self::InvalidDiscoveryId { discovery } => {
                write!(f, "discovery id {discovery} out of index range")
            }
            Self::UnknownDiscovery { discovery } => {
                write!(f, "discovery {discovery} absent from claim")
            }
            Self::StandingIndexOverflow { at } => {
                write!(f, "row standing index {at} out of index range")
            }
            Self::PrunedStandingKept { at } => {
                write!(f, "successor {at} claimed pruned but kept by replay")
            }
            Self::MissingInitialCandidate { ordinal } => {
                write!(f, "initial candidate {ordinal} absent from claim")
            }
            Self::MissingExpansionRow { row } => {
                write!(f, "expansion row {row} absent from history")
            }
            Self::OccurrenceMismatch {
                expected_action,
                expected_emission,
                actual_action,
                actual_emission,
            } => write!(
                f,
                "candidate occurrence mismatch (expected action {expected_action} emission {expected_emission}, got action {actual_action} emission {actual_emission})"
            ),
            Self::CandidateStateMismatch { emission } => {
                write!(f, "candidate state mismatch at emission {emission}")
            }
            Self::CandidateAdmissionMismatch {
                emission,
                expected,
                actual,
            } => write!(
                f,
                "candidate admission mismatch at emission {emission} (expected {expected:?}, got {actual:?})"
            ),
            Self::UnexpectedCandidateStage { split } => {
                write!(f, "unexpected candidate stage for split {split:?}")
            }
            Self::UnexpectedViewFailure { stage } => {
                write!(f, "view failure disagreed with {stage} terminal")
            }
            Self::ViewFaultMismatch {
                expected_site,
                actual_site,
                expected_raised,
                actual_raised,
            } => write!(
                f,
                "view fault mismatch (expected site {expected_site} kind {expected_raised:?}, got site {actual_site} kind {actual_raised:?})"
            ),
            Self::UnexpectedGenerationFailure => {
                write!(f, "generation failure disagreed with claim terminal")
            }
            Self::MissingGenerationSplit => write!(f, "generation failure missing action split"),
            Self::GenerationOccurrenceMismatch {
                expected_action,
                expected_emission,
                actual_action,
                actual_emission,
            } => write!(
                f,
                "generation failure occurrence mismatch (expected action {expected_action} emission {expected_emission}, got action {actual_action} emission {actual_emission})"
            ),
            Self::InitialFailureDidNotRepeat => write!(f, "claimed initial failure did not repeat"),
            Self::UnexpectedTerminalInVerify => write!(f, "unexpected terminal in witness verify"),
            Self::ExpectedCycleTerminal => write!(f, "expected cycle terminal"),
            Self::ContinuedCycleHasEarlierEvents { count } => {
                write!(f, "continued cycle claim carries {count} earlier events")
            }
            Self::MissingLivenessPlan => write!(f, "liveness witness missing interpreter plan"),
            Self::StoppedStepWithoutExpansion => {
                write!(
                    f,
                    "stopped liveness step requested without expansion terminal"
                )
            }
            Self::ExpectedInitialAtomFault => write!(f, "expected initial atom fault terminal"),
            Self::InitialAtomFaultMismatch {
                expected_atom,
                actual_atom,
                expected_raised,
                actual_raised,
            } => write!(
                f,
                "initial atom fault mismatch (expected {expected_atom} {expected_raised:?}, got {actual_atom} {actual_raised:?})"
            ),
            Self::ExpectedInitialIncomplete => write!(f, "expected initial incomplete terminal"),
            Self::InitialIncompleteStateMismatch => {
                write!(f, "initial incomplete partial state mismatch")
            }
            Self::InitialIncompleteCountOverflow => {
                write!(f, "initial incomplete generated count overflow")
            }
            Self::InitialConstraintMismatch { index } => write!(
                f,
                "initial constraint {index} did not match the claimed fault"
            ),
            Self::InitialClassMismatch {
                expected_raised,
                actual_raised,
            } => write!(
                f,
                "initial check class mismatch (expected {expected_raised:?}, got {actual_raised:?})"
            ),
            Self::ExpectedInitialGenerationFault => {
                write!(f, "expected initial generation fault terminal")
            }
            Self::InitialGenerationFaultMismatch {
                site,
                expected_raised,
                actual_raised,
            } => write!(
                f,
                "initial generation fault mismatch (site {site}, expected {expected_raised:?}, got {actual_raised:?})"
            ),
            Self::UnexpectedFailureAfterAdmissionError => {
                write!(
                    f,
                    "initial check reported a failure after an admission error"
                )
            }
            Self::MissingInitialCheckFailure => {
                write!(f, "initial check ended without expected failure")
            }
            Self::ContinuedPassVerdictMismatch => {
                write!(f, "continued pass claim ended with non-pass verdict")
            }
            Self::UnconfirmedClaim => write!(f, "search finished with unconfirmed claim lookups"),
            Self::UnconsumedContinuedEvents { expected, actual } => write!(
                f,
                "continued events count mismatch at settle (expected {expected}, got {actual})"
            ),
            Self::UnconsumedContinuedRows { expected, actual } => write!(
                f,
                "continued rows count mismatch at settle (expected {expected}, got {actual})"
            ),
            Self::UnexpectedTerminalAtSettle => write!(f, "unexpected terminal at settle"),
            Self::SettleEmissionCount { expected, actual } => write!(
                f,
                "emission count mismatch at settle (expected {expected}, got {actual})"
            ),
            Self::SettleTotalsMismatch { expected, actual } => write!(
                f,
                "totals mismatch at settle (expected (init={}, gen={}, dist={}, queue={}, depth={}), got (init={}, gen={}, dist={}, queue={}, depth={}))",
                expected.0,
                expected.1,
                expected.2,
                expected.3,
                expected.4,
                actual.0,
                actual.1,
                actual.2,
                actual.3,
                actual.4
            ),
            Self::ExpectedLivenessFailure { actual } => {
                write!(f, "expected liveness failure, got {actual}")
            }
            Self::LivenessAtomFaultMismatch {
                expected_atom,
                actual_atom,
                expected_raised,
                actual_raised,
            } => write!(
                f,
                "liveness atom fault mismatch (expected {expected_atom} {expected_raised:?}, got {actual_atom} {actual_raised:?})"
            ),
            Self::UnexpectedTerminalForFailure { actual } => {
                write!(
                    f,
                    "non-failure claim terminal for interpreter failure {actual}"
                )
            }
            Self::FailureMismatch { expected, actual } => {
                write!(f, "failure mismatch (expected {expected}, got {actual})")
            }
            Self::MissingAtomFaultEdge { action, emission } => write!(
                f,
                "liveness atom fault edge (action {action}, emission {emission}) missing from last row"
            ),
            Self::AtomFaultDidNotRepeat {
                atom,
                expected_raised,
            } => write!(
                f,
                "liveness atom {atom} did not repeat fault {expected_raised:?}"
            ),
            Self::InvalidStemParent { row } => {
                write!(f, "invalid parent discovery in stem at row {row}")
            }
            Self::InvalidStopPathRoot { root } => {
                write!(f, "stop path root ordinal {root} out of index range")
            }
            Self::MissingCycleProperty { index, count } => {
                write!(
                    f,
                    "cycle property index {index} out of bounds for {count} checks"
                )
            }
            Self::IncompleteCycleStatus => write!(f, "cycle claim status is not complete"),
            Self::UnfinishedCycleTotals => write!(f, "cycle claim BFS totals are not finished"),
            Self::CyclePropertyName { expected, actual } => {
                write!(
                    f,
                    "cycle property name mismatch (expected {expected}, got {actual})"
                )
            }
            Self::CycleInitialRoot { ordinal } => {
                write!(f, "cycle initial root {ordinal} invalid or not admitted")
            }
            Self::InvalidCycleClose { close_to } => {
                write!(f, "cycle close index {close_to} out of index range")
            }
            Self::CycleWithoutViewTurns => {
                write!(
                    f,
                    "a cycle claim must give its turns under a VIEW, and only there"
                )
            }
            Self::CycleTurnLeavesView { step } => {
                write!(f, "a turn of the cycle ends in another view at step {step}")
            }
            Self::CycleDistinctOverflow { nodes, distinct } => write!(
                f,
                "cycle distinct states {nodes} exceed claimed distinct count {distinct}"
            ),
            Self::EmptyCycleNodes => write!(f, "cycle claim has no nodes"),
            Self::CycleStutterStateMismatch { step } => {
                write!(
                    f,
                    "cycle stutter edge at step {step} connects distinct states"
                )
            }
            Self::MissingCycleTableauNode { step, tableau } => {
                write!(f, "cycle step {step} tableau node {tableau} out of bounds")
            }
            Self::InvalidCycleTableauTransition {
                step,
                tableau,
                next_tableau,
            } => write!(
                f,
                "cycle step {step} invalid tableau transition ({tableau} -> {next_tableau})"
            ),
            Self::CycleTableauLiteralFailed { step, tableau } => {
                write!(f, "cycle step {step} tableau node {tableau} literal failed")
            }
            Self::CycleFairnessUnmet => write!(f, "cycle does not satisfy fairness obligations"),
            Self::CycleAcceptanceCount { expected, actual } => write!(
                f,
                "cycle acceptance witness count mismatch (expected {expected}, got {actual})"
            ),
            Self::CycleAcceptanceWitness { witness, close_to } => write!(
                f,
                "cycle acceptance witness {witness} invalid for cycle starting at {close_to}"
            ),
            Self::WitnessPathEvalError { detail } => {
                write!(
                    f,
                    "unexpected evaluation error walking witness path: {detail}"
                )
            }
            Self::WitnessRootStateMismatch { ordinal } => {
                write!(f, "witness initial state mismatch at ordinal {ordinal}")
            }
            Self::WitnessRootNotKept { ordinal } => {
                write!(f, "witness initial state at ordinal {ordinal} was not kept")
            }
            Self::WitnessRootNotFound { ordinal, generated } => write!(
                f,
                "witness initial ordinal {ordinal} not reached (generated {generated})"
            ),
            Self::WitnessRootFailedChecks { ordinal } => {
                write!(
                    f,
                    "witness initial state at ordinal {ordinal} failed safety checks"
                )
            }
            Self::WitnessEdgeStateMismatch { action, emission } => write!(
                f,
                "witness edge state mismatch at action {action} emission {emission}"
            ),
            Self::WitnessEdgeNotKept { action, emission } => write!(
                f,
                "witness edge target at action {action} emission {emission} was not kept"
            ),
            Self::WitnessEdgeFailedChecks { action, emission } => write!(
                f,
                "witness edge target at action {action} emission {emission} failed safety checks"
            ),
            Self::WitnessEdgeNotFound { action, emission } => write!(
                f,
                "witness edge occurrence (action {action}, emission {emission}) not found"
            ),
            Self::MissingStemEdge { step } => {
                write!(f, "witness stem missing edge at step {step}")
            }
            Self::EmptyStem => write!(f, "witness stem has no states"),
            Self::WitnessExpansionDidNotStop => {
                write!(f, "witness expansion of failing parent did not stop")
            }
            Self::ExpectedSafetyTemporalTerminal => {
                write!(f, "expected safety-temporal terminal")
            }
            Self::SafetyTemporalWithView => {
                write!(f, "safety-temporal witness cannot run under VIEW")
            }
            Self::InvalidSafetyTemporalInitial { ordinal } => {
                write!(
                    f,
                    "safety-temporal initial ordinal {ordinal} out of index range"
                )
            }
            Self::MissingSafetyTemporalProperty { index, count } => write!(
                f,
                "safety-temporal property index {index} out of bounds for {count} checks"
            ),
            Self::SafetyTemporalPropertyName { expected, actual } => write!(
                f,
                "safety-temporal property name mismatch (expected {expected}, got {actual})"
            ),
            Self::SafetyTemporalDidNotFail { property } => {
                write!(f, "safety-temporal path did not violate {property}")
            }
            Self::MissingSafetyTemporalSchedule { index } => {
                write!(f, "safety-temporal check {index} absent from schedule")
            }
            Self::WitnessNodeAlreadySeen { level } => {
                write!(f, "witness path node at level {level} was already seen")
            }
        }
    }
}

impl WitnessMismatch {
    pub(crate) fn into_fault(self) -> Fault {
        Fault::Internal(format!("{MISMATCH_PREFIX}: {self}"))
    }
}

/// Why a depth-first claim cannot stand where the search left the failing action's walk early
pub(super) const CUT_ACTION: &str =
    "a depth-first action whose effects or errors follow a check that raised";

pub(crate) fn mismatch() -> Fault {
    Fault::Internal(MISMATCH_PREFIX.into())
}

pub(super) fn require(ok: bool) -> R<()> {
    ok.then_some(()).ok_or_else(mismatch)
}

pub(super) fn check(ok: bool, reason: impl FnOnce() -> WitnessMismatch) -> R<()> {
    ok.then_some(()).ok_or_else(|| reason().into_fault())
}

/// Where the totals of an expanded state come from
pub(super) enum RowPlan {
    /// The run expands every state, so it counts them itself
    Counted,
    /// The run expands only the state the claimed search stopped in, whose totals these are
    Claimed(claimed::ClaimTotals),
}

/// What to do with a successor the constraints keep
pub(super) enum Take {
    /// Keep it unless the run's own seen set holds it
    Admit,
    /// Check it repeats `prior`, a discovery outside the states the run keeps
    Repeats { discovery: u64, prior: List<Value> },
}

/// What the search made of a successor TLC's replay of the failing step meets
pub(super) enum RowStanding {
    /// It stood for no discovery before the row, or the run's own seen set tells
    New,
    /// It repeated a discovery, whose key the replay of the row has checked
    CheckedRepeat,
    /// The search says it repeats this discovery, whose key is still to be checked
    Repeats(List<Value>),
}

/// A failure the evidence agrees with, which only [`Evidence::accept`] gives. Nothing else can
/// be recovered or reported as the check's verdict
pub(super) struct VerifiedFailure(Failure);

impl VerifiedFailure {
    pub(super) fn into_failure(self) -> Failure {
        self.0
    }

    /// The false invariant TLC's call-stack replay of this failure goes past, which the
    /// evidence confirmed when the search went past it
    pub(super) fn replayed_step(&self) -> ContinueStep {
        ContinueStep(())
    }
}

impl Deref for VerifiedFailure {
    type Target = Failure;

    fn deref(&self) -> &Failure {
        &self.0
    }
}

/// Proof that the evidence holds the false invariant `--continue` goes past, given by
/// [`Evidence::violation`]
pub(super) struct ContinueStep(());

/// What each step of a run is checked against. A run with nothing to agree with costs nothing:
/// every method of [`Live`] is empty
pub(super) trait Evidence: Sized {
    /// Whether the run searches on its own, so it may expand in parallel, stop at a limit and
    /// record its graph
    const LIVE: bool;

    /// Whether the claimed search deepened iteratively
    fn deepened(&self) -> bool;

    /// Whether the run feeds the state dump and coverage as it goes. A claimed search's
    /// history gives them instead, but holds nothing of one that stopped in Init, which the
    /// run repeats whole
    fn feeds_graph(&self) -> R<bool>;

    /// Goes on to the next expanded state, kept state `parent`
    fn begin_row(&mut self, parent: u32) -> R<()>;

    fn row_plan(&self) -> RowPlan;

    /// What to do with the next successor
    fn take(&self) -> R<Take>;

    /// Checks the next state, built by the action `split` or by Init, and what became of it
    fn candidate(
        &mut self,
        b: crate::value::Budget<'_>,
        state: State<'_>,
        split: Option<u64>,
        admission: Admission,
    ) -> R<()>;

    /// Passes a successor of the action `split` which a later error of Next left unchecked
    fn dropped(&mut self, split: u64) -> R<()>;

    /// Whether the depth-first search left the failing action's walk before its last successor
    fn cut(&self) -> R<bool>;

    /// Checks that the failing action gave `count` successors after the one that failed, and adds
    /// the ones the depth-first search did not come to. Those may have effects, which it never
    /// made, where `observable`
    fn unchecked(&mut self, count: u64, observable: bool) -> R<()>;

    /// Checks that an error generating a successor, or a constraint's error on one, was met in
    /// the action `split`
    fn generated(&mut self, split: Option<u64>) -> R<()>;

    /// Checks the VIEW's `error` on the next state, as [`Evidence::candidate`]
    fn failed_view(
        &mut self,
        b: crate::value::Budget<'_>,
        state: State<'_>,
        split: Option<u64>,
        error: &Fault,
    ) -> R<()>;

    /// Notes the `error` that listing a value of the next successor for its fingerprint raised
    fn failed_fingerprint(&mut self, error: &Fault) -> R<()>;

    /// Check a constraint error on the initial candidate before admission
    fn failed_constraint(
        &mut self,
        m: &Machine<'_>,
        state: State<'_>,
        index: usize,
        raised: CheckRaised,
    ) -> R<()>;

    /// Checks that invariant `index` is the next one the search went past
    fn violation(&mut self, index: Ordinal<Invariant>, name: &str) -> R<ContinueStep>;

    /// What the search made of successor `at` of the failing step, which is `t`
    fn standing(&self, b: crate::value::Budget<'_>, at: u64, t: &List<Value>) -> R<RowStanding>;

    /// The error the claimed search met in TLC's liveness step on `from`, just expanded again
    fn raised_step<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
    ) -> R<Option<Expansion>>;

    /// How the claimed search's liveness step on `from` ended after a failure stopped its
    /// expansion
    fn stopped_step<'p>(s: &Search<'_, 'p, Self>, plan: &Plan<'p>, from: u32) -> R<SecondError>;

    /// Checks the temporal predicate that raised on an initial state, where Init's first pass
    /// stops before the state's own checks
    fn initial_atom(s: &Search<'_, '_, Self>, error: &InitAtomError) -> R<()>;

    /// Checks an Init that left a variable of the state `vars` unassigned
    fn initial_incomplete(s: &Search<'_, '_, Self>, vars: &[Option<Value>]) -> R<()>;

    /// Checks the TLC error Init itself raised
    fn initial_raised(s: &Search<'_, '_, Self>, error: &Fault) -> R<()>;

    /// Checks what stopped Init's first pass at an initial state: `failure`, or an error of the
    /// VIEW or a constraint where there is none
    fn initial_check(s: &Search<'_, '_, Self>, failure: Option<Failure>) -> R<()>;

    /// Checks the class `raised` that Init's second pass repeated the error of
    /// [`Self::initial_check`] with, once values have the sources that decide it
    fn initial_class(s: &Search<'_, '_, Self>, raised: CheckRaised) -> R<()>;

    /// Checks the failure the search stopped at, after which its effects may run
    fn accept(s: &Search<'_, '_, Self>, failure: Failure) -> R<VerifiedFailure>;

    /// Checks that a search which ended with `verdict` left nothing of the evidence unconfirmed
    fn finish(s: &Search<'_, '_, Self>, verdict: &Verdict) -> R<()>;
}

/// A run that searches on its own
pub(super) struct Live;

impl Evidence for Live {
    const LIVE: bool = true;

    #[inline]
    fn deepened(&self) -> bool {
        false
    }

    #[inline]
    fn feeds_graph(&self) -> R<bool> {
        Ok(true)
    }

    #[inline]
    fn begin_row(&mut self, _: u32) -> R<()> {
        Ok(())
    }

    #[inline]
    fn row_plan(&self) -> RowPlan {
        RowPlan::Counted
    }

    #[inline]
    fn take(&self) -> R<Take> {
        Ok(Take::Admit)
    }

    #[inline]
    fn candidate(
        &mut self,
        _: crate::value::Budget<'_>,
        _: State<'_>,
        _: Option<u64>,
        _: Admission,
    ) -> R<()> {
        Ok(())
    }

    #[inline]
    fn dropped(&mut self, _: u64) -> R<()> {
        Ok(())
    }

    #[inline]
    fn cut(&self) -> R<bool> {
        Ok(false)
    }

    #[inline]
    fn unchecked(&mut self, _: u64, _: bool) -> R<()> {
        Ok(())
    }

    #[inline]
    fn generated(&mut self, _: Option<u64>) -> R<()> {
        Ok(())
    }

    #[inline]
    fn failed_view(
        &mut self,
        _: crate::value::Budget<'_>,
        _: State<'_>,
        _: Option<u64>,
        _: &Fault,
    ) -> R<()> {
        Ok(())
    }

    #[inline]
    fn failed_fingerprint(&mut self, _: &Fault) -> R<()> {
        Ok(())
    }

    fn failed_constraint(
        &mut self,
        _: &Machine<'_>,
        _: State<'_>,
        _: usize,
        _: CheckRaised,
    ) -> R<()> {
        Ok(())
    }

    #[inline]
    fn violation(&mut self, _: Ordinal<Invariant>, _: &str) -> R<ContinueStep> {
        Ok(ContinueStep(()))
    }

    #[inline]
    fn standing(&self, _: crate::value::Budget<'_>, _: u64, _: &List<Value>) -> R<RowStanding> {
        Ok(RowStanding::New)
    }

    #[inline]
    fn raised_step<'p>(
        &self,
        _: &Machine<'p>,
        _: &Plan<'p>,
        _: &List<Value>,
    ) -> R<Option<Expansion>> {
        Ok(None)
    }

    fn stopped_step<'p>(_: &Search<'_, 'p, Self>, _: &Plan<'p>, _: u32) -> R<SecondError> {
        // only a claimed search leaves its liveness step to the evidence
        Err(WitnessMismatch::LiveStoppedStep.into_fault())
    }

    #[inline]
    fn initial_atom(_: &Search<'_, '_, Self>, _: &InitAtomError) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_incomplete(_: &Search<'_, '_, Self>, _: &[Option<Value>]) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_raised(_: &Search<'_, '_, Self>, _: &Fault) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_check(_: &Search<'_, '_, Self>, _: Option<Failure>) -> R<()> {
        Ok(())
    }

    #[inline]
    fn initial_class(_: &Search<'_, '_, Self>, _: CheckRaised) -> R<()> {
        Ok(())
    }

    #[inline]
    fn accept(_: &Search<'_, '_, Self>, failure: Failure) -> R<VerifiedFailure> {
        Ok(VerifiedFailure(failure))
    }

    #[inline]
    fn finish(_: &Search<'_, '_, Self>, _: &Verdict) -> R<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use warpspec_abi::wire::claim;

    use super::{MISMATCH_PREFIX, WitnessMismatch, check, cursor::Cursor, words::StateWords};
    use crate::error::Fault;

    fn internal_message(res: Result<impl std::fmt::Debug, Fault>) -> String {
        match res {
            Err(Fault::Internal(msg)) => msg,
            other => panic!("expected Fault::Internal, got {other:?}"),
        }
    }

    #[test]
    fn distinct_witness_checks_report_distinct_informative_reasons() {
        let mut cursor = Cursor::default();
        assert_eq!(cursor.advance(2).unwrap(), 0);
        let split_order = internal_message(cursor.advance(1));

        let packed = StateWords::Packed(HashMap::new());
        let missing_packed = internal_message(packed.decode(&[42]));

        let scalar = StateWords::Scalar(Vec::new());
        let bad_atom = internal_message(scalar.decode(&[(2u64 << 32) | 5]));
        let bad_int = internal_message(scalar.decode(&[i64::from(i32::MAX) as u64 + 1]));

        let admission_err = internal_message(check(false, || {
            WitnessMismatch::CandidateAdmissionMismatch {
                emission: 3,
                expected: claim::Admission::New,
                actual: claim::Admission::Pruned,
            }
        }));
        let failure_err = internal_message(check(false, || WitnessMismatch::FailureMismatch {
            expected: "invariant #0 Inv (violated)".into(),
            actual: "action property #0 P (violated)".into(),
        }));
        let totals_err = internal_message(check(false, || WitnessMismatch::SettleTotalsMismatch {
            expected: (2, 4, 3, 1, 2),
            actual: (2, 5, 3, 1, 2),
        }));
        let seen_missing_err = internal_message(check(false, || WitnessMismatch::SeenStateMissing));

        let messages = [
            &split_order,
            &missing_packed,
            &bad_atom,
            &bad_int,
            &admission_err,
            &failure_err,
            &totals_err,
            &seen_missing_err,
        ];
        for msg in &messages {
            assert!(
                msg.starts_with(&format!("{MISMATCH_PREFIX}: ")),
                "missing prefix: {msg}"
            );
        }
        assert!(split_order.contains("2 -> 1"), "{split_order}");
        assert!(missing_packed.contains("packed state"), "{missing_packed}");
        assert!(bad_atom.contains("atom rank 5"), "{bad_atom}");
        assert!(bad_int.contains("signed 32-bit"), "{bad_int}");
        assert!(
            admission_err.contains("emission 3")
                && admission_err.contains("New")
                && admission_err.contains("Pruned"),
            "{admission_err}"
        );
        assert!(
            failure_err.contains("invariant #0 Inv")
                && failure_err.contains("action property #0 P"),
            "{failure_err}"
        );
        assert!(
            totals_err.contains("gen=4") && totals_err.contains("gen=5"),
            "{totals_err}"
        );

        let unique: std::collections::HashSet<&str> = messages.iter().map(|s| s.as_str()).collect();
        assert_eq!(unique.len(), messages.len());
    }
}
