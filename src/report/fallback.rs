//! The compiled attempt, independent of which engine ultimately answered.
use serde::Serialize;
use serde_json::{Value, json};
use std::time::Duration;
use warpspec_abi::{TrapClass, TrapReason, wire::claim::TrapStage};
use warpspec_gen::pipeline::DeclineReason;
use warpspec_interp::CompileDecline;
use warpspec_lir::ir::Misfit;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Route {
    Graph,
    Continue,
    TlcRuntime,
    BehaviorFiles,
    Stateless,
    Interpreter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Decline {
    InternOrder,
    OpaqueValue,
    SharedUnionInRegister,
    SharedNames,
    CacheFilled,
    DetachedEval,
    QueueStopped,
    RuntimeEffectsDenied,
    ActionSplit,
    UnresolvedCheck,
    Permutation,
    Expansion,
    InitialEvaluation,
    IntegerWidth,
    IdentitySensitive,
    StartupAdmission,
    UnsupportedEffect,
    UnboundedRecursion,
    InternedHandle,
    LayoutLimit,
    ResourceLimit,
    UnboundedSet,
    UnsupportedFeature,
    DeviceLiveness,
    UncompiledTemporal,
    ViewMembership,
    Runner,
}

impl From<&CompileDecline> for Decline {
    fn from(reason: &CompileDecline) -> Self {
        match reason {
            CompileDecline::InternOrder => Self::InternOrder,
            CompileDecline::OpaqueValue(_) => Self::OpaqueValue,
            CompileDecline::SharedUnionInRegister => Self::SharedUnionInRegister,
            CompileDecline::SharedNames => Self::SharedNames,
            CompileDecline::CacheFilled => Self::CacheFilled,
            CompileDecline::DetachedEval => Self::DetachedEval,
            CompileDecline::QueueStopped => Self::QueueStopped,
            CompileDecline::RuntimeEffectsDenied => Self::RuntimeEffectsDenied,
            CompileDecline::ActionSplit => Self::ActionSplit,
            CompileDecline::UnresolvedCheck => Self::UnresolvedCheck,
            CompileDecline::Permutation(_) => Self::Permutation,
        }
    }
}

impl From<&DeclineReason> for FallbackKind {
    fn from(reason: &DeclineReason) -> Self {
        Self::Declined(match reason {
            DeclineReason::Expansion(_) => Decline::Expansion,
            DeclineReason::Budget { .. } => return Self::Budget,
            DeclineReason::InitialEvaluation => Decline::InitialEvaluation,
            DeclineReason::IntegerWidth => Decline::IntegerWidth,
            DeclineReason::IdentitySensitive { .. } => Decline::IdentitySensitive,
            DeclineReason::StartupAdmission { .. } => Decline::StartupAdmission,
            DeclineReason::UnsupportedEffect { .. } => Decline::UnsupportedEffect,
            DeclineReason::UnboundedRecursion { .. } => Decline::UnboundedRecursion,
            DeclineReason::InternedHandle { .. } => Decline::InternedHandle,
            DeclineReason::LayoutLimit { .. } | DeclineReason::StateWidth { .. } => {
                Decline::LayoutLimit
            }
            DeclineReason::ResourceLimit { .. } => Decline::ResourceLimit,
            DeclineReason::UnboundedSet { .. } => Decline::UnboundedSet,
            DeclineReason::UnsupportedFeature { .. } => Decline::UnsupportedFeature,
            DeclineReason::DeviceLiveness(_) => Decline::DeviceLiveness,
            DeclineReason::UncompiledTemporal { .. } => Decline::UncompiledTemporal,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FallbackKind {
    Routed(Route),
    Declined(Decline),
    Trapped(TrapReason, Option<TrapStage>),
    Unsupported,
    Unsettled,
    Encoding(Option<TrapStage>),
    Limit,
    Budget,
}

impl FallbackKind {
    pub(crate) fn encoding(reason: Option<TrapReason>, stage: Option<TrapStage>) -> Self {
        match reason {
            Some(trap) => Self::Trapped(trap, stage),
            None => Self::Encoding(stage),
        }
    }

    fn legacy_class(self) -> &'static str {
        match self {
            Self::Routed(_) | Self::Declined(_) => "declined",
            Self::Unsupported => "unsupported",
            Self::Unsettled => "unsettled",
            Self::Encoding(_) => "encoding",
            Self::Limit | Self::Budget => "limit",
            Self::Trapped(reason, _) => match reason.class() {
                TrapClass::Encoding => "encoding",
                TrapClass::Unsupported => "unsupported",
                TrapClass::Unsettled => "unsettled",
            },
        }
    }

    pub(super) fn describe(self) -> Value {
        let (outcome, reason, stage) = match self {
            Self::Routed(route) => ("routed", json!(route), None),
            Self::Declined(Decline::ResourceLimit) => {
                ("limit", json!(Decline::ResourceLimit), None)
            }
            Self::Declined(why) => ("declined", json!(why), None),
            Self::Trapped(trap, stage) => ("trapped", json!(trap.as_wire()), stage),
            Self::Encoding(stage) => ("encoding", Value::Null, stage),
            Self::Unsupported => ("unsupported", Value::Null, None),
            Self::Unsettled => ("unsettled", Value::Null, None),
            Self::Limit => ("limit", json!("deadline"), None),
            Self::Budget => ("limit", json!("budget"), None),
        };
        json!({"outcome": outcome, "reason": reason, "stage": stage})
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Fallback {
    pub(crate) kind: FallbackKind,
    pub(crate) why: String,
    /// The value that did not fit, where an encoding stop names it
    pub(crate) misfit: Option<Misfit>,
}

impl Fallback {
    pub(crate) fn startup(reason: &CompileDecline) -> Self {
        Self::new(FallbackKind::Declined(reason.into()), reason.to_string())
    }

    pub(crate) fn new(kind: FallbackKind, why: String) -> Self {
        Self {
            kind,
            why,
            misfit: None,
        }
    }

    /// The fallback of a run that stopped at `stage` on a value that did not fit, `misfit`
    /// where the run named it
    pub(crate) fn misfit(stage: Option<TrapStage>, why: String, misfit: Option<Misfit>) -> Self {
        Self {
            misfit,
            ..Self::new(FallbackKind::Encoding(stage), why)
        }
    }

    pub(super) fn describe(&self, tier0: &mut Value) {
        tier0["reason"] = json!(self.why);
        tier0["fallback_kind"] = json!(self.kind.legacy_class());
        if let FallbackKind::Trapped(trap, _) = self.kind {
            tier0["fallback_trap"] = json!(trap.as_wire());
        }
    }
}

/// Overall agreement status when both tier 0 and the compiled engine run to completion
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CompareStatus {
    Agreed,
    Mismatch,
    BothStopped,
}

/// Typed reason why tier 0 and the compiled engine disagreed under comparison mode
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CompareMismatch {
    Verdict,
    Counts,
    Postcondition,
    CompiledUnanswered,
    Tier0Unanswered,
    Dispute,
    SourcesChanged,
}

/// Typed outcome of the tier-0 probe in comparison mode
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Tier0CompareOutcome {
    Answered,
    Dispute,
    EffectsBlocked,
    SourcesChanged,
    Limit,
    Unsupported,
    Fault,
    Stopped,
}

/// Typed outcome of the compiled engine in comparison mode
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CompiledCompareOutcome {
    Answered,
    Declined,
    EncodingOverflow,
    Fault,
    Paused,
    Stopped,
}

/// Search totals compared across tier 0 and the compiled engine
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub(crate) struct CompareCounts {
    pub(crate) distinct: u64,
    pub(crate) generated: u64,
    pub(crate) depth: u64,
}

/// Tier-0 side of a cross-engine comparison
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Tier0CompareSide {
    pub(crate) outcome: Tier0CompareOutcome,
    pub(crate) verdict: Option<&'static str>,
    pub(crate) counts: Option<CompareCounts>,
    pub(crate) elapsed: Duration,
}

/// Compiled side of a cross-engine comparison
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CompiledCompareSide {
    pub(crate) outcome: CompiledCompareOutcome,
    pub(crate) verdict: Option<&'static str>,
    pub(crate) counts: Option<CompareCounts>,
}

/// Typed diagnostic record of a dual-engine comparison run
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CompareReport {
    pub(crate) status: CompareStatus,
    pub(crate) mismatch: Option<CompareMismatch>,
    pub(crate) tier0: Tier0CompareSide,
    pub(crate) compiled: CompiledCompareSide,
}

impl CompareReport {
    /// Serializes the comparison record. Stopped reports omit verdicts and counts so no part of
    /// an answer leaks through a stopped report
    pub(super) fn describe(&self, stopped: bool) -> Value {
        let mut tier0 = json!({
            "outcome": self.tier0.outcome,
            "seconds": self.tier0.elapsed.as_secs_f64(),
        });
        let mut compiled = json!({
            "outcome": self.compiled.outcome,
        });
        if !stopped {
            if let Some(verdict) = self.tier0.verdict {
                tier0["verdict"] = json!(verdict);
            }
            if let Some(counts) = self.tier0.counts {
                tier0["counts"] = json!(counts);
            }
            if let Some(verdict) = self.compiled.verdict {
                compiled["verdict"] = json!(verdict);
            }
            if let Some(counts) = self.compiled.counts {
                compiled["counts"] = json!(counts);
            }
        }
        json!({
            "status": self.status,
            "mismatch": self.mismatch,
            "tier0": tier0,
            "compiled": compiled,
        })
    }
}
