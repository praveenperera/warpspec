//! Closed registry of typed pipeline refusal rules
//!
//! Every refusal site in analysis, symmetry, and lowering emits a [`DeclineRule`] variant
//! rather than an ad-hoc free-text string, so tests and downstream tools match typed rules
//! directly instead of scraping prose. Every variant listed in [`DeclineRule::ALL`] is paired
//! with a triggering spec and a passing neighbor in `crates/gen/tests/refusal_neighbors.rs`.

use std::fmt;

use super::admission::DeclineReason;

/// A registered compiler refusal rule
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclineRule {
    /// The specification states no initial predicate
    MissingInit,
    /// The specification states no next-state action
    MissingNext,
    /// A captured binding in an action, invariant, property, or liveness atom is deferred
    DeferredCapture,
    /// A reached expression uses syntax or a recursive function shape the compiler declines
    UnsupportedSyntax,
    /// An action-level operator appears in an unsupported entry position such as Init
    UnsupportedActionEntry,
    /// Action composition is combined with action constraints or `[][A]_v` properties
    ActionCompositionWithOuterChecks,
    /// A temporal property reached compilation without a startup liveness plan
    MissingLivenessPlan,
    /// A SYMMETRY group is invalid or its permutation image table exceeds the compiled limit
    SymmetryUnsupported,
    /// Interned state storage combined with a SYMMETRY over typed or non-model values
    SymmetryTypedModelIntern,
    /// A function register domain exceeds the 64-entry single-word key mask
    FunctionDomainLimit,
    /// A lowered temporary, universe, or runtime table exceeds a static lowering capacity limit
    LoweringCapacityLimit,
    /// A function domain sort has no register key representation on the selected target
    UnsupportedFunctionDomainSort,
    /// A GPU target refused the lowered module or its check metadata
    GpuTargetRefusal,
    /// Init stopped with an error after generating states on a target that cannot replay it
    InitPartialFault,
    /// Initial VIEW evaluation stopped on a trap or unclassified fault
    InitViewTrap,
    /// A pruned initial state fell outside the model's packed layout
    PrunedInitOutsideLayout,
    /// Lowering encountered incompatible or unrepresentable register or layout forms
    IncompatibleRegisterForm,
}

impl DeclineRule {
    /// Every registered refusal rule, verified exhaustively by the passing-neighbor test suite
    pub const ALL: &'static [DeclineRule] = &[
        Self::MissingInit,
        Self::MissingNext,
        Self::DeferredCapture,
        Self::UnsupportedSyntax,
        Self::UnsupportedActionEntry,
        Self::ActionCompositionWithOuterChecks,
        Self::MissingLivenessPlan,
        Self::SymmetryUnsupported,
        Self::SymmetryTypedModelIntern,
        Self::FunctionDomainLimit,
        Self::LoweringCapacityLimit,
        Self::UnsupportedFunctionDomainSort,
        Self::GpuTargetRefusal,
        Self::InitPartialFault,
        Self::InitViewTrap,
        Self::PrunedInitOutsideLayout,
        Self::IncompatibleRegisterForm,
    ];

    /// Stable machine-readable identifier for this refusal rule
    pub const fn code(self) -> &'static str {
        match self {
            Self::MissingInit => "missing-init",
            Self::MissingNext => "missing-next",
            Self::DeferredCapture => "deferred-capture",
            Self::UnsupportedSyntax => "unsupported-syntax",
            Self::UnsupportedActionEntry => "unsupported-action-entry",
            Self::ActionCompositionWithOuterChecks => "action-composition-with-outer-checks",
            Self::MissingLivenessPlan => "missing-liveness-plan",
            Self::SymmetryUnsupported => "symmetry-unsupported",
            Self::SymmetryTypedModelIntern => "symmetry-typed-model-intern",
            Self::FunctionDomainLimit => "function-domain-limit",
            Self::LoweringCapacityLimit => "lowering-capacity-limit",
            Self::UnsupportedFunctionDomainSort => "unsupported-function-domain-sort",
            Self::GpuTargetRefusal => "gpu-target-refusal",
            Self::InitPartialFault => "init-partial-fault",
            Self::InitViewTrap => "init-view-trap",
            Self::PrunedInitOutsideLayout => "pruned-init-outside-layout",
            Self::IncompatibleRegisterForm => "incompatible-register-form",
        }
    }

    /// Canonical human-readable description for this refusal rule
    pub const fn message(self) -> &'static str {
        match self {
            Self::MissingInit => "the specification states no initial predicate",
            Self::MissingNext => "the specification states no next-state action",
            Self::DeferredCapture => "a captured binding is deferred",
            Self::UnsupportedSyntax => "a TLA+ construct not lowered by the compiled pipeline",
            Self::UnsupportedActionEntry => "an unsupported action entry",
            Self::ActionCompositionWithOuterChecks => {
                "action composition with checks on the outer step"
            }
            Self::MissingLivenessPlan => "a temporal property without a startup liveness plan",
            Self::SymmetryUnsupported => "an unsupported SYMMETRY group or image table",
            Self::SymmetryTypedModelIntern => "SYMMETRY over typed or non-model values",
            Self::FunctionDomainLimit => "a function over more than 64 values of one kind",
            Self::LoweringCapacityLimit => "a lowered temporary or table exceeds static capacity",
            Self::UnsupportedFunctionDomainSort => "a function on an unsupported domain sort",
            Self::GpuTargetRefusal => "a GPU target refused the lowered module",
            Self::InitPartialFault => "an Init that stops with an error after initial states",
            Self::InitViewTrap => "initial VIEW evaluation stopped on a trap",
            Self::PrunedInitOutsideLayout => "a pruned initial row outside the model's layout",
            Self::IncompatibleRegisterForm => "incompatible or unrepresentable register form",
        }
    }

    /// Build a [`DeclineReason`] for this rule using its canonical message
    pub fn into_reason(self) -> DeclineReason {
        DeclineReason::UnsupportedFeature {
            rule: Some(self),
            why: self.message().to_owned(),
        }
    }

    /// Build a [`DeclineReason`] for this rule with site-specific detail text
    pub fn with_detail(self, detail: impl Into<String>) -> DeclineReason {
        DeclineReason::UnsupportedFeature {
            rule: Some(self),
            why: detail.into(),
        }
    }
}

impl fmt::Display for DeclineRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message())
    }
}

impl From<DeclineRule> for DeclineReason {
    fn from(rule: DeclineRule) -> Self {
        rule.into_reason()
    }
}
