//! Closed registry of typed pipeline refusal rules
//!
//! Every [`DeclineReason::UnsupportedFeature`] names a [`DeclineRule`] variant beside its text,
//! so tests and downstream tools match typed rules directly instead of scraping prose. The
//! other reasons are typed by their own [`DeclineReason`] variant. Every variant listed in
//! [`DeclineRule::ALL`] is paired with a triggering spec and a passing neighbor in
//! `crates/gen/tests/refusal_neighbors.rs`.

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
    /// No state the search generates gives a variable a value, or there is no variable
    ValuelessVariable,
    /// The VIEW holds a function whose domain changes across states
    ViewOfChangingDomain,
    /// A large set of initial states has a filter that needs more than bounded scalar work
    LargeInitialFilter,
    /// An operand has values of different shapes where the operation needs one
    VaryingShape,
    /// An operand must be known while compiling and is known only at run time
    RuntimeOperand,
    /// A set or function TLC may hold unevaluated, used where that changes the answer
    LazyValue,
    /// An operand is of a sort the operation does not take, whose TLC error is not compiled
    OperandSort,
    /// The operation compares values that TLC may fail to compare or order
    IncomparableOperands,
    /// A call, operator argument or Java method has no proven evaluation plan
    UnprovenOperation,
    /// An action form is evaluated on the intermediate state of an action composition or a universal action
    IntermediateState,
    /// A TLC register, Assert or other effect runs where its order or result is not compiled
    EffectPlacement,
    /// An evaluation certainly fails where the compiled model has no matching TLC error
    CertainFailure,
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
        Self::ValuelessVariable,
        Self::ViewOfChangingDomain,
        Self::LargeInitialFilter,
        Self::VaryingShape,
        Self::RuntimeOperand,
        Self::LazyValue,
        Self::OperandSort,
        Self::IncomparableOperands,
        Self::UnprovenOperation,
        Self::IntermediateState,
        Self::EffectPlacement,
        Self::CertainFailure,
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
            Self::ValuelessVariable => "valueless-variable",
            Self::ViewOfChangingDomain => "view-of-changing-domain",
            Self::LargeInitialFilter => "large-initial-filter",
            Self::VaryingShape => "varying-shape",
            Self::RuntimeOperand => "runtime-operand",
            Self::LazyValue => "lazy-value",
            Self::OperandSort => "operand-sort",
            Self::IncomparableOperands => "incomparable-operands",
            Self::UnprovenOperation => "unproven-operation",
            Self::IntermediateState => "intermediate-state",
            Self::EffectPlacement => "effect-placement",
            Self::CertainFailure => "certain-failure",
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
            Self::ValuelessVariable => "a variable no generated state gives a value",
            Self::ViewOfChangingDomain => "a VIEW of a function whose domain changes",
            Self::LargeInitialFilter => "a large initial filter the compiler does not run",
            Self::VaryingShape => "a value whose shape varies across states",
            Self::RuntimeOperand => "an operand known only at run time",
            Self::LazyValue => "a lazy set or function whose TLC form matters",
            Self::OperandSort => "an operand of a sort the operation does not take",
            Self::IncomparableOperands => "operands TLC may not compare",
            Self::UnprovenOperation => "an operation without a proven evaluation plan",
            Self::IntermediateState => "an action form on an intermediate state",
            Self::EffectPlacement => "an effect the compiler cannot place as TLC does",
            Self::CertainFailure => "an evaluation that certainly fails",
        }
    }

    /// Build a [`DeclineReason`] for this rule using its canonical message
    pub fn into_reason(self) -> DeclineReason {
        DeclineReason::UnsupportedFeature {
            rule: self,
            why: self.message().to_owned(),
        }
    }

    /// Build a [`DeclineReason`] for this rule with site-specific detail text
    pub fn with_detail(self, detail: impl Into<String>) -> DeclineReason {
        DeclineReason::UnsupportedFeature {
            rule: self,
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
