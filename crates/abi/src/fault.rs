//! Typed fault classification splitting encoding limits, core TLC evaluation errors, false
//! `Assert`, standard-module errors, `CONSTRAINT` errors, and `ACTION_CONSTRAINT` errors.

/// Low 2-bit mask selecting the base fault kind.
pub const FAULT_KIND_MASK: u32 = 3;

/// Base fault code: value fell outside the state encoding (warpspec limit).
pub const FAULT_OVERFLOW: u32 = 1;
/// Base fault code: TLC evaluation error (or standard-module error when [`FAULT_MODULE`] is set).
pub const FAULT_EVAL: u32 = 2;
/// Base fault code: `Assert(FALSE, _)` evaluated to false.
pub const FAULT_ASSERT: u32 = 3;

/// Stage flag: fault raised evaluating a state `CONSTRAINT` on the built successor.
pub const FAULT_CONSTRAINT: u32 = 4;
/// Stage flag: fault raised evaluating an `ACTION_CONSTRAINT` on `(source, successor)`.
pub const FAULT_ACTION_CONSTRAINT: u32 = 8;
/// Mask for either pruning check stage (`FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT`).
pub const FAULT_PRUNING: u32 = FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT;

/// Flag set beside [`FAULT_EVAL`] when a standard module's operator raised the error (TLC BFS
/// exit 255 rather than core evaluator exit 75).
pub const FAULT_MODULE: u32 = 16;

/// Flag set beside [`FAULT_EVAL`] when evaluating an unassigned primed variable raised
/// `EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR` (exit 151 on an initial state's liveness atom).
pub const FAULT_UNDEFINED: u32 = 32;

/// Flag set beside [`FAULT_EVAL`] when the generator cannot prove whether TLC
/// reaches an evaluation error or which exit code it returns
pub const FAULT_UNKNOWN: u32 = 64;

/// Mask of every defined bit in a wire `fault` code.
pub const FAULT_VALID_MASK: u32 =
    FAULT_KIND_MASK | FAULT_PRUNING | FAULT_MODULE | FAULT_UNDEFINED | FAULT_UNKNOWN;

/// Underlying cause of a fault, independent of which check stage raised it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultCause {
    /// A value fell outside warpspec's state encoding (not a TLC error).
    EncodingLimit,
    /// Core TLC evaluator error (BFS exit 75).
    EvalError,
    /// False `Assert(FALSE, _)` (BFS exit 14).
    AssertFalse,
    /// Standard module operator error, e.g. `\div` by zero (BFS exit 255).
    ModuleError,
    /// Unassigned identifier/prime error (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, exit 151
    /// on an initial state's liveness atom, exit 75 in `Next`, exit 255 in non-initial liveness).
    UndefinedIdent,
    /// Evaluation error whose reachability or exit class BFS must settle or fail closed
    UnknownError,
}

impl FaultCause {
    /// Base wire bits (with no stage flag).
    #[inline]
    pub const fn to_base_code(self) -> u32 {
        match self {
            Self::EncodingLimit => FAULT_OVERFLOW,
            Self::EvalError => FAULT_EVAL,
            Self::AssertFalse => FAULT_ASSERT,
            Self::ModuleError => FAULT_EVAL | FAULT_MODULE,
            Self::UndefinedIdent => FAULT_EVAL | FAULT_UNDEFINED,
            Self::UnknownError => FAULT_EVAL | FAULT_UNKNOWN,
        }
    }

    /// Parses the cause from a wire `fault` code, ignoring stage flags but rejecting unknown
    /// bits or invalid bit combinations (such as `FAULT_MODULE`, `FAULT_UNDEFINED`, or
    /// `FAULT_UNKNOWN` without `FAULT_EVAL`, or more than one set together).
    #[inline]
    pub const fn from_code(code: u32) -> Option<Self> {
        if code & !FAULT_VALID_MASK != 0 {
            return None;
        }
        match (
            code & FAULT_KIND_MASK,
            code & FAULT_MODULE != 0,
            code & FAULT_UNDEFINED != 0,
            code & FAULT_UNKNOWN != 0,
        ) {
            (FAULT_OVERFLOW, false, false, false) => Some(Self::EncodingLimit),
            (FAULT_EVAL, false, false, false) => Some(Self::EvalError),
            (FAULT_EVAL, true, false, false) => Some(Self::ModuleError),
            (FAULT_EVAL, false, true, false) => Some(Self::UndefinedIdent),
            (FAULT_EVAL, false, false, true) => Some(Self::UnknownError),
            (FAULT_ASSERT, false, false, false) => Some(Self::AssertFalse),
            _ => None,
        }
    }

    /// Whether this cause is a TLC-raised error rather than a warpspec encoding limit.
    #[inline]
    pub const fn raised(self) -> Option<RaisedKind> {
        match self {
            Self::EncodingLimit => None,
            Self::EvalError => Some(RaisedKind::Core),
            Self::AssertFalse => Some(RaisedKind::Assert),
            Self::ModuleError => Some(RaisedKind::Module),
            Self::UndefinedIdent => Some(RaisedKind::Undefined),
            Self::UnknownError => Some(RaisedKind::Unknown),
        }
    }

    /// Trace JSON `violation.kind` string.
    #[inline]
    pub const fn violation_kind(self) -> &'static str {
        match self {
            Self::EncodingLimit => ViolationKind::Encoding.as_wire(),
            Self::EvalError | Self::ModuleError | Self::UndefinedIdent | Self::UnknownError => {
                ViolationKind::Evaluation.as_wire()
            }
            Self::AssertFalse => ViolationKind::Assert.as_wire(),
        }
    }
}

/// Failure class of the trace target
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViolationKind {
    /// Invariant
    Invariant,
    /// Invariant evaluation error
    InvariantEvaluation,
    /// Invariant encoding overflow
    InvariantOverflow,
    /// Deadlock
    Deadlock,
    /// Action property
    Action,
    /// Initial property
    Initial,
    /// Action property error
    ActionError,
    /// Liveness atom error
    AtomError,
    /// Assert
    Assert,
    /// Encoding overflow
    Encoding,
    /// Evaluation error
    Evaluation,
}

impl ViolationKind {
    /// Stable name in runner records and GPU traces
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::InvariantEvaluation => "invariant evaluation error",
            Self::InvariantOverflow => "invariant encoding overflow",
            Self::Deadlock => "deadlock",
            Self::Action => "action property",
            Self::Initial => "initial property",
            Self::ActionError => "action property error",
            Self::AtomError => "liveness atom error",
            Self::Assert => "assert",
            Self::Encoding => "encoding overflow",
            Self::Evaluation => "evaluation error",
        }
    }

    /// Decodes a trace target without allocating
    pub fn from_wire(name: &str) -> Option<Self> {
        [
            Self::Invariant,
            Self::InvariantEvaluation,
            Self::InvariantOverflow,
            Self::Deadlock,
            Self::Action,
            Self::Initial,
            Self::ActionError,
            Self::AtomError,
            Self::Assert,
            Self::Encoding,
            Self::Evaluation,
        ]
        .into_iter()
        .find(|k| k.as_wire() == name)
    }
}

/// Which check stage raised a fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultStage {
    /// Inside `Next`, before a successor was generated.
    Next,
    /// Inside a state `CONSTRAINT` on the built successor.
    Constraint,
    /// Inside an `ACTION_CONSTRAINT` on `(source, successor)`.
    ActionConstraint,
}

impl FaultStage {
    #[inline]
    pub const fn of_code(code: u32) -> Self {
        if code & FAULT_ACTION_CONSTRAINT != 0 {
            Self::ActionConstraint
        } else if code & FAULT_CONSTRAINT != 0 {
            Self::Constraint
        } else {
            Self::Next
        }
    }

    #[inline]
    pub const fn flag(self) -> u32 {
        match self {
            Self::Next => 0,
            Self::Constraint => FAULT_CONSTRAINT,
            Self::ActionConstraint => FAULT_ACTION_CONSTRAINT,
        }
    }

    #[inline]
    pub const fn is_pruning(self) -> bool {
        matches!(self, Self::Constraint | Self::ActionConstraint)
    }

    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Next => "next",
            Self::Constraint => "constraint",
            Self::ActionConstraint => "action_constraint",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "next" => Some(Self::Next),
            "constraint" => Some(Self::Constraint),
            "action_constraint" => Some(Self::ActionConstraint),
            _ => None,
        }
    }
}

/// Which TLC exception class an evaluation raised (determines BFS exit code).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RaisedKind {
    /// False `Assert(FALSE, _)` (exit 14).
    Assert,
    /// Core TLC evaluator error (exit 75).
    Core,
    /// Standard module operator error (exit 255).
    Module,
    /// Unassigned identifier/prime error (exit 151 on initial liveness atom).
    Undefined,
    /// TLC evaluation error whose core vs module class could not be proven statically.
    Unknown,
}

impl RaisedKind {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Assert => "assert",
            Self::Core => "error",
            Self::Module => "module",
            Self::Undefined => "undefined",
            Self::Unknown => "unknown",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "assert" => Some(Self::Assert),
            "error" => Some(Self::Core),
            "module" => Some(Self::Module),
            "undefined" => Some(Self::Undefined),
            "unknown" => Some(Self::Unknown),
            _ => None,
        }
    }
}

/// Complete typed fault classification, explicitly separating encoding limits from core
/// evaluation errors, false assertions, standard-module errors, state `CONSTRAINT` errors,
/// and `ACTION_CONSTRAINT` errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultKind {
    /// Value outside warpspec's state encoding while evaluating `Next`.
    EncodingLimit,
    /// Core TLC evaluator error while evaluating `Next`.
    EvalError,
    /// False `Assert` while evaluating `Next`.
    AssertFalse,
    /// Standard module error while evaluating `Next`.
    ModuleError,
    /// Unassigned identifier/prime error while evaluating `Next`.
    UndefinedIdent,
    /// Unclassified TLC evaluation error (core vs module unknown) while evaluating `Next`.
    UnknownError,
    /// Fault raised while evaluating a state `CONSTRAINT` on a built successor.
    ConstraintError(FaultCause),
    /// Fault raised while evaluating an `ACTION_CONSTRAINT` on `(source, successor)`.
    ActionConstraintError(FaultCause),
}

impl FaultKind {
    /// Combines a [`FaultCause`] and [`FaultStage`] into a [`FaultKind`].
    #[inline]
    pub const fn new(cause: FaultCause, stage: FaultStage) -> Self {
        match stage {
            FaultStage::Next => match cause {
                FaultCause::EncodingLimit => Self::EncodingLimit,
                FaultCause::EvalError => Self::EvalError,
                FaultCause::AssertFalse => Self::AssertFalse,
                FaultCause::ModuleError => Self::ModuleError,
                FaultCause::UndefinedIdent => Self::UndefinedIdent,
                FaultCause::UnknownError => Self::UnknownError,
            },
            FaultStage::Constraint => Self::ConstraintError(cause),
            FaultStage::ActionConstraint => Self::ActionConstraintError(cause),
        }
    }

    /// Decodes a wire `fault` code (`FAULT_*` bitmask) into a typed [`FaultKind`].
    /// Returns `None` for `0`, unknown bits, or contradictory flags (`FAULT_CONSTRAINT` and
    /// `FAULT_ACTION_CONSTRAINT` set together, or `FAULT_MODULE`/`FAULT_UNDEFINED` without
    /// `FAULT_EVAL`).
    #[inline]
    pub const fn from_code(code: u32) -> Option<Self> {
        if code & FAULT_PRUNING == FAULT_PRUNING {
            return None;
        }
        let Some(cause) = FaultCause::from_code(code) else {
            return None;
        };
        Some(Self::new(cause, FaultStage::of_code(code)))
    }

    /// Encodes this [`FaultKind`] back into its wire `FAULT_*` code.
    #[inline]
    pub const fn to_code(self) -> u32 {
        self.cause().to_base_code() | self.stage().flag()
    }

    /// Underlying cause independent of stage.
    #[inline]
    pub const fn cause(self) -> FaultCause {
        match self {
            Self::EncodingLimit => FaultCause::EncodingLimit,
            Self::EvalError => FaultCause::EvalError,
            Self::AssertFalse => FaultCause::AssertFalse,
            Self::ModuleError => FaultCause::ModuleError,
            Self::UndefinedIdent => FaultCause::UndefinedIdent,
            Self::UnknownError => FaultCause::UnknownError,
            Self::ConstraintError(c) | Self::ActionConstraintError(c) => c,
        }
    }

    /// Check stage where this fault occurred.
    #[inline]
    pub const fn stage(self) -> FaultStage {
        match self {
            Self::EncodingLimit
            | Self::EvalError
            | Self::AssertFalse
            | Self::ModuleError
            | Self::UndefinedIdent
            | Self::UnknownError => FaultStage::Next,
            Self::ConstraintError(_) => FaultStage::Constraint,
            Self::ActionConstraintError(_) => FaultStage::ActionConstraint,
        }
    }

    /// Whether this fault was raised by a pruning check (`CONSTRAINT` or `ACTION_CONSTRAINT`).
    #[inline]
    pub const fn is_pruning(self) -> bool {
        self.stage().is_pruning()
    }

    /// Whether this fault is a warpspec encoding limit rather than a TLC error.
    #[inline]
    pub const fn is_encoding_limit(self) -> bool {
        matches!(self.cause(), FaultCause::EncodingLimit)
    }

    /// TLC exception class if this fault is a TLC error rather than an encoding limit.
    #[inline]
    pub const fn raised(self) -> Option<RaisedKind> {
        self.cause().raised()
    }
}

/// First failure in Next, before constraints, on the model table's overflow_next wire
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NextFault {
    /// The action exceeded the packed multiplicity, not a value encoding
    Fork,
    /// A check failed while building a successor
    Check(FaultCause),
}

impl NextFault {
    // retain the low overflow kind for readers that do not know the site flag
    const FORK: u32 = (1 << 7) | FAULT_OVERFLOW;

    /// Preserve the fork sentinel when converting a traced build to a callback result
    pub const fn from_build(code: u32, site: Option<u64>) -> Self {
        match site {
            Some(crate::FORK_SITE) => Self::Fork,
            _ => match FaultCause::from_code(code) {
                Some(cause) => Self::Check(cause),
                None => Self::Check(FaultCause::EncodingLimit),
            },
        }
    }

    /// Encode a failure, reserving zero exclusively for no failure
    pub const fn code(self) -> u32 {
        match self {
            Self::Fork => Self::FORK,
            Self::Check(cause) => cause.to_base_code(),
        }
    }

    /// Decode old fault codes and the tagged fork without changing the table layout
    pub const fn decode(code: u32) -> Option<Self> {
        match code {
            0 => None,
            Self::FORK => Some(Self::Fork),
            _ => Some(Self::from_build(code, None)),
        }
    }
}
