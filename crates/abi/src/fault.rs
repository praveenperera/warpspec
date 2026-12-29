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

/// Bit shift of the 4-bit [`TrapReason`] field inside a wire fault code (valid only beside
/// [`FAULT_OVERFLOW`] with no evaluation flags set). Bit 7 is reserved for [`NextFault::Fork`].
pub const FAULT_TRAP_SHIFT: u32 = 8;

/// 4-bit mask selecting the [`TrapReason`] field (`1..=9`, with `0` reserved for bare
/// [`FaultCause::EncodingLimit`]).
pub const FAULT_TRAP_MASK: u32 = 0xF << FAULT_TRAP_SHIFT;

/// Mask of every defined bit in a wire `fault` code.
pub const FAULT_VALID_MASK: u32 = FAULT_KIND_MASK
    | FAULT_PRUNING
    | FAULT_MODULE
    | FAULT_UNDEFINED
    | FAULT_UNKNOWN
    | FAULT_TRAP_MASK;

/// How a [`TrapReason`] classifies a compiled runner's stop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TrapClass {
    /// A compiled storage, universe, interval, or recursion-depth encoding limit.
    Encoding,
    /// A construct or mixed-kind comparison the compiled model does not lower.
    Unsupported,
    /// An operation whose TLC outcome depends on Java set order or `-maxSetSize`.
    Unsettled,
}

/// Why a compiled model stops at a point rather than go on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TrapReason {
    /// A construct the compiler does not lower.
    Unsupported,
    /// A result that depends on the order TLC lists a set in, which its Java form decides.
    SetOrder,
    /// A set TLC may refuse to build under its `-maxSetSize`.
    SetCharge,
    /// Values of kinds TLC compares only by their Java class.
    MixedKinds,
    /// A value outside the values a stored set can hold.
    OutsideUniverse,
    /// More entries than a register or a stored form holds.
    Capacity,
    /// An integer interval wider than its register.
    IntervalRoom,
    /// Recursion deeper than the compiled levels.
    RecursionDepth,
    /// A builtin without a compiled operand plan.
    UnsupportedBuiltin,
}

impl TrapReason {
    /// Every defined trap reason in wire-code order.
    pub const ALL: [Self; 9] = [
        Self::Unsupported,
        Self::SetOrder,
        Self::SetCharge,
        Self::MixedKinds,
        Self::OutsideUniverse,
        Self::Capacity,
        Self::IntervalRoom,
        Self::RecursionDepth,
        Self::UnsupportedBuiltin,
    ];

    /// Non-zero 4-bit wire identifier (reserving `0` for bare `EncodingLimit`).
    #[inline]
    pub const fn to_code(self) -> u32 {
        match self {
            Self::Unsupported => 1,
            Self::SetOrder => 2,
            Self::SetCharge => 3,
            Self::MixedKinds => 4,
            Self::OutsideUniverse => 5,
            Self::Capacity => 6,
            Self::IntervalRoom => 7,
            Self::RecursionDepth => 8,
            Self::UnsupportedBuiltin => 9,
        }
    }

    /// Parses a 4-bit trap identifier, returning `None` for `0` or unknown values.
    #[inline]
    pub const fn from_code(id: u32) -> Option<Self> {
        match id {
            1 => Some(Self::Unsupported),
            2 => Some(Self::SetOrder),
            3 => Some(Self::SetCharge),
            4 => Some(Self::MixedKinds),
            5 => Some(Self::OutsideUniverse),
            6 => Some(Self::Capacity),
            7 => Some(Self::IntervalRoom),
            8 => Some(Self::RecursionDepth),
            9 => Some(Self::UnsupportedBuiltin),
            _ => None,
        }
    }

    /// Shifted bit pattern placed inside a wire fault code beside [`FAULT_OVERFLOW`].
    #[inline]
    pub const fn to_fault_bits(self) -> u32 {
        self.to_code() << FAULT_TRAP_SHIFT
    }

    /// Extracts the [`TrapReason`] encoded in the [`FAULT_TRAP_MASK`] bits of a fault code.
    #[inline]
    pub const fn from_fault_bits(code: u32) -> Option<Self> {
        Self::from_code((code & FAULT_TRAP_MASK) >> FAULT_TRAP_SHIFT)
    }

    /// Shifted bit pattern placed inside an `invariants_hold` or pruned-property code beside
    /// [`crate::INV_OVERFLOW`].
    #[inline]
    pub const fn to_inv_bits(self) -> u32 {
        self.to_code() << crate::INV_TRAP_SHIFT
    }

    /// Extracts the [`TrapReason`] encoded in the [`crate::INV_TRAP_MASK`] bits of an invariant
    /// or pruned-property code.
    #[inline]
    pub const fn from_inv_bits(code: u32) -> Option<Self> {
        Self::from_code((code & crate::INV_TRAP_MASK) >> crate::INV_TRAP_SHIFT)
    }

    /// Stable wire tag for JSON claims and diagnostics.
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::SetOrder => "set_order",
            Self::SetCharge => "set_charge",
            Self::MixedKinds => "mixed_kinds",
            Self::OutsideUniverse => "outside_universe",
            Self::Capacity => "capacity",
            Self::IntervalRoom => "interval_room",
            Self::RecursionDepth => "recursion_depth",
            Self::UnsupportedBuiltin => "unsupported_builtin",
        }
    }

    /// Parses a wire tag produced by [`Self::as_wire`].
    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "unsupported" => Some(Self::Unsupported),
            "set_order" => Some(Self::SetOrder),
            "set_charge" => Some(Self::SetCharge),
            "mixed_kinds" => Some(Self::MixedKinds),
            "outside_universe" => Some(Self::OutsideUniverse),
            "capacity" => Some(Self::Capacity),
            "interval_room" => Some(Self::IntervalRoom),
            "recursion_depth" => Some(Self::RecursionDepth),
            "unsupported_builtin" => Some(Self::UnsupportedBuiltin),
            _ => None,
        }
    }

    /// Single-owner stop classification shared by host, device, and dispatch.
    #[inline]
    pub const fn class(self) -> TrapClass {
        match self {
            Self::OutsideUniverse | Self::Capacity | Self::IntervalRoom | Self::RecursionDepth => {
                TrapClass::Encoding
            }
            Self::Unsupported | Self::UnsupportedBuiltin | Self::MixedKinds => {
                TrapClass::Unsupported
            }
            Self::SetOrder | Self::SetCharge => TrapClass::Unsettled,
        }
    }

    /// Whether this trap is a compiled encoding or capacity limit rather than a semantic refusal.
    #[inline]
    pub const fn is_encoding_limit(self) -> bool {
        matches!(self.class(), TrapClass::Encoding)
    }

    /// Human-readable description for diagnostics and claim stop reasons.
    #[inline]
    pub const fn description(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported construct in compiled model",
            Self::UnsupportedBuiltin => "unsupported builtin in compiled model",
            Self::SetOrder => "result depends on TLC's Java set enumeration order",
            Self::SetCharge => "set size may exceed TLC's -maxSetSize limit",
            Self::MixedKinds => "comparison of mixed value kinds depends on TLC's Java class order",
            Self::OutsideUniverse => "value outside stored set universe",
            Self::Capacity => "value exceeds compiled register or storage capacity",
            Self::IntervalRoom => "integer interval wider than compiled register",
            Self::RecursionDepth => "recursion deeper than compiled limit",
        }
    }
}

impl core::fmt::Display for TrapReason {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.description())
    }
}

/// Underlying cause of a fault, independent of which check stage raised it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultCause {
    /// A value fell outside warpspec's state encoding (not a TLC error).
    EncodingLimit,
    /// A compiled model trap with its typed [`TrapReason`] (not a TLC error).
    Trap(TrapReason),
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
            Self::Trap(reason) => FAULT_OVERFLOW | reason.to_fault_bits(),
            Self::EvalError => FAULT_EVAL,
            Self::AssertFalse => FAULT_ASSERT,
            Self::ModuleError => FAULT_EVAL | FAULT_MODULE,
            Self::UndefinedIdent => FAULT_EVAL | FAULT_UNDEFINED,
            Self::UnknownError => FAULT_EVAL | FAULT_UNKNOWN,
        }
    }

    /// Parses the cause from a wire `fault` code, ignoring stage flags but rejecting unknown
    /// bits or invalid bit combinations (such as `FAULT_MODULE`, `FAULT_UNDEFINED`, or
    /// `FAULT_UNKNOWN` without `FAULT_EVAL`, trap bits without `FAULT_OVERFLOW`, out-of-range
    /// trap IDs, or conflicting flags set together).
    #[inline]
    pub const fn from_code(code: u32) -> Option<Self> {
        if code & !FAULT_VALID_MASK != 0 {
            return None;
        }
        let trap_id = (code & FAULT_TRAP_MASK) >> FAULT_TRAP_SHIFT;
        match (
            code & FAULT_KIND_MASK,
            code & FAULT_MODULE != 0,
            code & FAULT_UNDEFINED != 0,
            code & FAULT_UNKNOWN != 0,
            trap_id,
        ) {
            (FAULT_OVERFLOW, false, false, false, 0) => Some(Self::EncodingLimit),
            (FAULT_OVERFLOW, false, false, false, id) => match TrapReason::from_code(id) {
                Some(reason) => Some(Self::Trap(reason)),
                None => None,
            },
            (FAULT_EVAL, false, false, false, 0) => Some(Self::EvalError),
            (FAULT_EVAL, true, false, false, 0) => Some(Self::ModuleError),
            (FAULT_EVAL, false, true, false, 0) => Some(Self::UndefinedIdent),
            (FAULT_EVAL, false, false, true, 0) => Some(Self::UnknownError),
            (FAULT_ASSERT, false, false, false, 0) => Some(Self::AssertFalse),
            _ => None,
        }
    }

    /// Whether this cause is a TLC-raised error rather than a warpspec stop.
    #[inline]
    pub const fn raised(self) -> Option<RaisedKind> {
        match self {
            Self::EncodingLimit | Self::Trap(_) => None,
            Self::EvalError => Some(RaisedKind::Core),
            Self::AssertFalse => Some(RaisedKind::Assert),
            Self::ModuleError => Some(RaisedKind::Module),
            Self::UndefinedIdent => Some(RaisedKind::Undefined),
            Self::UnknownError => Some(RaisedKind::Unknown),
        }
    }

    /// Typed [`TrapReason`] if this cause is a compiled model trap.
    #[inline]
    pub const fn trap_reason(self) -> Option<TrapReason> {
        match self {
            Self::Trap(reason) => Some(reason),
            Self::EncodingLimit
            | Self::EvalError
            | Self::AssertFalse
            | Self::ModuleError
            | Self::UndefinedIdent
            | Self::UnknownError => None,
        }
    }

    /// Whether this cause is a compiled model trap carrying a [`TrapReason`].
    #[inline]
    pub const fn is_trap(self) -> bool {
        self.trap_reason().is_some()
    }

    /// Whether this cause stops the compiled run without a TLC error (`EncodingLimit` or any
    /// `Trap`).
    #[inline]
    pub const fn is_non_tlc_stop(self) -> bool {
        matches!(self, Self::EncodingLimit | Self::Trap(_))
    }

    /// Whether this cause is an encoding or capacity limit (bare `EncodingLimit` or an
    /// encoding-class `TrapReason`).
    #[inline]
    pub const fn is_encoding_limit(self) -> bool {
        match self {
            Self::EncodingLimit => true,
            Self::Trap(reason) => reason.is_encoding_limit(),
            Self::EvalError
            | Self::AssertFalse
            | Self::ModuleError
            | Self::UndefinedIdent
            | Self::UnknownError => false,
        }
    }

    /// Trace JSON `violation.kind` string.
    #[inline]
    pub const fn violation_kind(self) -> &'static str {
        match self {
            Self::EncodingLimit | Self::Trap(_) => ViolationKind::Encoding.as_wire(),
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
        Self::ALL.into_iter().find(|k| k.as_wire() == name)
    }

    pub(crate) const ALL: [Self; 11] = [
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
    ];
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

/// Complete typed fault classification, explicitly separating encoding limits and typed
/// traps from core evaluation errors, false assertions, standard-module errors, state
/// `CONSTRAINT` errors, and `ACTION_CONSTRAINT` errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultKind {
    /// Value outside warpspec's state encoding while evaluating `Next`.
    EncodingLimit,
    /// Compiled model trap with its typed [`TrapReason`] while evaluating `Next`.
    Trap(TrapReason),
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
                FaultCause::Trap(reason) => Self::Trap(reason),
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
    /// `FAULT_ACTION_CONSTRAINT` set together, `FAULT_MODULE`/`FAULT_UNDEFINED`/`FAULT_UNKNOWN`
    /// without `FAULT_EVAL`, or trap bits without `FAULT_OVERFLOW`).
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
            Self::Trap(reason) => FaultCause::Trap(reason),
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
            | Self::Trap(_)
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

    /// Typed [`TrapReason`] if this fault is a compiled model trap (at any stage).
    #[inline]
    pub const fn trap_reason(self) -> Option<TrapReason> {
        self.cause().trap_reason()
    }

    /// Whether this fault is a compiled model trap carrying a [`TrapReason`].
    #[inline]
    pub const fn is_trap(self) -> bool {
        self.cause().is_trap()
    }

    /// Whether this fault stops the compiled run without a TLC error (`EncodingLimit` or any
    /// `Trap`).
    #[inline]
    pub const fn is_non_tlc_stop(self) -> bool {
        self.cause().is_non_tlc_stop()
    }

    /// Whether this fault is an encoding or capacity limit (bare `EncodingLimit` or an
    /// encoding-class `TrapReason`).
    #[inline]
    pub const fn is_encoding_limit(self) -> bool {
        self.cause().is_encoding_limit()
    }

    /// TLC exception class if this fault is a TLC error rather than a warpspec stop.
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
    // retain the low overflow kind and bit 7 (code 129) for ABI v21 compatibility
    const FORK_BIT: u32 = 1 << 7;
    const FORK: u32 = Self::FORK_BIT | FAULT_OVERFLOW;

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

const _: () = assert!(FAULT_VALID_MASK & NextFault::FORK_BIT == 0);
const _: () = assert!(NextFault::FORK == 129);
