//! Typed stop reasons, runner capacity kinds, generator hint kinds, and wire tag mappings
//! shared across `host`, `gen`, `trace`, and `cli`.

/// Set to `1` to request the stop tag on stderr alongside the TLC transcript
pub const TLC_STOP_TAG_ENV: &str = "WARPSPEC_TLC_STOP_TAG";

/// High-level reason a check stopped without a TLC verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopKind {
    /// Bad arguments or incompatible flags.
    Usage,
    /// The spec is missing or SANY rejects it (TLC exit 150).
    Spec,
    /// The cfg is missing, does not parse, or names undefined identifiers (TLC exit 151).
    Config,
    /// An invariant is not a state predicate
    InvariantLevel,
    /// No behavior can violate the PROPERTYs (TLC exit 77)
    Tautology,
    /// The generator refused the spec.
    Generation,
    /// Compiling the runner or GPU kernels failed.
    Build,
    /// `--gpu` without a usable GPU or toolchain.
    GpuUnavailable,
    /// Fingerprint table, frontier, candidate buffer, or compact set filled up.
    Capacity,
    /// Level failed past the CPU replay limit so TLC totals cannot be recounted.
    RecountLimit,
    /// A value exceeded the compiled state encoding
    EncodingOverflow,
    /// Unclassified runner failure.
    Runner,
}

impl StopKind {
    /// Process exit code for this stop kind.
    #[inline]
    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Spec => 150,
            Self::Config => 151,
            Self::InvariantLevel => 76,
            Self::Tautology => 77,
            Self::Usage
            | Self::Generation
            | Self::Build
            | Self::GpuUnavailable
            | Self::Capacity
            | Self::RecountLimit
            | Self::EncodingOverflow
            | Self::Runner => 1,
        }
    }

    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Usage => "usage",
            Self::Spec => "spec",
            Self::Config => "config",
            Self::InvariantLevel => "invariant_level",
            Self::Tautology => "tautology",
            Self::Generation => "generation",
            Self::Build => "build",
            Self::GpuUnavailable => "gpu_unavailable",
            Self::Capacity => "capacity",
            Self::RecountLimit => "recount_limit",
            Self::EncodingOverflow => "encoding_overflow",
            Self::Runner => "runner",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "usage" => Some(Self::Usage),
            "spec" => Some(Self::Spec),
            "config" => Some(Self::Config),
            "invariant_level" => Some(Self::InvariantLevel),
            "tautology" => Some(Self::Tautology),
            "generation" => Some(Self::Generation),
            "build" => Some(Self::Build),
            "gpu_unavailable" => Some(Self::GpuUnavailable),
            "capacity" => Some(Self::Capacity),
            "recount_limit" => Some(Self::RecountLimit),
            "encoding_overflow" => Some(Self::EncodingOverflow),
            "runner" => Some(Self::Runner),
            _ => None,
        }
    }
}

/// Hint line `warpspec tlc` prints under every generation stop, so a caller that reads only
/// TLC-format output can tell the generator's refusal from a runner failure without matching
/// the generator's own wording
pub const GENERATION_STOP_HINT: &str =
    "warpspec stopped while generating its model of this spec; check it with TLC";

/// Text of the runner stop warpspec gives when an invariant failed to evaluate on a
/// successor and it cannot tell what TLC's replay of the step meets, which sets TLC's exit
pub const UNSETTLED_REPLAY: &str = "warpspec cannot tell what TLC's replay of the step meets";

/// Text of the runner stop warpspec gives when a depth-first search cannot tell which of a
/// state's failures TLC's action-at-a-time expansion meets first
pub const UNSETTLED_DFID_ORDER: &str =
    "warpspec cannot tell which failure TLC's depth-first search meets first";

/// Which capacity limit stopped a runner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CapacityKind {
    TableFull,
    FrontierFull,
    CompactSetFull,
    FrontierOverflow,
    CandidateOverflow,
}

impl CapacityKind {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::TableFull => "table_full",
            Self::FrontierFull => "frontier_full",
            Self::CompactSetFull => "compact_set_full",
            Self::FrontierOverflow => "frontier_overflow",
            Self::CandidateOverflow => "candidate_overflow",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "table_full" => Some(Self::TableFull),
            "frontier_full" => Some(Self::FrontierFull),
            "compact_set_full" => Some(Self::CompactSetFull),
            "frontier_overflow" => Some(Self::FrontierOverflow),
            "candidate_overflow" => Some(Self::CandidateOverflow),
            _ => None,
        }
    }
}

/// Which state class raised an invariant evaluation error.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum RaisedOn {
    #[default]
    Unknown,
    Kept,
    Initial,
    Pruned,
}

impl RaisedOn {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Unknown => "unknown",
            Self::Kept => "kept",
            Self::Initial => "initial",
            Self::Pruned => "pruned",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "unknown" => Some(Self::Unknown),
            "kept" => Some(Self::Kept),
            "initial" => Some(Self::Initial),
            "pruned" => Some(Self::Pruned),
            _ => None,
        }
    }
}

/// Nested cause kind inside a `StopReason::CheckerStop` JSON record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckerCauseKind {
    Deadlock,
    EncodingOverflow,
    Invariant,
}

impl CheckerCauseKind {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Deadlock => "deadlock",
            Self::EncodingOverflow => "encoding_overflow",
            Self::Invariant => "invariant",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "deadlock" => Some(Self::Deadlock),
            "encoding_overflow" => Some(Self::EncodingOverflow),
            "invariant" => Some(Self::Invariant),
            _ => None,
        }
    }
}

/// Typed stop reason emitted by `warpspec-host` in its structured JSON output so `warpspec`
/// never classifies runner verdicts by scanning stderr text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopReason {
    /// Spec failure during search (`Deadlock`, `Invariant`, or `EncodingOverflow`), optionally
    /// accompanied by capacity bits or a same-level overflow.
    CheckerStop,
    /// Raw search error bitmask stop (e.g. capacity bit set without a spec failure).
    CheckerBits,
    /// Evaluating the cfg's `VIEW` on an initial state failed.
    InitViewError,
    /// A later branch of `Init` or an initial `CONSTRAINT` raised a TLC error.
    InitEvalError,
    /// Evaluating a liveness atom raised a TLC error.
    LivenessAtomError,
    /// Evaluating a liveness atom overflowed the state encoding.
    LivenessAtomOverflow,
    /// Level failed past the CPU recount replay limit.
    RecountLimit,
    /// A runner capacity limit (table, frontier, candidate buffer, compact set) was reached.
    Capacity(CapacityKind),
    /// Incompatible CLI flag combination detected by the runner.
    Usage,
    /// Runner requires `--skip-liveness` for the requested mode/model.
    NeedSkipLiveness,
    /// TLC's verdict hangs on what the model does not record, such as how TLC splits `Next`
    /// into actions or whether TLC prints a counterexample as the search found it, so the
    /// runner gives no verdict.
    Unsettled,
    /// The model cannot establish how TLC recovers the trace
    TraceRecovery,
    /// Requested search mode cannot implement the model's semantics
    Unsupported,
    /// Any other runner error.
    RunnerError,
}

impl StopReason {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::CheckerStop => "checker_stop",
            Self::CheckerBits => "checker_bits",
            Self::InitViewError => "init_view_error",
            Self::InitEvalError => "init_eval_error",
            Self::LivenessAtomError => "liveness_atom_error",
            Self::LivenessAtomOverflow => "liveness_atom_overflow",
            Self::RecountLimit => "recount_limit",
            Self::Capacity(CapacityKind::TableFull) => "capacity_table_full",
            Self::Capacity(CapacityKind::FrontierFull) => "capacity_frontier_full",
            Self::Capacity(CapacityKind::CompactSetFull) => "capacity_compact_set_full",
            Self::Capacity(CapacityKind::FrontierOverflow) => "capacity_frontier_overflow",
            Self::Capacity(CapacityKind::CandidateOverflow) => "capacity_candidate_overflow",
            Self::Usage => "usage",
            Self::NeedSkipLiveness => "need_skip_liveness",
            Self::Unsettled => "unsettled",
            Self::TraceRecovery => "trace_recovery",
            Self::Unsupported => "unsupported",
            Self::RunnerError => "runner_error",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "checker_stop" => Some(Self::CheckerStop),
            "checker_bits" => Some(Self::CheckerBits),
            "init_view_error" => Some(Self::InitViewError),
            "init_eval_error" => Some(Self::InitEvalError),
            "liveness_atom_error" => Some(Self::LivenessAtomError),
            "liveness_atom_overflow" => Some(Self::LivenessAtomOverflow),
            "recount_limit" => Some(Self::RecountLimit),
            "capacity_table_full" => Some(Self::Capacity(CapacityKind::TableFull)),
            "capacity_frontier_full" => Some(Self::Capacity(CapacityKind::FrontierFull)),
            "capacity_compact_set_full" => Some(Self::Capacity(CapacityKind::CompactSetFull)),
            "capacity_frontier_overflow" => Some(Self::Capacity(CapacityKind::FrontierOverflow)),
            "capacity_candidate_overflow" => Some(Self::Capacity(CapacityKind::CandidateOverflow)),
            "usage" => Some(Self::Usage),
            "need_skip_liveness" => Some(Self::NeedSkipLiveness),
            "unsettled" => Some(Self::Unsettled),
            "trace_recovery" => Some(Self::TraceRecovery),
            "unsupported" => Some(Self::Unsupported),
            "runner_error" => Some(Self::RunnerError),
            _ => None,
        }
    }
}

/// Actionable hint kind attached to a generator failure so `cli` never infers hints by
/// scanning error message strings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GenHintKind {
    /// Suggest `--lib <dir>` for a missing module.
    MissingModule,
    /// Suggest `--skip-liveness` for an unsupported liveness/fairness/PROPERTY construct.
    SkipLiveness,
}

impl GenHintKind {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::MissingModule => "missing_module",
            Self::SkipLiveness => "skip_liveness",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "missing_module" => Some(Self::MissingModule),
            "skip_liveness" => Some(Self::SkipLiveness),
            _ => None,
        }
    }
}

/// Typed temporal tableau failure kind (avoiding string-matching `TableauError` display text).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TemporalFailureKind {
    NotBoolean,
    ActionForm,
    DivisionByZero,
    StackOverflow,
    CannotHandleFormula,
    Eval,
}

impl TemporalFailureKind {
    #[inline]
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::NotBoolean => "not_boolean",
            Self::ActionForm => "action_form",
            Self::DivisionByZero => "division_by_zero",
            Self::StackOverflow => "stack_overflow",
            Self::CannotHandleFormula => "cannot_handle_formula",
            Self::Eval => "eval",
        }
    }

    pub fn from_wire(s: &str) -> Option<Self> {
        match s {
            "not_boolean" => Some(Self::NotBoolean),
            "action_form" => Some(Self::ActionForm),
            "division_by_zero" => Some(Self::DivisionByZero),
            "stack_overflow" => Some(Self::StackOverflow),
            "cannot_handle_formula" => Some(Self::CannotHandleFormula),
            "eval" => Some(Self::Eval),
            _ => None,
        }
    }
}
