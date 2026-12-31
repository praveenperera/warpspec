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

    wire_tags! {
        Usage => "usage",
        Spec => "spec",
        Config => "config",
        InvariantLevel => "invariant_level",
        Tautology => "tautology",
        Generation => "generation",
        Build => "build",
        GpuUnavailable => "gpu_unavailable",
        Capacity => "capacity",
        RecountLimit => "recount_limit",
        EncodingOverflow => "encoding_overflow",
        Runner => "runner",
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
    wire_tags! {
        TableFull => "table_full",
        FrontierFull => "frontier_full",
        CompactSetFull => "compact_set_full",
        FrontierOverflow => "frontier_overflow",
        CandidateOverflow => "candidate_overflow",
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
    wire_tags! {
        Unknown => "unknown",
        Kept => "kept",
        Initial => "initial",
        Pruned => "pruned",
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
    wire_tags! {
        Deadlock => "deadlock",
        EncodingOverflow => "encoding_overflow",
        Invariant => "invariant",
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
    wire_tags! {
        CheckerStop => "checker_stop",
        CheckerBits => "checker_bits",
        InitViewError => "init_view_error",
        InitEvalError => "init_eval_error",
        LivenessAtomError => "liveness_atom_error",
        LivenessAtomOverflow => "liveness_atom_overflow",
        RecountLimit => "recount_limit",
        Capacity(CapacityKind::TableFull) => "capacity_table_full",
        Capacity(CapacityKind::FrontierFull) => "capacity_frontier_full",
        Capacity(CapacityKind::CompactSetFull) => "capacity_compact_set_full",
        Capacity(CapacityKind::FrontierOverflow) => "capacity_frontier_overflow",
        Capacity(CapacityKind::CandidateOverflow) => "capacity_candidate_overflow",
        Usage => "usage",
        NeedSkipLiveness => "need_skip_liveness",
        Unsettled => "unsettled",
        TraceRecovery => "trace_recovery",
        Unsupported => "unsupported",
        RunnerError => "runner_error",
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
    wire_tags! {
        MissingModule => "missing_module",
        SkipLiveness => "skip_liveness",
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
    wire_tags! {
        NotBoolean => "not_boolean",
        ActionForm => "action_form",
        DivisionByZero => "division_by_zero",
        StackOverflow => "stack_overflow",
        CannotHandleFormula => "cannot_handle_formula",
        Eval => "eval",
    }
}
