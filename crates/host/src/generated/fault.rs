//! How a generated model's checks fail: its `FAULT_*` and site codes decoded once into [`Fault`],
//! [`Failed`] and [`Cause`], and where Init stops ([`InitStop`])

use super::*;

/// What stopped a slot computing its successor, which the search reports as an overflow:
/// the model's `fault` tells them apart on the trace's last state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A value fell outside the state encoding, or the model cannot tell which check failed
    Overflow,
    /// A compiled trap stopped the run with a typed [`warpspec_abi::TrapReason`]
    Trap(warpspec_abi::TrapReason),
    /// An error TLC's evaluator raises too, such as a function applied outside its domain
    Eval,
    /// An error a standard module's operator raises too, such as `\div` by zero or
    /// `Tail(<<>>)`, which TLC's breadth-first search exits on with its generic code rather
    /// than its evaluation failure's
    Module,
    /// An unassigned identifier/prime error (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, exit
    /// 151 on an initial state's liveness atom)
    Undefined,
    /// An evaluation error whose core vs standard-module class could not be proven statically
    Unknown,
    /// An Assert whose first argument is FALSE, which TLC reports apart
    Assert,
}

/// The bits of a model's `fault` code that name the [`Fault`]
pub const FAULT_KIND: u32 = warpspec_abi::FAULT_KIND_MASK;

/// Set in a model's `FAULT_*` code when the check that failed is the state CONSTRAINT's, on the
/// successor Next built ([`Stage::Constraint`])
pub const FAULT_CONSTRAINT: u32 = warpspec_abi::FAULT_CONSTRAINT;
/// Set in a model's `FAULT_*` code when the check that failed is the ACTION_CONSTRAINT's, on
/// `(source, successor)` Next built ([`Stage::ActionConstraint`])
pub const FAULT_ACTION_CONSTRAINT: u32 = warpspec_abi::FAULT_ACTION_CONSTRAINT;
/// Mask for either pruning check (`FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT`)
pub const FAULT_PRUNING: u32 = warpspec_abi::FAULT_PRUNING;
/// Set beside an evaluation error's code where a standard module's operator raised it
/// ([`Fault::Module`]), from ABI version 15
pub const FAULT_MODULE: u32 = warpspec_abi::FAULT_MODULE;
/// Set beside an evaluation error's code where an unassigned primed variable raised
/// `EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR` ([`Fault::Undefined`])
pub const FAULT_UNDEFINED: u32 = warpspec_abi::FAULT_UNDEFINED;
/// Set beside an evaluation error's code where core vs standard-module error class is unknown
/// ([`Fault::Unknown`])
pub const FAULT_UNKNOWN: u32 = warpspec_abi::FAULT_UNKNOWN;
/// Bit shift of the 4-bit [`warpspec_abi::TrapReason`] field beside [`warpspec_abi::FAULT_OVERFLOW`]
pub const FAULT_TRAP_SHIFT: u32 = warpspec_abi::FAULT_TRAP_SHIFT;
/// Mask of the 4-bit [`warpspec_abi::TrapReason`] field beside [`warpspec_abi::FAULT_OVERFLOW`]
pub const FAULT_TRAP_MASK: u32 = warpspec_abi::FAULT_TRAP_MASK;

/// Where the check that stopped a slot ran, which decides what TLC generated before it stopped
/// and which predicate explains a `--tlc-ints` overflow
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// In Next, before it built the successor: TLC never generated it
    Next,
    /// In the state CONSTRAINT, on the successor Next built: TLC counts it as generated, and
    /// its trace ends at it
    Constraint,
    /// In the ACTION_CONSTRAINT, on `(source, successor)` Next built: TLC counts it as
    /// generated, and its trace ends at it
    ActionConstraint,
}

impl Stage {
    /// The stage a model's `FAULT_*` code names
    pub fn of_code(code: u32) -> Self {
        warpspec_abi::FaultStage::of_code(code).into()
    }

    /// The stage flag bits for a model's `FAULT_*` code
    pub fn flag(self) -> u32 {
        match self {
            Self::Next => warpspec_abi::FaultStage::Next.flag(),
            Self::Constraint => warpspec_abi::FaultStage::Constraint.flag(),
            Self::ActionConstraint => warpspec_abi::FaultStage::ActionConstraint.flag(),
        }
    }

    /// Whether the check ran on the successor Next already built (`CONSTRAINT` or
    /// `ACTION_CONSTRAINT`)
    pub fn is_pruning(self) -> bool {
        matches!(self, Self::Constraint | Self::ActionConstraint)
    }

    /// The wire name in the trace's `violation.stage`
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Next => warpspec_abi::FaultStage::Next.as_wire(),
            Self::Constraint => warpspec_abi::FaultStage::Constraint.as_wire(),
            Self::ActionConstraint => warpspec_abi::FaultStage::ActionConstraint.as_wire(),
        }
    }

    /// Parses a wire name from the trace's `violation.stage`
    pub fn parse(s: &str) -> Option<Self> {
        match warpspec_abi::FaultStage::from_wire(s)? {
            warpspec_abi::FaultStage::Next => Some(Self::Next),
            warpspec_abi::FaultStage::Constraint => Some(Self::Constraint),
            warpspec_abi::FaultStage::ActionConstraint => Some(Self::ActionConstraint),
        }
    }
}

impl From<warpspec_abi::FaultStage> for Stage {
    fn from(stage: warpspec_abi::FaultStage) -> Self {
        match stage {
            warpspec_abi::FaultStage::Next => Self::Next,
            warpspec_abi::FaultStage::Constraint => Self::Constraint,
            warpspec_abi::FaultStage::ActionConstraint => Self::ActionConstraint,
        }
    }
}

impl From<warpspec_abi::FaultCause> for Fault {
    fn from(cause: warpspec_abi::FaultCause) -> Self {
        use warpspec_abi::FaultCause;
        match cause {
            FaultCause::EncodingLimit => Self::Overflow,
            FaultCause::Trap(reason) => Self::Trap(reason),
            FaultCause::EvalError => Self::Eval,
            FaultCause::ModuleError => Self::Module,
            FaultCause::UndefinedIdent => Self::Undefined,
            FaultCause::UnknownError => Self::Unknown,
            FaultCause::AssertFalse => Self::Assert,
        }
    }
}

impl Fault {
    /// The model's `FAULT_*` code, without its [`FAULT_PRUNING`] flag: 1 an overflow (with
    /// optional [`FAULT_TRAP_MASK`] bits naming a [`warpspec_abi::TrapReason`]), 2 an
    /// evaluation error (with [`FAULT_MODULE`] a standard module's), 3 a false Assert; `None`
    /// for 0, no fault, or a code no model writes
    pub fn from_code(code: u32) -> Option<Self> {
        warpspec_abi::FaultCause::from_code(code).map(Self::from)
    }

    /// The model's `FAULT_*` code, with no stage flag
    pub fn code(self) -> u32 {
        match self {
            Self::Overflow => warpspec_abi::FaultCause::EncodingLimit.to_base_code(),
            Self::Trap(reason) => warpspec_abi::FaultCause::Trap(reason).to_base_code(),
            Self::Eval => warpspec_abi::FaultCause::EvalError.to_base_code(),
            Self::Module => warpspec_abi::FaultCause::ModuleError.to_base_code(),
            Self::Undefined => warpspec_abi::FaultCause::UndefinedIdent.to_base_code(),
            Self::Unknown => warpspec_abi::FaultCause::UnknownError.to_base_code(),
            Self::Assert => warpspec_abi::FaultCause::AssertFalse.to_base_code(),
        }
    }

    /// Whether this fault is a compiled non-TLC stop (bare encoding limit or typed trap)
    pub fn is_non_tlc_stop(self) -> bool {
        matches!(self, Self::Overflow | Self::Trap(_))
    }

    /// The typed [`warpspec_abi::TrapReason`], when this fault is a compiled trap
    pub fn trap_reason(self) -> Option<warpspec_abi::TrapReason> {
        match self {
            Self::Trap(reason) => Some(reason),
            Self::Overflow
            | Self::Eval
            | Self::Module
            | Self::Undefined
            | Self::Unknown
            | Self::Assert => None,
        }
    }

    /// The trace's `violation.kind` for a successor that failed this way; every raised error
    /// also carries its explicit `raised` class (`Raised::name`)
    pub fn kind(self) -> warpspec_abi::wire::ViolationKind {
        use warpspec_abi::wire::ViolationKind;
        match self {
            Self::Overflow | Self::Trap(_) => ViolationKind::Encoding,
            Self::Eval | Self::Module | Self::Undefined | Self::Unknown => ViolationKind::Evaluation,
            Self::Assert => ViolationKind::Assert,
        }
    }
}

/// An error TLC raises too, which it tells apart by its exit code: a false Assert, a standard
/// module's error, which TLC's breadth-first search exits on with its generic code, an
/// unassigned identifier/prime error, an unknown core-vs-module error, or a core evaluator
/// error such as a function applied outside its domain
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Raised {
    Assert,
    Error,
    Module,
    Undefined,
    Unknown,
}

impl Raised {
    /// The error TLC raises for the model's fault, or `None` for one the encoding failed
    pub fn of(f: Option<Fault>) -> Option<Self> {
        match f? {
            Fault::Assert => Some(Self::Assert),
            Fault::Eval => Some(Self::Error),
            Fault::Module => Some(Self::Module),
            Fault::Undefined => Some(Self::Undefined),
            Fault::Unknown => Some(Self::Unknown),
            Fault::Overflow | Fault::Trap(_) => None,
        }
    }

    /// Its name in the runner's JSON
    pub fn name(self) -> &'static str {
        match self {
            Self::Assert => "assert",
            Self::Error => "error",
            Self::Module => "module",
            Self::Undefined => "undefined",
            Self::Unknown => "unknown",
        }
    }

    /// Its class as the ABI's check order names it
    pub fn kind(self) -> warpspec_abi::RaisedKind {
        match self {
            Self::Assert => warpspec_abi::RaisedKind::Assert,
            Self::Error => warpspec_abi::RaisedKind::Core,
            Self::Module => warpspec_abi::RaisedKind::Module,
            Self::Undefined => warpspec_abi::RaisedKind::Undefined,
            Self::Unknown => warpspec_abi::RaisedKind::Unknown,
        }
    }
}

impl From<warpspec_abi::RaisedKind> for Raised {
    fn from(kind: warpspec_abi::RaisedKind) -> Self {
        match kind {
            warpspec_abi::RaisedKind::Assert => Self::Assert,
            warpspec_abi::RaisedKind::Core => Self::Error,
            warpspec_abi::RaisedKind::Module => Self::Module,
            warpspec_abi::RaisedKind::Undefined => Self::Undefined,
            warpspec_abi::RaisedKind::Unknown => Self::Unknown,
        }
    }
}

/// How the successor that stopped an overflow failed, for a run whose trace does not name
/// it: the fault, the site of the check that failed (which picks the flag a wider layout
/// moves just as the trace's would), and the stage where the check ran
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed {
    pub fault: Fault,
    pub site: Option<u64>,
    pub stage: Stage,
}

impl Failed {
    /// The trace's `violation` for this failure, with no action named
    pub fn violation(self) -> Value {
        serde_json::to_value(self.detail()).expect("serializable successor fault")
    }

    pub(crate) fn detail(self) -> warpspec_abi::wire::ViolationDetail {
        let raised = Raised::of(Some(self.fault)).map(Raised::kind);
        let stage = (raised.is_some() || self.stage.is_pruning()).then(|| warpspec_abi::FaultStage::of_code(self.stage.flag()));
        warpspec_abi::wire::ViolationDetail { kind: self.fault.kind(), name: None, site: self.site, raised, stage }
    }
}

/// Why a state failed the invariants, parsed from a nonzero `invariants_hold` code
pub type InvFailure = warpspec_abi::InvFailure<&'static str>;

/// Decodes a nonzero `invariants_hold` code against `meta`'s invariant names
pub fn parse_inv_failure_meta(meta: &'static SpecMeta, code: u32) -> Result<InvFailure> {
    InvFailure::decode(code, |i| meta.invariant_names.get(i).copied()).ok_or_else(|| {
        eyre!(
            "invariant code {code:#x} names none of {} invariants",
            meta.invariant_names.len()
        )
    })
}

/// Decodes a nonzero `invariants_hold` code against `P`'s invariant names
pub fn parse_inv_failure<P: Spec>(code: u32) -> Result<InvFailure> {
    parse_inv_failure_meta(P::meta(), code)
}

/// What the spec stopped a run on. Expanding the states at depth `d` finds all three at once:
/// a deadlock and an error computing a successor at depth `d`, and a failed invariant on a new
/// state at depth `d + 1`. A level reports one of them, in this order:
///
/// - a deadlock, the shortest counterexample. TLC reports whichever of a deadlock and a
///   failed invariant its queue reaches first, and its queue is in no order this search
///   shares, so neither choice matches TLC on every spec; the shallower failure is the one a
///   shortest trace leads to
/// - a failed invariant, before an overflow, because an overflow may be the state encoding's
///   own limit (a value past its inferred type), where TLC carries on and finds the invariant
/// - an overflow or an evaluation error computing a successor (TLC's exit 75)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    /// A state Next generates no successor from, while the run checks deadlock
    Deadlock,
    /// A state failed an invariant: the level reports its lowest `invariants_hold` code, and
    /// `traced` replaces it with the code of the first failing state in TLC's order
    Invariant { code: u32, failure: InvFailure },
    /// Computing a successor gave a value outside the state encoding or raised an error
    Overflow,
}

impl Cause {
    /// The cause a level's error bits `err` stop the run with, `inv` naming the lowest failed
    /// invariant code; None when none of the spec's errors is set
    pub(crate) fn of<P: Spec>(err: u64, inv: u32) -> Result<Option<Self>> {
        crate::check_order::rank_safety_cause::<P>(err, inv)
    }

    fn bit(self) -> u64 {
        match self {
            Self::Deadlock => ERR_DEADLOCK,
            Self::Invariant { .. } => ERR_INVARIANT,
            Self::Overflow => ERR_ENCODING,
        }
    }

    /// The failure a trace leads to, narrowed to kept or pruned when the search already
    /// selected which raised the invariant failure
    pub(super) fn target_for(self, raised_on: RaisedOn) -> trace::Target {
        match self {
            Self::Deadlock => trace::Target::Deadlock,
            Self::Invariant { code, .. } => match raised_on {
                RaisedOn::Pruned => trace::Target::PrunedInvariant(code),
                RaisedOn::Kept => trace::Target::KeptInvariant(code),
                RaisedOn::Initial | RaisedOn::Unknown => trace::Target::Invariant(code),
            },
            Self::Overflow => trace::Target::Overflow,
        }
    }
}

/// A run the spec stopped, maybe with capacity errors in the same level. Its trace, when one
/// was asked for, leads to the failure
#[derive(Debug)]
pub struct Stopped {
    pub cause: Cause,
    /// The level's error bits that are not the spec's, such as a full table, and an encoding
    /// overflow beside a failed invariant, whose successor might fail an invariant TLC checks
    /// first, so `warpspec check` settles it with a wider layout
    pub other: u64,
    pub trace: Option<trace::RenderOutcome>,
    /// Private path for the CLI to compare when public trace output is suppressed
    pub(crate) verification_trace: Option<Value>,
    /// The worker's numeric registers after a verified counterexample walk
    pub(crate) recovery_regs: Option<std::collections::BTreeMap<i64, i64>>,
    pub(crate) stack_prints: Vec<String>,
    /// How the successor that stopped an overflow failed, when no trace names it
    pub fault: Option<Failed>,
    /// What the run measured before it stopped, printed with the trace: a simulation's seed
    /// and counts, or the states a depth-first search counted, which TLC reports for it; a
    /// breadth-first search has no use for these once it stops
    pub summary: Option<Value>,
    /// Which state raised the invariant's evaluation error, which decides how TLC reports it
    pub raised_on: RaisedOn,
    /// When `raised_on` is `Pruned`, the failing pruned successor's TLA+ variable values and
    /// 1-based TLC level (`{"tla": ..., "level": ...}`) so `--explain-error` can classify the
    /// exact TLC error even when no trace is rendered or `--trace-limit` is passed
    pub pruned_state: Option<Value>,
    /// Why TLC fails rebuilding the counterexample trace's last step from the
    /// state before it action by action: TLC keeps its verdict, prints the states up to that
    /// one, then stops before postconditions and `-dumpTrace`
    pub rebuild: Option<TraceRebuild>,
    /// When Init's ordered walk stopped the run, the initial state (kept or pruned) that failed,
    /// so trace rendering builds its one-state trace directly without re-running the check under
    /// replay registers
    pub init_item: Option<crate::init_order::Item>,
    /// What TLC had counted where the error stopped the run, which it reports as its totals:
    /// inside Init, or past it in a search that keeps one worker's order
    pub cutoff: Option<Cutoff>,
    /// For an invariant's error on a kept successor, the code the one-worker search stopped
    /// on and what TLC's replay of the state it was expanding met there, which may decide
    /// the exit ([`warpspec_abi::check_order::later_invariant_error_exit`])
    pub(crate) replay: Option<(u32, crate::check_order::ReplaySeen)>,
    /// What TLC's liveness step on the state the search stopped expanding did to its
    /// `keepCallStack`: a cleared flag skips TLC's replay, so the error's recorded code gives
    /// the exit ([`warpspec_abi::check_order::KeepCallStack`])
    pub keep_call_stack: crate::check_order::KeepCallStack,
    /// With deadlock checking, the error computing a successor stopped the state's expansion
    /// before Next generated any successor, so TLC checked the state for a deadlock too, which
    /// prints nothing more but runs the POSTCONDITIONs over the trace to it
    pub then_deadlocked: bool,
}

/// What TLC had counted where an error stopped its breadth-first search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cutoff {
    /// Inside Init, which never finished
    Init(crate::init_order::Cutoff),
    /// Past Init, at the failure a search in one worker's order met first
    Level(LevelCut),
}

impl Cutoff {
    /// The runner's `stopped_bfs`: TLC's totals at the stop
    pub fn stopped_bfs(self) -> Value {
        match self {
            Self::Init(c) => c.stopped_bfs(),
            Self::Level(c) => json!({"depth": c.depth, "generated": c.generated, "distinct": c.distinct, "queue": c.queue, "init": c.init, "init_generated": c.init_generated}),
        }
    }
}

/// TLC's totals where its one-worker search stops past Init: the states generated and distinct
/// up to the failing one, the ones still queued, and the depth of the last new state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelCut {
    pub depth: u64,
    pub generated: u64,
    pub distinct: u64,
    pub queue: u64,
    pub init: u64,
    pub init_generated: u64,
}

/// The state that raised an invariant's evaluation error
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RaisedOn {
    /// Not yet determined by the search; `traced` settles it independently of `--trace-limit`
    #[default]
    Unknown,
    /// A successor the search keeps, or a failure that is no evaluation error: TLC reports the
    /// invariant (exit 76)
    Kept,
    /// An initial state: TLC reports an error computing the initial states (exit 75)
    Initial,
    /// A successor CONSTRAINT or ACTION_CONSTRAINT prunes: TLC reports the invariant, then
    /// replays the parent state's Next to print the call stack (exit 14 / 255 / 75)
    Pruned,
}

impl RaisedOn {
    /// What a checker error naming the invariant's evaluation error ends with
    pub fn suffix(self) -> &'static str {
        match self {
            Self::Unknown | Self::Kept => "",
            Self::Initial => INIT_SUFFIX,
            Self::Pruned => PRUNED_SUFFIX,
        }
    }
}

impl Stopped {
    pub(crate) fn rendered(&self) -> Option<&trace::Rendered> {
        match &self.trace {
            Some(trace::RenderOutcome::Rendered(r)) => Some(r),
            Some(trace::RenderOutcome::Unprintable(_)) | None => None,
        }
    }
}

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let inv = match self.cause {
            Cause::Invariant { failure: failure @ InvFailure::EvalError(_), .. } => format!("{failure}{}", self.raised_on.suffix()),
            Cause::Invariant { failure, .. } => failure.to_string(),
            Cause::Deadlock | Cause::Overflow => String::new(),
        };
        f.write_str(&err_message(self.cause.bit() | self.other, &inv).unwrap_or_default())
    }
}

impl std::error::Error for Stopped {}

/// What a checker error naming a liveness atom starts with when evaluating the atom failed a
/// check of the state encoding, which TLC never raises, so a wider layout may hold it
pub const ATOM_OVERFLOW_PREFIX: &str = "encoding overflow in liveness atom ";

/// What a checker error naming an invariant's evaluation error ends with when an initial
/// state raised it
pub const INIT_SUFFIX: &str = " on an initial state";

/// What a checker error naming an invariant's evaluation error ends with when a successor
/// CONSTRAINT or ACTION_CONSTRAINT prunes raised it
pub const PRUNED_SUFFIX: &str = " on a pruned successor";

/// `check_err` for a generated model, naming the invariant `inv` codes when one failed. Every
/// error bit a level raised must be in `err`, as it picks the one `Cause` the level reports
/// and drops the spec's other errors, and a spec error stops the run as `Stopped`
pub(crate) fn check<P: Spec>(err: u64, inv: u32) -> Result<()> {
    match Cause::of::<P>(err, inv)? {
        Some(cause) => {
            let beside = if matches!(cause, Cause::Invariant { .. }) { err & ERR_ENCODING } else { 0 };
            // `traced` settles where TLC meets an invariant's failure
            let raised_on = if matches!(cause, Cause::Invariant { .. }) { RaisedOn::Unknown } else { RaisedOn::Kept };
            Err(Report::new(Stopped { cause, verification_trace: None, recovery_regs: None, stack_prints: Vec::new(), other: (err & !SPEC_ERRORS) | beside, trace: None, fault: None, summary: None, raised_on, pruned_state: None, rebuild: None, init_item: None, cutoff: None, replay: None, keep_call_stack: Default::default(), then_deadlocked: false }))
        }
        None => check_err(err),
    }
}

/// [`check`] for a failure found by Init's ordered walk, preserving the failing initial state
/// so trace rendering decodes it directly even when Init halted after writing registers
pub(crate) fn check_init<P: Spec>(stop: crate::init_order::Stop<crate::init_order::Safety>) -> Result<()> {
    check_init_with::<P>(stop, None)
}

/// [`check_init`] for a failure TLC counted `cutoff` at, or, without one, what the walk that
/// stopped there counted ([`crate::init_order::Stop::cutoff`])
pub(crate) fn check_init_with<P: Spec>(stop: crate::init_order::Stop<crate::init_order::Safety>, cutoff: Option<crate::init_order::Cutoff>) -> Result<()> {
    match Cause::of::<P>(stop.fail.err, stop.fail.inv)? {
        Some(cause) => {
            // TLC reports its totals after an error inside Init, but none after a false
            // invariant there
            let cutoff = (!matches!(cause, Cause::Invariant { failure: InvFailure::Violated(_), .. })).then(|| cutoff.unwrap_or_else(|| stop.cutoff::<P>()));
            let beside = if matches!(cause, Cause::Invariant { .. }) { stop.fail.err & ERR_ENCODING } else { 0 };
            Err(Report::new(Stopped {
                cause,
                other: (stop.fail.err & !SPEC_ERRORS) | beside,
                verification_trace: None, recovery_regs: None, stack_prints: Vec::new(),
                trace: None,
                fault: None,
                summary: None,
                raised_on: RaisedOn::Initial,
                pruned_state: None,
                rebuild: None,
                init_item: Some(stop.item),
                cutoff: cutoff.map(Cutoff::Init),
                replay: None,
                keep_call_stack: Default::default(),
                then_deadlocked: false,
            }))
        }
        None => check_err(stop.fail.err),
    }
}

/// `err` with its deadlock bit cleared unless the run checks deadlock: the kernels and the
/// spilling search find deadlocks as the cfg says, and `--no-deadlock` drops them here
pub(crate) fn mask_deadlock(err: u64, deadlock: bool) -> u64 {
    if deadlock { err } else { err & !ERR_DEADLOCK }
}

/// The checker error of a run that stops where TLC fails to evaluate the VIEW of an initial
/// state (TLC's exit 75), told apart from an overflow computing a successor
pub const INIT_VIEW_ERROR: &str = "error evaluating the cfg's VIEW on an initial state";

/// How the checker error of a run that stops where a later branch of Init raises TLC's error
/// starts (TLC's exit 75); the generator's words for the error follow it
pub const INIT_EVAL_ERROR: &str = "Evaluating Init failed";

/// Where TLC stops computing the initial states, after the last of `init()`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitStop {
    /// Evaluating the cfg's VIEW of the next initial state fails
    View,
    /// The next branch of Init raises TLC's error, worded as the run reports it (starting
    /// [`INIT_EVAL_ERROR`])
    Eval(&'static str),
    /// The generator raised a classified fault that a streamed claim can replay
    Generation { message: &'static str, fault: InitGeneration },
    /// Evaluating a CONSTRAINT on the next initial state raises TLC's error, worded as the run
    /// reports it (starting [`INIT_EVAL_ERROR`]); unlike `Eval`, TLC's `-dfid` and `-simulate`
    /// check earlier initial states before stopping on it
    Constraint(&'static str),
}

impl InitStop {
    /// Parses the module's stop fields, distinguishing a replayable fault from a diagnostic alone
    pub const fn of(view: bool, eval: &'static str, constraint: &'static str, generation: Option<InitGeneration>) -> Option<Self> {
        if view {
            Some(Self::View)
        } else if let Some(fault) = generation {
            Some(Self::Generation { message: eval, fault })
        } else if !eval.is_empty() {
            Some(Self::Eval(eval))
        } else if !constraint.is_empty() {
            Some(Self::Constraint(constraint))
        } else {
            None
        }
    }
}

/// An error evaluating a later branch of Init or the cfg's VIEW on an initial state, carrying
/// the generated/distinct totals TLC had counted when it stopped
#[derive(Debug)]
pub struct InitError {
    pub stop: InitStop,
    pub cutoff: crate::init_order::Cutoff,
}

impl std::fmt::Display for InitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.stop {
            InitStop::View => write!(f, "checker error: {INIT_VIEW_ERROR}"),
            InitStop::Generation { message: m, .. } | InitStop::Eval(m) | InitStop::Constraint(m) => write!(f, "checker error: {m}"),
        }
    }
}

impl std::error::Error for InitError {}
