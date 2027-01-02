//! Which engine may answer after a compiled attempt.
//!
//! A [`Policy`] joins the CPU engine asked for with what the options admit. Once an attempt
//! gives no answer, [`Policy::decide`] alone says whether the interpreter takes the check over
use super::plan::{MayInterpret, NeedsCompiled};
use super::{COMPILE_DEADLINE_REASON, CPU_REQUEST, ClaimStop, Engine, Path, TrapStage, tier0};
use crate::{progress, report, request::Cpu};
use report::{Completion, Decline, Fallback, FallbackKind};
use std::time::Instant;
use warpspec_abi::{TrapClass, TrapReason};
use warpspec_gen::pipeline::{
    DeclineReason,
    lower::LowerError,
    types::{GenerationLimit, LimitSource},
};
use warpspec_interp::{LiveEffects, ReadyRun, Stop};

type Outcome = Result<Completion, Stop>;

/// Searches with the interpreter in the compiled pipeline's place for `fallback`, or as the
/// engine the check was given
pub(super) fn interpret(
    ready: ReadyRun<'_, LiveEffects>,
    _: MayInterpret,
    fallback: Option<Fallback>,
    output: &mut report::Output,
) -> Outcome {
    output.start(fallback.map_or(Path::Interpreter, Path::Fallback));
    let mut counts = progress::Interpreter::start(
        output.tlc.as_ref().map(|t| t.framed()),
        output.dfid.is_some(),
    );
    let searched = ready.search_with(|c| counts.record(&c));
    drop(counts);
    let (run, exit) = searched?;
    Ok(Completion::finished(run.finish(exit)?))
}

/// Searches with the interpreter as the only engine the check may use, which stops where the
/// options bar it
pub(super) fn interpret_only(
    ready: ReadyRun<'_, LiveEffects>,
    interpreter: Result<MayInterpret, NeedsCompiled>,
    output: &mut report::Output,
) -> Outcome {
    let may = interpreter.map_err(|barred| Stop::Unsupported(barred.why().into()))?;
    interpret(ready, may, None, output)
}

impl Fallback {
    pub(super) fn compile_deadline() -> Self {
        Self::new(FallbackKind::Limit, COMPILE_DEADLINE_REASON.into())
    }

    pub(super) fn runner(why: String) -> Self {
        Self::new(FallbackKind::Declined(Decline::Runner), why)
    }

    pub(super) fn into_forced(self) -> Outcome {
        let Self { kind, why } = self;
        match kind {
            FallbackKind::Routed(_) | FallbackKind::Declined(_) => Ok(Completion::declined(why)),
            FallbackKind::Unsupported => Err(Stop::Unsupported(why)),
            FallbackKind::Unsettled => Err(Stop::MaybeEval(why)),
            FallbackKind::Encoding(_) => Ok(Completion::RunnerEncoding {
                message: why,
                reason: None,
            }),
            FallbackKind::Trapped(reason, _) => match reason.class() {
                TrapClass::Encoding => Ok(Completion::RunnerEncoding {
                    message: why,
                    reason: Some(reason),
                }),
                TrapClass::Unsupported => Err(Stop::Unsupported(why)),
                TrapClass::Unsettled => Err(Stop::MaybeEval(why)),
            },
            FallbackKind::Budget | FallbackKind::Limit => Err(Stop::Limit(why)),
        }
    }
}

/// What a check reports once the interpreter that took it over for `fallback` stopped with
/// `stop`. Only a spec whose compiled code never ran can end as one neither engine supports
pub(super) fn took_over(fallback: Fallback, stop: Stop) -> Outcome {
    match fallback.kind {
        FallbackKind::Routed(_) | FallbackKind::Declined(_) => neither(fallback.why, stop),
        FallbackKind::Trapped(..)
        | FallbackKind::Unsupported
        | FallbackKind::Unsettled
        | FallbackKind::Encoding(_)
        | FallbackKind::Budget
        | FallbackKind::Limit => Err(stop),
    }
}

/// What a check reports once the compiler declined its spec for `why` and the interpreter
/// stopped with `stop`. The compiler's refusal stands where the interpreter also lacks what the
/// check needs. Any other stop is the check's own, a limit or full memory too: the interpreter
/// supports the spec, and more room could answer it
pub(crate) fn neither(why: String, stop: Stop) -> Outcome {
    match stop {
        Stop::Unsupported(reason) => Ok(Completion::Declined(report::Declined {
            why,
            interpreter: Some(report::Unanswered::Refused(reason)),
        })),
        Stop::Startup { .. }
        | Stop::Limit(_)
        | Stop::MaybeEval(_)
        | Stop::Fault(_)
        | Stop::InvariantLevel { .. }
        | Stop::Tautology
        | Stop::Spec(_)
        | Stop::NumberTooBig { .. }
        | Stop::OversizedCfgSet(_)
        | Stop::Config(_)
        | Stop::ConfigFile(..)
        | Stop::MissingNext
        | Stop::ConstantCheck { .. }
        | Stop::TableFull(_)
        | Stop::Memory(_) => Err(stop),
    }
}

/// Whether another engine may answer once the chosen one gives no answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Policy {
    /// The JIT, and the interpreter for whatever it declines or stops on
    PreferJit(MayInterpret),
    /// The JIT, whose place the interpreter would take if an option did not bar it
    CompiledOnly(NeedsCompiled),
    /// This engine or no answer
    Require(Engine),
}

/// Who answers a check whose compiled attempt gave no answer
pub(super) enum FallbackDecision {
    /// The interpreter, for this reason
    Interpret(MayInterpret, Fallback),
    /// Nobody: the check stops with this
    Stop(Outcome),
}

/// What a breadth-first check does once the compiler declined its spec
pub(super) enum AfterDecline {
    /// The interpreter searches, for this reason where it takes the compiler's place and none
    /// where Init fails before there is a search to compile
    FallBack(MayInterpret, Option<Fallback>),
    /// The interpreter checks the initial states alone. Without a failure there the check stops
    /// for `why`, since no engine it may use searches further
    CheckInitialOnly { why: String },
    /// Nobody answers: the check stops with this
    Stop(Outcome),
}

impl Policy {
    /// What `cpu` asks of the compiled engines under options that leave `interpreter`, none
    /// where the interpreter alone searches. When `forbid_fallback` is true (cross-engine
    /// comparison mode), `Cpu::Auto` requires the compiled JIT directly so a compiled decline or
    /// failure is never silently masked by interpreter takeover
    pub(super) fn of(
        cpu: Cpu,
        interpreter: Result<MayInterpret, NeedsCompiled>,
        forbid_fallback: bool,
    ) -> Option<Self> {
        match cpu {
            Cpu::Interp => None,
            Cpu::Auto if forbid_fallback => Some(Self::Require(Engine::Jit)),
            Cpu::Auto => Some(match interpreter {
                Ok(may) => Self::PreferJit(may),
                Err(barred) => Self::CompiledOnly(barred),
            }),
            Cpu::Jit => Some(Self::Require(Engine::Jit)),
            Cpu::Rustc => Some(Self::Require(Engine::Rustc)),
        }
    }

    pub(super) fn engine(self) -> Engine {
        match self {
            Self::PreferJit(_) | Self::CompiledOnly(_) => Engine::Jit,
            Self::Require(engine) => engine,
        }
    }

    /// Whether the interpreter may take the check over, which [`Policy::decide`] then has it do
    /// whatever the reason
    pub(super) fn may_interpret(self) -> Option<MayInterpret> {
        match self {
            Self::PreferJit(may) => Some(may),
            Self::CompiledOnly(_) | Self::Require(_) => None,
        }
    }

    /// Who answers a check whose compiled attempt ended with `fallback`
    pub(super) fn decide(self, fallback: Fallback) -> FallbackDecision {
        match self {
            Self::PreferJit(may) => FallbackDecision::Interpret(may, fallback),
            Self::CompiledOnly(barred) => FallbackDecision::Stop(match fallback.kind {
                FallbackKind::Routed(_) | FallbackKind::Declined(_) => {
                    Ok(Completion::Declined(report::Declined {
                        why: fallback.why,
                        interpreter: Some(report::Unanswered::Barred(barred.why().into())),
                    }))
                }
                FallbackKind::Unsupported
                | FallbackKind::Unsettled
                | FallbackKind::Trapped(..)
                | FallbackKind::Encoding(_)
                | FallbackKind::Budget
                | FallbackKind::Limit => fallback.into_forced(),
            }),
            Self::Require(_) => FallbackDecision::Stop(fallback.into_forced()),
        }
    }

    /// What follows a search the compiler declined for `reason`, whose initial invariants may
    /// read registers that startup or Init wrote (`reads_registers`). Where the interpreter may
    /// not search, it still checks the initial states for a reason that leaves their verdict
    /// open: no successor is generated, so the engine the options ask for is not replaced
    pub(super) fn after_decline(
        self,
        reason: &DeclineReason,
        reads_registers: bool,
    ) -> AfterDecline {
        if let Some(stop) = self.limited(reason) {
            return AfterDecline::Stop(stop);
        }
        let fallback = Fallback::new(FallbackKind::from(reason), reason.to_string());
        let initial = match reason {
            DeclineReason::InitialEvaluation => match self {
                // Init itself fails, so nothing is left for the compiler to have answered
                Self::PreferJit(may) => return AfterDecline::FallBack(may, None),
                Self::CompiledOnly(barred) => Some(barred.why().into()),
                Self::Require(_) => Some(fallback.why.clone()),
            },
            // the compiler cannot tell what TLC does with some expression, which the initial
            // states may already meet
            DeclineReason::IdentitySensitive { .. } | DeclineReason::UnsupportedFeature { .. } => {
                Some(fallback.why.clone())
            }
            DeclineReason::UnsupportedEffect { .. } => {
                reads_registers.then(|| fallback.why.clone())
            }
            DeclineReason::UnboundedSet { entries, .. } => {
                entries.as_ref().map(|_| fallback.why.clone())
            }
            DeclineReason::ResourceLimit { stop, .. } => match self {
                Self::PreferJit(_) => None,
                Self::CompiledOnly(_) | Self::Require(_) => {
                    return AfterDecline::Stop(Err(Stop::Limit(stop.to_string())));
                }
            },
            DeclineReason::Encoding { .. }
            | DeclineReason::Budget { .. }
            | DeclineReason::Expansion(_)
            | DeclineReason::IntegerWidth
            | DeclineReason::StateArithmetic
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnboundedRecursion { .. }
            | DeclineReason::InternedHandle { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. } => None,
        };
        match (self.decide(fallback), initial) {
            (FallbackDecision::Interpret(may, fallback), _) => {
                AfterDecline::FallBack(may, Some(fallback))
            }
            (FallbackDecision::Stop(_), Some(why)) => AfterDecline::CheckInitialOnly { why },
            (FallbackDecision::Stop(stop), None) => AfterDecline::Stop(stop),
        }
    }

    /// The stop of a model past a limit that no other engine may answer past: an encoding the
    /// command line asked for, or that nothing else may replace, and a requested budget
    pub(super) fn limited(self, reason: &DeclineReason) -> Option<Outcome> {
        match reason {
            DeclineReason::Encoding { name, limit } => {
                let stands = match limit.source() {
                    LimitSource::Requested => true,
                    LimitSource::Default => self.may_interpret().is_none(),
                };
                stands.then(|| {
                    Ok(Completion::Encoding {
                        name: name.clone(),
                        limit: limit.clone(),
                    })
                })
            }
            DeclineReason::Budget { limit, .. } => match limit {
                GenerationLimit::Requested(_) => Some(Err(Stop::Limit(reason.to_string()))),
                GenerationLimit::Automatic(_) => None,
            },
            DeclineReason::InitialEvaluation
            | DeclineReason::ResourceLimit { .. }
            | DeclineReason::UnsupportedEffect { .. }
            | DeclineReason::UnsupportedFeature { .. }
            | DeclineReason::UnboundedSet { .. }
            | DeclineReason::Expansion(_)
            | DeclineReason::IntegerWidth
            | DeclineReason::StateArithmetic
            | DeclineReason::IdentitySensitive { .. }
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnboundedRecursion { .. }
            | DeclineReason::InternedHandle { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. } => None,
        }
    }

    /// The check's result once its compiled attempt ended with `fallback`
    pub(super) fn decline(
        self,
        ready: ReadyRun<'_, LiveEffects>,
        fallback: Fallback,
        tier0: &mut tier0::Race,
        output: &mut report::Output,
    ) -> Outcome {
        output.record_fallback(fallback.kind);
        let opened = leaves_initial_open(fallback.kind).then(|| fallback.why.clone());
        match self.decide(fallback) {
            FallbackDecision::Stop(stop) => match opened {
                Some(why) => match initial_failure(ready, why, output) {
                    Ok(Some(failed)) => Ok(failed),
                    Ok(None) | Err(Stop::Unsupported(_)) => stop,
                    Err(
                        failed @ (Stop::Startup { .. }
                        | Stop::Limit(_)
                        | Stop::MaybeEval(_)
                        | Stop::Fault(_)
                        | Stop::InvariantLevel { .. }
                        | Stop::Tautology
                        | Stop::Spec(_)
                        | Stop::NumberTooBig { .. }
                        | Stop::OversizedCfgSet(_)
                        | Stop::Config(_)
                        | Stop::ConfigFile(..)
                        | Stop::MissingNext
                        | Stop::ConstantCheck { .. }
                        | Stop::TableFull(_)
                        | Stop::Memory(_)),
                    ) => Err(failed),
                },
                None => stop,
            },
            FallbackDecision::Interpret(may, fallback) => {
                take_over(ready, may, fallback, tier0, output)
            }
        }
    }
}

/// The interpreter's answer in the compiled pipeline's place: tier 0's probe if it proves
/// complete, else the check's own run
pub(super) fn take_over(
    ready: ReadyRun<'_, LiveEffects>,
    may: MayInterpret,
    fallback: Fallback,
    tier0: &mut tier0::Race,
    output: &mut report::Output,
) -> Outcome {
    if let Some(settled) = tier0.fallback(&fallback, output) {
        return settled;
    }
    interpret(ready, may, Some(fallback.clone()), output).or_else(|stop| took_over(fallback, stop))
}

pub(crate) fn lower_decline(error: LowerError) -> Result<DeclineReason, Stop> {
    match error {
        LowerError::Declined(reason) => Ok(reason),
        LowerError::Internal(message) => Err(Stop::Fault(format!("compiler defect: {message}"))),
    }
}

pub(super) fn claim_decline(
    engine: Engine,
    reason: &ClaimStop,
    output: &mut report::Output,
) -> Result<Fallback, Stop> {
    let (kind, why) = match reason {
        ClaimStop::Internal { message } => return Err(Stop::Fault(message.as_str().into())),
        ClaimStop::Capacity { limit } => return Err(output.capacity_stop(*limit)),
        ClaimStop::Refusal {
            reason,
            trap,
            stage,
        } => (
            trap.map_or(FallbackKind::Unsupported, |r| {
                FallbackKind::Trapped(r, *stage)
            }),
            format!("the {} runner stopped: {}", engine.name(), reason.as_str()),
        ),
        ClaimStop::Unsettled {
            reason,
            trap,
            stage,
        } => (
            trap.map_or(FallbackKind::Unsettled, |r| {
                FallbackKind::Trapped(r, *stage)
            }),
            reason.as_str().into(),
        ),
        ClaimStop::Fork { .. } => (
            FallbackKind::Encoding(Some(TrapStage::Next)),
            "Successor multiplicity exceeds the compiled encoding".into(),
        ),
        ClaimStop::Encoding { reason, stage, .. } => (
            FallbackKind::encoding(*reason, *stage),
            match reason {
                Some(trap) => format!(
                    "a value left the {} runner's encoding ({trap})",
                    engine.name()
                ),
                None => format!("a value left the {} runner's encoding", engine.name()),
            },
        ),
    };
    Ok(Fallback::new(kind, why))
}

/// `reason` with the order of the SYMMETRY's group where a state related two of its factors, as
/// the interpreter's refusal gives it. The trap of a compiled run does not hold it
pub(super) fn name_symmetry(ready: &ReadyRun<'_, LiveEffects>, mut reason: Fallback) -> Fallback {
    if matches!(
        reason.kind,
        FallbackKind::Trapped(TrapReason::CoupledSymmetry, _)
    ) && let Ok(snapshot) = ready.snapshot()
        && let Ok(input) = snapshot.compiler_input(CPU_REQUEST)
    {
        reason.why = input.symmetry.coupled().to_string();
    }
    reason
}

/// Whether a compiled run that gave no answer for `kind` may have met, in an initial state, what
/// the compiler cannot tell of TLC. The interpreter can: it fails there as TLC does, and no
/// successor is generated, so the engine the options ask for is not replaced. A run that
/// reached Next has passed every initial state
pub(super) fn leaves_initial_open(kind: FallbackKind) -> bool {
    match kind {
        FallbackKind::Trapped(reason, stage) => {
            let untold = match reason.class() {
                TrapClass::Unsupported | TrapClass::Unsettled => true,
                TrapClass::Encoding => false,
            };
            untold
                && match stage {
                    None
                    | Some(TrapStage::Constraint | TrapStage::Invariant | TrapStage::Property) => {
                        true
                    }
                    Some(
                        TrapStage::Next | TrapStage::ActionConstraint | TrapStage::Fingerprint,
                    ) => false,
                }
        }
        FallbackKind::Unsupported | FallbackKind::Unsettled => true,
        FallbackKind::Routed(_)
        | FallbackKind::Declined(_)
        | FallbackKind::Encoding(_)
        | FallbackKind::Limit
        | FallbackKind::Budget => false,
    }
}

/// The initial states' failure, which the interpreter finds where no engine it may use searched
/// for `why`, or none where they all pass
fn initial_failure(
    ready: ReadyRun<'_, LiveEffects>,
    why: String,
    output: &mut report::Output,
) -> Result<Option<Completion>, Stop> {
    let started = Instant::now();
    let Some((run, exit)) = ready.initial_only()? else {
        return Ok(None);
    };
    let report = run.finish(exit)?;
    output.ran(Path::InitialStates(why), started);
    Ok(Some(Completion::finished(report)))
}

/// Checks the initial states with the interpreter once the compiler declined the spec for `why`,
/// which stands where they all pass
pub(super) fn initial_only(
    ready: ReadyRun<'_, LiveEffects>,
    why: String,
    output: &mut report::Output,
) -> Outcome {
    match initial_failure(ready, why.clone(), output) {
        Ok(Some(failed)) => Ok(failed),
        Ok(None) => Ok(Completion::declined(why)),
        Err(stop) => neither(why, stop),
    }
}
