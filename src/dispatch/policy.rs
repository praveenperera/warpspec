//! Which engine may answer after a compiled attempt.
use super::{COMPILE_DEADLINE_REASON, ClaimStop, Engine, Path, Plan, TrapStage, tier0};
use crate::{progress, report, request::Cpu};
use report::{Decline, Fallback, FallbackKind};
use warpspec_abi::TrapClass;
use warpspec_gen::pipeline::{DeclineReason, lower::LowerError};
use warpspec_interp::{LiveEffects, ReadyRun, Stop};

pub(super) fn interpret(
    ready: ReadyRun<'_, LiveEffects>,
    plan: &Plan,
    fallback: Option<report::Fallback>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    if let Some(reason) = plan.needs_compiled() {
        return Err(Stop::Unsupported(match fallback {
            Some(fallback) => report::uncompiled(reason, &fallback.why),
            None => reason.into(),
        }));
    }
    output.start(fallback.map_or(Path::Interpreter, Path::Fallback));
    let mut counts = progress::Interpreter::start(
        output.tlc.as_ref().map(|t| t.framed()),
        output.dfid.is_some(),
    );
    let searched = ready.search_with(|c| counts.record(&c));
    drop(counts);
    let (run, exit) = searched?;
    Ok(report::Completion::finished(run.finish(exit)?))
}

impl Fallback {
    pub(super) fn compile_deadline() -> Self {
        Self::new(FallbackKind::Limit, COMPILE_DEADLINE_REASON.into())
    }

    pub(super) fn runner(why: String) -> Self {
        Self::new(FallbackKind::Declined(Decline::Runner), why)
    }

    pub(super) fn into_forced(self) -> Result<report::Completion, Stop> {
        let Self { kind, why } = self;
        match kind {
            FallbackKind::Routed(_) | FallbackKind::Declined(_) => {
                Ok(report::Completion::declined(why))
            }
            FallbackKind::Unsupported => Err(Stop::Unsupported(why)),
            FallbackKind::Unsettled => Err(Stop::MaybeEval(why)),
            FallbackKind::Encoding(_) => Ok(report::Completion::RunnerEncoding {
                message: why,
                reason: None,
            }),
            FallbackKind::Trapped(reason, _) => match reason.class() {
                TrapClass::Encoding => Ok(report::Completion::RunnerEncoding {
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
pub(super) fn took_over(
    fallback: report::Fallback,
    stop: Stop,
) -> Result<report::Completion, Stop> {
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
pub(crate) fn neither(why: String, stop: Stop) -> Result<report::Completion, Stop> {
    match stop {
        Stop::Unsupported(reason) => Ok(report::Completion::Declined(report::Declined {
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
    PreferJit,
    /// This engine or no answer
    Require(Engine),
}

impl Policy {
    /// What `cpu` asks of the compiled engines, none where the interpreter alone searches
    pub(super) fn of(cpu: Cpu) -> Option<Self> {
        match cpu {
            Cpu::Interp => None,
            Cpu::Auto => Some(Self::PreferJit),
            Cpu::Jit => Some(Self::Require(Engine::Jit)),
            Cpu::Rustc => Some(Self::Require(Engine::Rustc)),
        }
    }

    pub(super) fn engine(self) -> Engine {
        match self {
            Self::PreferJit => Engine::Jit,
            Self::Require(engine) => engine,
        }
    }

    pub(super) fn permits_fallback(self) -> bool {
        match self {
            Self::PreferJit => true,
            Self::Require(_) => false,
        }
    }

    /// The interpreter's answer where this policy lets it take a spec the compiled pipeline
    /// declined: tier 0's probe if it proves complete, else the check's own run
    pub(super) fn decline(
        self,
        ready: ReadyRun<'_, LiveEffects>,
        plan: &Plan,
        fallback: Fallback,
        tier0: &mut tier0::Race,
        output: &mut report::Output,
    ) -> Result<report::Completion, Stop> {
        output.record_fallback(fallback.kind);
        if !self.permits_fallback() {
            return fallback.into_forced();
        }
        if let Some(barred) = plan.needs_compiled() {
            tier0.give_up();
            return match fallback.kind {
                FallbackKind::Routed(_) | FallbackKind::Declined(_) => {
                    Ok(report::Completion::Declined(report::Declined {
                        why: fallback.why,
                        interpreter: Some(report::Unanswered::Barred(barred.into())),
                    }))
                }
                FallbackKind::Unsupported
                | FallbackKind::Unsettled
                | FallbackKind::Trapped(..)
                | FallbackKind::Encoding(_)
                | FallbackKind::Budget
                | FallbackKind::Limit => fallback.into_forced(),
            };
        }
        if let Some(settled) = tier0.fallback(&fallback, output) {
            return settled;
        }
        interpret(ready, plan, Some(fallback.clone()), output)
            .or_else(|stop| took_over(fallback, stop))
    }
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

pub(super) fn initial_only(
    ready: ReadyRun<'_, LiveEffects>,
    why: String,
) -> Result<report::Completion, Stop> {
    match ready.initial_only() {
        Ok(Some((run, exit))) => Ok(report::Completion::finished(run.finish(exit)?)),
        Ok(None) => Ok(report::Completion::declined(why)),
        Err(stop) => neither(why, stop),
    }
}
